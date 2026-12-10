module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Logic.Function.Basic

/-!
# Deterministic FPT reductions and promise problems

Programs have a word input and a natural-number parameter. A stage may first compute a finite
table from the parameter alone. This preprocessing requires a mathlib computability proof.
The online language is first-order, with fixed arithmetic primitives, random-access reads,
bounded loops, and explicit output writes. Its cost charges the magnitudes of natural-number
operands and results, so the model does not treat unbounded arithmetic as unit-cost. Stages
compose sequentially, with each output used as the next input.
-/

@[expose] public section

namespace SubspaceClique.Complexity

/-- The parameter and the data word together identify an instance. -/
structure InstanceEncoding (α : Type) where
  parameter : α → ℕ
  word : α → List Bool
  injective : Function.Injective (fun a => (parameter a, word a))

abbrev InstanceEncoding.input {α : Type} (A : InstanceEncoding α) (a : α) : ℕ × List Bool :=
  (A.parameter a, A.word a)

/-- Fixed, constant-arity natural operations. Comparisons and Boolean operations return 0 or 1. -/
inductive RamBinOp where
  | add | sub | mul | div | mod | pow | eq | lt | and | or
  deriving DecidableEq

def RamBinOp.eval : RamBinOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .pow, a, b => a ^ b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | .and, a, b => if a ≠ 0 ∧ b ≠ 0 then 1 else 0
  | .or, a, b => if a ≠ 0 ∨ b ≠ 0 then 1 else 0

/-- Conservative charge for an arithmetic operation on natural-number data. -/
def RamBinOp.cost (op : RamBinOp) (a b : ℕ) : ℕ :=
  (a + b + op.eval a b + 1) ^ 2

/-- State during one stage. The input word and setup table are read-only. -/
structure RamState where
  input : ℕ × List Bool
  setup : List ℕ
  registers : ℕ → ℕ
  outputParameter : ℕ
  outputRev : List Bool
  ticks : ℕ

/-- All indices and bounds are themselves explicitly evaluated expressions. -/
inductive RamExpr where
  | lit (n : ℕ)
  | parameter
  | inputLength
  | unaryPrefix
  | inputBit (index : RamExpr)
  | setupAt (index : RamExpr)
  | load (index : RamExpr)
  | binary (op : RamBinOp) (lhs rhs : RamExpr)
  | letValue (slot : ℕ) (value body : RamExpr)
  | branch (guard whenTrue whenFalse : RamExpr)
  | fold (index accumulator : ℕ) (bound initial body : RamExpr)

/-- Bind a lexical variable or update a register. -/
def RamState.write (s : RamState) (index value : ℕ) : RamState :=
  { s with registers := Function.update s.registers index value }

/-- Run `n` iterations indexed from zero, in increasing order. -/
def iterateIndexed {α : Type} (step : ℕ → α → α) (initial : α) (n : ℕ) : α :=
  n.rec initial fun i acc => step i acc

@[simp] theorem iterateIndexed_zero {α : Type} (step : ℕ → α → α) (initial : α) :
    iterateIndexed step initial 0 = initial := rfl

theorem iterateIndexed_succ {α : Type} (step : ℕ → α → α) (initial : α) (n : ℕ) :
    iterateIndexed step initial (n + 1) = step n (iterateIndexed step initial n) := rfl

@[simp] theorem RamState.write_input (s : RamState) (index value : ℕ) :
    (s.write index value).input = s.input := rfl

@[simp] theorem RamState.write_setup (s : RamState) (index value : ℕ) :
    (s.write index value).setup = s.setup := rfl

@[simp] theorem RamState.write_registers_same (s : RamState) (index value : ℕ) :
    (s.write index value).registers index = value :=
  Function.update_self _ _ _

@[simp] theorem RamState.write_registers_other (s : RamState) {index j : ℕ} (value : ℕ)
    (h : j ≠ index) : (s.write index value).registers j = s.registers j :=
  Function.update_of_ne h _ _

/-- Return the expression value and the cost of computing it. -/
def RamExpr.eval (s : RamState) : RamExpr → ℕ × ℕ
  | .lit n => (n, n + 1)
  | .parameter => (s.input.1, s.input.1 + 1)
  | .inputLength => (s.input.2.length, s.input.2.length + 1)
  | .unaryPrefix => ((s.input.2.takeWhile id).length, s.input.2.length + 1)
  | .inputBit index =>
      let (i, t) := index.eval s
      (if s.input.2[i]?.getD false then 1 else 0, t + i + 1)
  | .setupAt index =>
      let (i, t) := index.eval s
      let v := s.setup[i]?.getD 0
      (v, t + i + v + 1)
  | .load index =>
      let (i, t) := index.eval s
      (s.registers i, t + i + s.registers i + 1)
  | .binary op lhs rhs =>
      let (a, t) := lhs.eval s
      let (b, u) := rhs.eval s
      (op.eval a b, t + u + op.cost a b)
  | .letValue slot value body =>
      let (v, t) := value.eval s
      let (w, u) := body.eval (s.write slot v)
      (w, t + u + slot + v + 1)
  | .branch guard whenTrue whenFalse =>
      let (g, t) := guard.eval s
      let (v, u) := (if g = 0 then whenFalse.eval s else whenTrue.eval s)
      (v, t + u + 1)
  | .fold index accumulator bound initial body =>
      let (n, t) := bound.eval s
      let (v, u) := initial.eval s
      iterateIndexed (fun i (current, total) =>
        let (next, step) := body.eval ((s.write index i).write accumulator current)
        (next, total + step + index + accumulator + i + current + 1))
        (v, t + u + 1) n

/-- Bounding the two operands and the result bounds the arithmetic charge. -/
theorem RamExpr.eval_binary_cost_le (s : RamState) (op : RamBinOp) (lhs rhs : RamExpr)
    {B T₁ T₂ : ℕ} (h₁ : (lhs.eval s).1 ≤ B) (h₂ : (rhs.eval s).1 ≤ B)
    (hresult : op.eval (lhs.eval s).1 (rhs.eval s).1 ≤ B)
    (ht₁ : (lhs.eval s).2 ≤ T₁) (ht₂ : (rhs.eval s).2 ≤ T₂) :
    ((RamExpr.binary op lhs rhs).eval s).2 ≤ T₁ + T₂ + (3 * B + 1) ^ 2 := by
  have hop : op.cost (lhs.eval s).1 (rhs.eval s).1 ≤ (3 * B + 1) ^ 2 := by
    unfold RamBinOp.cost
    exact Nat.pow_le_pow_left (by omega) _
  exact Nat.add_le_add (Nat.add_le_add ht₁ ht₂) hop

theorem RamExpr.eval_unaryPrefix_of_header (s : RamState) (n : ℕ) (tail : List Bool)
    (hword : s.input.2 = List.replicate n true ++ false :: tail) :
    RamExpr.unaryPrefix.eval s = (n, s.input.2.length + 1) := by
  have hprefix : ((List.replicate n true ++ false :: tail).takeWhile id).length = n := by
    induction n with
    | zero => simp
    | succ n _ => simp [List.replicate_succ]
  exact Prod.ext (by simpa only [RamExpr.eval, hword] using hprefix) rfl

/-- Bounded command syntax. `emitTable` visits its indices in increasing order. -/
inductive RamCommand where
  | skip
  | store (index value : RamExpr)
  | emitBit (value : RamExpr)
  | emitTable (index : ℕ) (bound body : RamExpr)
  | setParameter (value : RamExpr)
  | seq (first second : RamCommand)
  | branch (guard : RamExpr) (whenTrue whenFalse : RamCommand)
  | loop (index : ℕ) (bound : RamExpr) (body : RamCommand)

def RamCommand.exec (s : RamState) : RamCommand → RamState
  | .skip => s
  | .store index value =>
      let (i, t) := index.eval s
      let (v, u) := value.eval s
      { s.write i v with ticks := s.ticks + t + u + i + v + 1 }
  | .emitBit value =>
      let (v, t) := value.eval s
      { s with outputRev := (v != 0) :: s.outputRev, ticks := s.ticks + t + 1 }
  | .emitTable index bound body =>
      let (n, t) := bound.eval s
      iterateIndexed (fun i st =>
        let (v, u) := body.eval (s.write index i)
        { st with outputRev := (v != 0) :: st.outputRev, ticks := st.ticks + u + index + i + 1 })
        { s with ticks := s.ticks + t + 1 } n
  | .setParameter value =>
      let (v, t) := value.eval s
      { s with outputParameter := v, ticks := s.ticks + t + v + 1 }
  | .seq first second => second.exec (first.exec s)
  | .branch guard whenTrue whenFalse =>
      let (g, t) := guard.eval s
      let s := { s with ticks := s.ticks + t + 1 }
      if g = 0 then whenFalse.exec s else whenTrue.exec s
  | .loop index bound body =>
      let (n, t) := bound.eval s
      iterateIndexed (fun i st =>
        body.exec { st.write index i with ticks := st.ticks + index + i + 1 })
        { s with ticks := s.ticks + t + 1 } n

/-- A specified accumulator invariant determines the fold's value. A bound on the
cost of one iteration gives a linear bound in the number of iterations. -/
theorem RamExpr.eval_fold_of_invariant (s : RamState) (index accumulator : ℕ)
    (bound initial body : RamExpr) (value : ℕ → ℕ) (stepCost : ℕ)
    (hinit : (initial.eval s).1 = value 0)
    (hstep : ∀ i < (bound.eval s).1,
      let step := body.eval ((s.write index i).write accumulator (value i))
      step.1 = value (i + 1) ∧ step.2 + index + accumulator + i + value i + 1 ≤ stepCost) :
    (RamExpr.fold index accumulator bound initial body |>.eval s).1 = value (bound.eval s).1 ∧
    (RamExpr.fold index accumulator bound initial body |>.eval s).2 ≤
      (bound.eval s).2 + (initial.eval s).2 + 1 + (bound.eval s).1 * stepCost := by
  let base := (bound.eval s).2 + (initial.eval s).2 + 1
  let step (i : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
    let b := body.eval ((s.write index i).write accumulator p.1)
    (b.1, p.2 + b.2 + index + accumulator + i + p.1 + 1)
  let start := ((initial.eval s).1, base)
  have inv (n : ℕ) (hn : n ≤ (bound.eval s).1) :
      (iterateIndexed step start n).1 = value n ∧
      (iterateIndexed step start n).2 ≤ base + n * stepCost := by
    induction n with
    | zero => simp [start, hinit]
    | succ n ih =>
      have hlt : n < (bound.eval s).1 := Nat.lt_of_succ_le hn
      obtain ⟨hvalue, hcost⟩ := ih hlt.le
      obtain ⟨hnext, hstepCost⟩ := hstep n hlt
      rw [iterateIndexed_succ]
      constructor
      · change (body.eval ((s.write index n).write accumulator
          (iterateIndexed step start n).1)).1 = value (n + 1)
        rw [hvalue]
        exact hnext
      · change (iterateIndexed step start n).2 +
          (body.eval ((s.write index n).write accumulator (iterateIndexed step start n).1)).2 +
          index + accumulator + n + (iterateIndexed step start n).1 + 1 ≤ _
        rw [hvalue, Nat.succ_mul]
        omega
  exact inv (bound.eval s).1 le_rfl

/-- The emitted values are visited in increasing order and stored in reverse
order. A uniform per-bit charge bounds the entire table's cost. -/
theorem RamCommand.exec_emitTable (s : RamState) (index : ℕ)
    (bound body : RamExpr) (value : ℕ → Bool) (bitCost : ℕ)
    (hbit : ∀ i < (bound.eval s).1,
      let bit := body.eval (s.write index i)
      ((bit.1 != 0) : Bool) = value i ∧ bit.2 + index + i + 1 ≤ bitCost) :
    (RamCommand.emitTable index bound body |>.exec s).outputRev =
      ((List.range (bound.eval s).1).map value).reverse ++ s.outputRev ∧
    (RamCommand.emitTable index bound body |>.exec s).ticks ≤
      s.ticks + (bound.eval s).2 + 1 + (bound.eval s).1 * bitCost ∧
    (RamCommand.emitTable index bound body |>.exec s).outputParameter = s.outputParameter := by
  let base := s.ticks + (bound.eval s).2 + 1
  let step (i : ℕ) (st : RamState) :=
    let bit := body.eval (s.write index i)
    { st with
      outputRev := (bit.1 != 0) :: st.outputRev
      ticks := st.ticks + bit.2 + index + i + 1 }
  let start := { s with ticks := base }
  have inv (n : ℕ) (hn : n ≤ (bound.eval s).1) :
      (iterateIndexed step start n).outputRev = ((List.range n).map value).reverse ++ s.outputRev ∧
      (iterateIndexed step start n).ticks ≤ base + n * bitCost ∧
      (iterateIndexed step start n).outputParameter = s.outputParameter := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      have hlt : n < (bound.eval s).1 := Nat.lt_of_succ_le hn
      obtain ⟨hword, hcost, hparam⟩ := ih hlt.le
      obtain ⟨hvalue, hbitCost⟩ := hbit n hlt
      rw [iterateIndexed_succ]
      refine ⟨?_, ?_, hparam⟩
      · change ((body.eval (s.write index n)).1 != 0) ::
          (iterateIndexed step start n).outputRev =
          (List.map value (List.range (n + 1))).reverse ++ s.outputRev
        rw [hvalue, hword, List.range_succ]
        simp
      · change (iterateIndexed step start n).ticks +
          (body.eval (s.write index n)).2 + index + n + 1 ≤ _
        rw [Nat.succ_mul]
        omega
  exact inv (bound.eval s).1 le_rfl

/-- A stage uses a computable parameter-only setup and a fixed online program. The
preprocessing must be uniform in the parameter and cannot inspect the word. -/
structure RamStage where
  setup : ℕ → List ℕ
  setup_computable : Computable setup
  command : RamCommand

/-- A parameter-only setup has a genuine partial-recursive implementation and
a computable bound for mathlib's bounded evaluator, found by searching for the
first successful trace. -/
theorem RamStage.exists_setup_trace (stage : RamStage) :
    ∃ (code : Nat.Partrec.Code) (fuel : ℕ → ℕ), Computable fuel ∧
      ∀ k, code.evaln (fuel k) k = some (Encodable.encode (stage.setup k)) := by
  have hr : Nat.Partrec (fun k => Part.some (Encodable.encode (stage.setup k))) := by
    simpa [Computable, Partrec, Encodable.decode_nat] using stage.setup_computable
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp hr
  let test (k fuel : ℕ) := (Nat.Partrec.Code.evaln fuel code k).isSome
  have htest : Computable₂ test :=
    Computable₂.mk (Primrec.option_isSome.to_comp.comp
      (Nat.Partrec.Code.primrec_evaln.to_comp.comp
        ((Computable.snd.pair (Computable.const code)).pair Computable.fst)))
  have hdom (k : ℕ) : (Nat.rfind (fun n => Part.some (test k n))).Dom := by
    have hrun : Encodable.encode (stage.setup k) ∈ code.eval k := by
      rw [hcode]
      simp
    obtain ⟨n, hn⟩ := Nat.Partrec.Code.evaln_complete.mp hrun
    refine Nat.rfind_dom.mpr ⟨n, ?_, fun {_} _ => Part.some_dom _⟩
    simp [test, Option.mem_def.mp hn]
  let fuel (k : ℕ) := (Nat.rfind (fun n => Part.some (test k n))).get (hdom k)
  have hfuel (k : ℕ) : fuel k ∈ Nat.rfind (fun n => Part.some (test k n)) := Part.get_mem _
  refine ⟨code, fuel, (Partrec.rfind htest.partrec₂).of_eq_tot hfuel, fun k => ?_⟩
  have hsome : true = test k (fuel k) := Part.mem_some_iff.mp (Nat.rfind_spec (hfuel k))
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome.symm
  have hrun : v ∈ code.eval k := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hv)
  rw [hcode] at hrun
  exact hv.trans (congrArg some (Part.mem_some_iff.mp hrun))

/-- Cost includes materializing the output word. The setup table is computed offline
from the parameter, so its computable running time can be absorbed in the parameter
factor. -/
def RamStage.run (stage : RamStage) (input : ℕ × List Bool) :
    (ℕ × List Bool) × ℕ :=
  let initial : RamState :=
    ⟨input, stage.setup input.1, fun _ => 0, input.1, [], 0⟩
  let final := stage.command.exec initial
  ((final.outputParameter, final.outputRev.reverse), final.ticks + final.outputRev.length + 1)

/-- Finite sequential compositions of certified stages. -/
inductive DeterministicProgram where
  | identity
  | selectBit (whenTrue whenFalse : ℕ × List Bool)
  | single (stage : RamStage)
  | seq (first second : DeterministicProgram)

/-- The output and online cost of a deterministic program. -/
def DeterministicProgram.run (input : ℕ × List Bool) :
    DeterministicProgram → (ℕ × List Bool) × ℕ
  | .identity => (input, input.2.length + 1)
  | .selectBit whenTrue whenFalse =>
      let output := if input.2.headD false then whenTrue else whenFalse
      (output, output.2.length + output.1 + 1)
  | .single stage => stage.run input
  | .seq first second =>
      let (middle, t) := first.run input
      let (output, u) := second.run middle
      (output, t + u + 1)

theorem DeterministicProgram.output_length_le_cost (program : DeterministicProgram)
    (input : ℕ × List Bool) :
    (program.run input).1.2.length ≤ (program.run input).2 := by
  induction program generalizing input with
  | identity => simp [run]
  | selectBit whenTrue whenFalse =>
    simp only [run]
    omega
  | single stage =>
    simp [run, RamStage.run]
    omega
  | seq first second _ ih =>
    have h := ih (first.run input).1
    simp [run]
    omega

/-- An outside time bound holds at every supplied ceiling on the input parameter.
The algorithm must produce the specified representation and bound the output parameter. -/
structure FPTAlgorithm {α β : Type} (A : InstanceEncoding α) (B : InstanceEncoding β)
    (f : α → β) where
  program : DeterministicProgram
  factor : ℕ → ℕ
  exponent : ℕ
  parameterBound : ℕ → ℕ
  factor_computable : Computable factor
  parameterBound_computable : Computable parameterBound
  output : ∀ a, (program.run (A.input a)).1 = B.input (f a)
  time : ∀ a k, A.parameter a ≤ k →
    (program.run (A.input a)).2 ≤ factor k * ((A.word a).length + 1) ^ exponent
  bound_parameter : ∀ a k, A.parameter a ≤ k → B.parameter (f a) ≤ parameterBound k

namespace FPTAlgorithm

variable {α β γ : Type} {A : InstanceEncoding α} {B : InstanceEncoding β}
  {C : InstanceEncoding γ} {f : α → β} {g : β → γ}

/-- The output size is bounded by the online time of the program. -/
theorem output_length (alg : FPTAlgorithm A B f) (a : α) :
    (B.word (f a)).length ≤ (alg.program.run (A.input a)).2 := by
  have h := alg.program.output_length_le_cost (A.input a)
  rw [alg.output a] at h
  exact h

def identity (A : InstanceEncoding α) : FPTAlgorithm A A id where
  program := .identity
  factor := fun _ => 1
  exponent := 1
  parameterBound := id
  factor_computable := Computable.const _
  parameterBound_computable := Computable.id
  output := fun _ => rfl
  time := fun _ _ _ => by simp [DeterministicProgram.run]
  bound_parameter := fun _ _ h => h

private theorem computable_pow_const {f : ℕ → ℕ} (hf : Computable f) (n : ℕ) :
    Computable (fun k => f k ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Computable.const 1 : Computable (fun _ : ℕ => 1))
  | succ n ih => simpa only [pow_succ] using (Primrec₂.to_comp Primrec.nat_mul).comp ih hf

/-- Compose two FPT algorithms. The first algorithm's time also bounds its output length. -/
def comp (first : FPTAlgorithm A B f) (second : FPTAlgorithm B C g) :
    FPTAlgorithm A C (g ∘ f) where
  program := .seq first.program second.program
  factor k := first.factor k +
    second.factor (first.parameterBound k) * (first.factor k + 1) ^ second.exponent + 1
  exponent := first.exponent + first.exponent * second.exponent
  parameterBound k := second.parameterBound (first.parameterBound k)
  factor_computable := by
    have hfirst := first.factor_computable
    have hsecond := second.factor_computable.comp first.parameterBound_computable
    have hadd := Primrec₂.to_comp Primrec.nat_add
    have hmul := Primrec₂.to_comp Primrec.nat_mul
    exact hadd.comp
      (hadd.comp hfirst (hmul.comp hsecond
        (computable_pow_const (hadd.comp hfirst (Computable.const 1)) second.exponent)))
      (Computable.const 1)
  parameterBound_computable :=
    second.parameterBound_computable.comp first.parameterBound_computable
  output a := by
    simp [DeterministicProgram.run, first.output a, second.output (f a)]
  time := by
    intro a k hk
    let N := (A.word a).length + 1
    let c := first.exponent
    let d := second.exponent
    let M := (B.word (f a)).length + 1
    have hN : 0 < N := by simp [N]
    have hOne : 1 ≤ N ^ c := Nat.one_le_pow c N hN
    have h₁ := first.time a k hk
    have h₂ := second.time (f a) (first.parameterBound k) (first.bound_parameter a k hk)
    have hM : M ≤ (first.factor k + 1) * N ^ c := by
      calc
        M ≤ first.factor k * N ^ c + 1 :=
          Nat.succ_le_succ ((first.output_length a).trans h₁)
        _ ≤ first.factor k * N ^ c + N ^ c := Nat.add_le_add_left hOne _
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    have h₂' :
        (second.program.run (B.input (f a))).2 ≤
          second.factor (first.parameterBound k) * (first.factor k + 1) ^ d * N ^ (c * d) := by
      calc
        _ ≤ second.factor (first.parameterBound k) * M ^ d := h₂
        _ ≤ second.factor (first.parameterBound k) * (((first.factor k + 1) * N ^ c) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
        _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]
    have hc : N ^ c ≤ N ^ (c + c * d) :=
      Nat.pow_le_pow_right hN (Nat.le_add_right ..)
    have hd : N ^ (c * d) ≤ N ^ (c + c * d) :=
      Nat.pow_le_pow_right hN (Nat.le_add_left ..)
    have hOne' : 1 ≤ N ^ (c + c * d) := hOne.trans hc
    simp only [DeterministicProgram.run, first.output a]
    change _ ≤ (first.factor k +
      second.factor (first.parameterBound k) * (first.factor k + 1) ^ d + 1) * N ^ (c + c * d)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add
      (Nat.add_le_add
        (h₁.trans (Nat.mul_le_mul_left _ hc))
        (h₂'.trans (Nat.mul_le_mul_left _ hd))) hOne'
  bound_parameter a k hk :=
    second.bound_parameter _ _ (first.bound_parameter a k hk)

end FPTAlgorithm

/-- The two sides of a promise are disjoint. No behavior is required outside them. -/
structure PromiseProblem (α : Type) where
  encoding : InstanceEncoding α
  yes : α → Prop
  no : α → Prop
  disjoint : ∀ a, ¬ (yes a ∧ no a)

def PromiseProblem.IsTotal {α : Type} (P : PromiseProblem α) : Prop :=
  ∀ a, P.yes a ∨ P.no a

def PromiseProblem.decision {α : Type} (A : InstanceEncoding α) (yes : α → Prop) :
    PromiseProblem α where
  encoding := A
  yes := yes
  no a := ¬ yes a
  disjoint := fun _ h => h.2 h.1

theorem PromiseProblem.decision_isTotal {α : Type} (A : InstanceEncoding α)
    (yes : α → Prop) : (PromiseProblem.decision A yes).IsTotal :=
  fun a => Classical.em (yes a)

/-- An FPT many-one reduction maps each side of the source promise to the matching side. -/
structure FPTReduction {α β : Type} (P : PromiseProblem α) (Q : PromiseProblem β) where
  map : α → β
  algorithm : FPTAlgorithm P.encoding Q.encoding map
  maps_yes : ∀ a, P.yes a → Q.yes (map a)
  maps_no : ∀ a, P.no a → Q.no (map a)

namespace FPTReduction

variable {α β γ : Type} {P : PromiseProblem α} {Q : PromiseProblem β} {R : PromiseProblem γ}

def identity (P : PromiseProblem α) : FPTReduction P P where
  map := id
  algorithm := FPTAlgorithm.identity P.encoding
  maps_yes := fun _ h => h
  maps_no := fun _ h => h

def comp (first : FPTReduction P Q) (second : FPTReduction Q R) : FPTReduction P R where
  map := second.map ∘ first.map
  algorithm := first.algorithm.comp second.algorithm
  maps_yes a h := second.maps_yes (first.map a) (first.maps_yes a h)
  maps_no a h := second.maps_no (first.map a) (first.maps_no a h)

end FPTReduction

/-- The problem of deciding a word that consists of one Boolean. -/
def boolEncoding : InstanceEncoding Bool where
  parameter := fun _ => 0
  word := fun b => [b]
  injective := by
    intro a b h
    simpa using congrArg Prod.snd h

def boolDecision : PromiseProblem Bool :=
  PromiseProblem.decision boolEncoding (· = true)

/-- A promise problem is fixed-parameter tractable when it reduces in FPT time to
an accept/reject bit. -/
def InFPT {α : Type} (P : PromiseProblem α) : Prop :=
  Nonempty (FPTReduction P boolDecision)

theorem inFPT_of_reduction {α β : Type} {P : PromiseProblem α} {Q : PromiseProblem β}
    (r : FPTReduction P Q) (h : InFPT Q) : InFPT P :=
  h.map (r.comp ·)

/-- The standard Clique-closure characterization of W[1]. The distinguished problem
must be exact parameterized Clique to interpret this predicate as W[1]. -/
def W1 {α γ : Type} (Clique : PromiseProblem γ) (P : PromiseProblem α) : Prop :=
  P.IsTotal ∧ Nonempty (FPTReduction P Clique)

/-- Hardness for promise problems quantifies over total decision problems in W[1]. -/
def W1Hard {β γ : Type} (Clique : PromiseProblem γ) (Q : PromiseProblem β) : Prop :=
  ∀ {α : Type} (P : PromiseProblem α), W1 Clique P → Nonempty (FPTReduction P Q)

theorem w1Hard_of_clique_reduction {β γ : Type} {Clique : PromiseProblem γ}
    {Q : PromiseProblem β} (r : FPTReduction Clique Q) : W1Hard Clique Q :=
  fun _ h => h.2.map (·.comp r)

theorem clique_reduces_of_w1Hard {β γ : Type} {Clique : PromiseProblem γ}
    {Q : PromiseProblem β} (hClique : Clique.IsTotal) (h : W1Hard Clique Q) :
    Nonempty (FPTReduction Clique Q) :=
  h Clique ⟨hClique, ⟨FPTReduction.identity Clique⟩⟩

theorem inFPT_of_w1Hard_inFPT {α β γ : Type} {Clique : PromiseProblem γ}
    {P : PromiseProblem α} {Q : PromiseProblem β} (h : W1Hard Clique Q)
    (hQ : InFPT Q) (hP : W1 Clique P) : InFPT P :=
  (h P hP).elim (fun r => inFPT_of_reduction r hQ)

/-- A Boolean decision can be reduced to any problem with a fixed yes-instance
and a fixed no-instance. The program reads one bit and writes one of two constants. -/
def reduce_boolDecision {α : Type} (P : PromiseProblem α) (yes no : α)
    (hyes : P.yes yes) (hno : P.no no) : FPTReduction boolDecision P where
  map b := if b then yes else no
  algorithm :=
    { program := .selectBit (P.encoding.input yes) (P.encoding.input no)
      factor := fun _ => max
        ((P.encoding.word yes).length + P.encoding.parameter yes + 1)
        ((P.encoding.word no).length + P.encoding.parameter no + 1)
      exponent := 0
      parameterBound := fun _ => max (P.encoding.parameter yes) (P.encoding.parameter no)
      factor_computable := Computable.const _
      parameterBound_computable := Computable.const _
      output := fun b => by cases b <;> rfl
      time := fun b _ _ => by
        cases b <;>
          simp [boolDecision, PromiseProblem.decision, boolEncoding, DeterministicProgram.run]
      bound_parameter := fun b _ _ => by cases b <;> simp }
  maps_yes b h := by
    change b = true at h
    simpa [h] using hyes
  maps_no b h := by
    change b ≠ true at h
    cases b
    · exact hno
    · exact (h rfl).elim

theorem w1_of_inFPT {α γ : Type} {Clique : PromiseProblem γ} {P : PromiseProblem α}
    (hP : P.IsTotal) {yes no : γ} (hy : Clique.yes yes) (hn : Clique.no no)
    (h : InFPT P) : W1 Clique P :=
  ⟨hP, h.map (·.comp (reduce_boolDecision Clique yes no hy hn))⟩

/-- An FPT solver for a W[1]-hard promise problem collapses W[1] to FPT
on all total decision problems. -/
theorem w1_iff_inFPT_of_hardness {α β γ : Type} {Clique : PromiseProblem γ}
    {P : PromiseProblem α} {Q : PromiseProblem β} (hP : P.IsTotal)
    {yes no : γ} (hy : Clique.yes yes) (hn : Clique.no no)
    (h : W1Hard Clique Q) (hQ : InFPT Q) : W1 Clique P ↔ InFPT P :=
  ⟨inFPT_of_w1Hard_inFPT h hQ, w1_of_inFPT hP hy hn⟩

end SubspaceClique.Complexity
