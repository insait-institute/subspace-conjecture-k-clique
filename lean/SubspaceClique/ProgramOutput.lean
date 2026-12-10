module

public import SubspaceClique.OnlineCheck
public import SubspaceClique.ReductionProgram
public import Mathlib.Tactic.FinCases

/-! Composition and explicit output costs of the outer reduction program. -/

@[expose] public section

namespace SubspaceClique.ReductionProgram

open Complexity

@[local simp] private theorem write_outputRev (s : RamState) (i v : ℕ) :
    (s.write i v).outputRev = s.outputRev := rfl

private theorem exec_seq (s : RamState) (a b : RamCommand) :
    (RamCommand.seq a b).exec s = b.exec (a.exec s) := rfl

/-- The state after generating the parameter and graph header, before the matrix cells. -/
def packedMatrixState (s : RamState) : RamState :=
  let s := (put 1 chooseDigits).exec s
  let s := (put 2 (.binary .pow labelBase digits)).exec s
  let s := (put 3 (.binary .mul siteCount labelCount)).exec s
  let s := (RamCommand.setParameter siteCount).exec s
  (header vertices).exec s

theorem packedOutput_eq_emitTable (s : RamState) :
    packedOutput.exec s =
      (RamCommand.emitTable 6 (.binary .mul vertices vertices) matrixCell).exec
        (packedMatrixState s) := by
  simp only [packedOutput, packedMatrixState, exec_seq]

private theorem emitTable_readonly (s : RamState) (idx : ℕ) (bound body : RamExpr) :
    let out := (RamCommand.emitTable idx bound body).exec s
    out.input = s.input ∧ out.setup = s.setup ∧ out.registers = s.registers := by
  simp only [RamCommand.exec]
  generalize (bound.eval s).1 = N
  induction N with
  | zero => simp
  | succ N ih => simpa only [iterateIndexed_succ] using ih

/-- The header consists of a unary vertex count followed by a zero separator. -/
theorem header_spec (s : RamState) (e : RamExpr) {N : ℕ} (hN : (e.eval s).1 = N) :
    let out := (header e).exec s
    out.input = s.input ∧ out.setup = s.setup ∧ out.registers = s.registers ∧
    out.outputParameter = s.outputParameter ∧
    out.outputRev = false :: List.replicate N true ++ s.outputRev ∧
    out.ticks ≤ s.ticks + (e.eval s).2 + 3 + N * (N + 9) := by
  let mid := (RamCommand.emitTable 6 e one).exec s
  have hm := emitTable_readonly s 6 e one
  obtain ⟨hrev, hticks, hparam⟩ :=
    RamCommand.exec_emitTable s 6 e one (fun _ => true) (N + 9) (by
      intro i hi
      simp only [hN] at hi
      simp only [one, RamExpr.eval]
      dsimp
      constructor
      · decide
      · omega)
  change mid.input = s.input ∧ mid.setup = s.setup ∧ mid.registers = s.registers at hm
  change mid.outputRev = _ at hrev
  change mid.ticks ≤ _ at hticks
  change mid.outputParameter = s.outputParameter at hparam
  rw [hN] at hrev hticks
  simp only [List.map_const', List.length_range, List.reverse_replicate] at hrev
  change mid.input = s.input ∧ mid.setup = s.setup ∧ mid.registers = s.registers ∧
    mid.outputParameter = s.outputParameter ∧
    false :: mid.outputRev = false :: List.replicate N true ++ s.outputRev ∧
    mid.ticks + 1 + 1 ≤ _
  exact ⟨hm.1, hm.2.1, hm.2.2, hparam, congrArg (List.cons false) hrev, by omega⟩

/-- Values of the registers and the cost of the fixed prefix before emitting the cells. -/
theorem packedMatrixState_spec (s : RamState) {d K L N B : ℕ}
    (hd : (chooseDigits.eval s).1 = d) (hK : s.setup[1]?.getD 0 = K)
    (hL : s.setup[2]?.getD 0 = L) (hN : K * L ^ d = N)
    (hKd : K ≤ B) (hLd : L ≤ B) (hdB : d ≤ B) (hpowB : L ^ d ≤ B) (hNB : N ≤ B) :
    let out := packedMatrixState s
    out.input = s.input ∧ out.setup = s.setup ∧
    out.registers 0 = s.registers 0 ∧ out.registers 1 = d ∧
    out.registers 2 = L ^ d ∧ out.registers 3 = N ∧
    out.outputParameter = K ∧ out.outputRev = false :: List.replicate N true ++ s.outputRev ∧
    out.ticks ≤ s.ticks + (chooseDigits.eval s).2 +
       (10 * B + 54 + 2 * (3 * B + 1) ^ 2 + N * (N + 9)) := by
  let pre := (RamCommand.setParameter siteCount).exec
    ((put 3 (.binary .mul siteCount labelCount)).exec
      ((put 2 (.binary .pow labelBase digits)).exec ((put 1 chooseDigits).exec s)))
  have hb : (vertices.eval pre).1 = N := by
    simp [pre, put, siteCount, labelCount, labelBase, digits, vertices, entry, get,
      RamCommand.exec, RamExpr.eval, RamBinOp.eval, hd, hK, hL, hN]
  have hs := header_spec pre vertices hb
  have hpre :
      pre.input = s.input ∧ pre.setup = s.setup ∧ pre.registers 0 = s.registers 0 ∧
      pre.registers 1 = d ∧ pre.registers 2 = L ^ d ∧ pre.registers 3 = N ∧
      pre.outputParameter = K ∧ pre.outputRev = s.outputRev := by
    simp [pre, put, siteCount, labelCount, labelBase, digits, entry, get,
      RamCommand.exec, RamExpr.eval, RamBinOp.eval, hd, hK, hL, hN]
  have htpre : pre.ticks ≤ s.ticks + (chooseDigits.eval s).2 +
      (9 * B + 43 + 2 * (3 * B + 1) ^ 2) := by
    have hp : RamBinOp.pow.cost L d ≤ (3 * B + 1) ^ 2 := by
      change (L + d + L ^ d + 1) ^ 2 ≤ _
      exact Nat.pow_le_pow_left (by omega) _
    have hm : RamBinOp.mul.cost K (L ^ d) ≤ (3 * B + 1) ^ 2 := by
      change (K + L ^ d + K * L ^ d + 1) ^ 2 ≤ _
      rw [hN]
      exact Nat.pow_le_pow_left (by omega) _
    simp [pre, put, siteCount, labelCount, labelBase, digits, entry, get,
      RamCommand.exec, RamExpr.eval, RamBinOp.eval, hd, hK, hL, hN]
    omega
  have hv : (vertices.eval pre).2 = N + 8 := by
    simp [vertices, get, RamExpr.eval, hpre.2.2.2.2.2.1]
    omega
  obtain ⟨hin, hset, hreg, hparam, hrev, hticks⟩ := hs
  obtain ⟨hin', hset', h0, h1, h2, h3, hp', hr'⟩ := hpre
  rw [hv] at hticks
  dsimp only
  rw [show packedMatrixState s = (header vertices).exec pre from rfl]
  refine ⟨hin.trans hin', hset.trans hset', ?_, ?_, ?_, ?_, hparam.trans hp', ?_, ?_⟩
  · rw [hreg, h0]
  · rw [hreg, h1]
  · rw [hreg, h2]
  · rw [hreg, h3]
  · rw [hrev, hr']
  · omega

/-- Final matrix words and an explicit time bound from one certified cell computation. -/
theorem packedOutput_spec (s : RamState) {d K L N B cellCost : ℕ}
    (hd : (chooseDigits.eval s).1 = d) (hK : s.setup[1]?.getD 0 = K)
    (hL : s.setup[2]?.getD 0 = L) (hN : K * L ^ d = N)
    (hKd : K ≤ B) (hLd : L ≤ B) (hdB : d ≤ B) (hpowB : L ^ d ≤ B)
    (hNB : N ≤ B) (hsqB : N * N ≤ B) (cell : ℕ → Bool)
    (hcell : ∀ i < N * N,
      let e := matrixCell.eval ((packedMatrixState s).write 6 i)
      (e.1 != 0) = cell i ∧ e.2 ≤ cellCost) :
    let out := packedOutput.exec s
    out.outputParameter = K ∧
    out.outputRev.reverse =
      s.outputRev.reverse ++ (List.replicate N true ++ false :: (List.range (N * N)).map cell) ∧
    out.ticks ≤ s.ticks + (chooseDigits.eval s).2 +
      (12 * B + 71 + 3 * (3 * B + 1) ^ 2 + N * (N + 9) + N * N * (cellCost + B + 7)) := by
  let initial := packedMatrixState s
  let bound : RamExpr := .binary .mul vertices vertices
  obtain ⟨_, _, _, _, _, hreg, hparam, hheader, hinit⟩ :=
    packedMatrixState_spec s hd hK hL hN hKd hLd hdB hpowB hNB
  have hb : (bound.eval initial).1 = N * N := by
    simp [bound, vertices, get, RamExpr.eval, RamBinOp.eval, initial, hreg]
  have hc : (bound.eval initial).2 ≤ 2 * B + 16 + (3 * B + 1) ^ 2 := by
    have hmul : RamBinOp.mul.cost N N ≤ (3 * B + 1) ^ 2 := by
      change (N + N + N * N + 1) ^ 2 ≤ _
      exact Nat.pow_le_pow_left (by omega) _
    simp [bound, vertices, get, RamExpr.eval, RamBinOp.eval, initial, hreg]
    omega
  obtain ⟨hword, hticks, hp⟩ := RamCommand.exec_emitTable initial 6 bound matrixCell cell
    (cellCost + B + 7) (by
      intro i hi
      rw [hb] at hi
      obtain ⟨hv, ht⟩ := hcell i hi
      change (matrixCell.eval (initial.write 6 i)).2 ≤ cellCost at ht
      exact ⟨hv, by omega⟩)
  rw [packedOutput_eq_emitTable]
  rw [hb] at hword hticks
  refine ⟨hp.trans hparam, ?_, ?_⟩
  · rw [hword, hheader]
    simp [List.append_assoc]
  · change (RamCommand.emitTable 6 bound matrixCell |>.exec initial).ticks ≤ _
    change initial.ticks ≤ _ at hinit
    omega

def onlineGuard : RamExpr :=
  .binary .or (.binary .lt .parameter (.lit 2)) (.binary .eq order zero)

/-- The state after reading the vertex count and deciding whether the input is trivial. -/
def onlineBranchState (s : RamState) : RamState :=
  let parsed := (put 0 .unaryPrefix).exec s
  { parsed with ticks := parsed.ticks + (onlineGuard.eval parsed).2 + 1 }

theorem onlineBranchState_spec (s : RamState) (M : GraphMatrix) (hword : s.input.2 = M.word) :
    let mid := onlineBranchState s
    mid.input = s.input ∧ mid.setup = s.setup ∧
    mid.registers 0 = M.n ∧ mid.outputRev = s.outputRev ∧
    mid.ticks ≤ s.ticks + M.word.length + 2 * M.n + s.input.1 + 27 +
      (s.input.1 + 4) ^ 2 + (M.n + 2) ^ 2 := by
  let parsed := (put 0 .unaryPrefix).exec s
  have hparsed : parsed.input = s.input ∧ parsed.setup = s.setup ∧
      parsed.registers 0 = M.n ∧ parsed.outputRev = s.outputRev ∧
      parsed.ticks = s.ticks + M.word.length + M.n + 3 := by
    simp [parsed, put, RamCommand.exec, RamExpr.eval, hword]
    omega
  obtain ⟨hin, hsetup, hn, hrev, hcost⟩ := hparsed
  change parsed.input = s.input ∧ parsed.setup = s.setup ∧ parsed.registers 0 = M.n ∧
    parsed.outputRev = s.outputRev ∧ parsed.ticks + (onlineGuard.eval parsed).2 + 1 ≤ _
  refine ⟨hin, hsetup, hn, hrev, ?_⟩
  rw [hcost]
  have hr : RamBinOp.lt.cost s.input.1 2 ≤ (s.input.1 + 4) ^ 2 := by
    change (s.input.1 + 2 + (if s.input.1 < 2 then 1 else 0) + 1) ^ 2 ≤ _
    apply Nat.pow_le_pow_left
    split <;> omega
  have hm : RamBinOp.eq.cost M.n 0 ≤ (M.n + 2) ^ 2 := by
    change (M.n + 0 + (if M.n = 0 then 1 else 0) + 1) ^ 2 ≤ _
    apply Nat.pow_le_pow_left
    split <;> omega
  have hor (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) : RamBinOp.or.cost a b ≤ 16 := by
    change (a + b + (if a ≠ 0 ∨ b ≠ 0 then 1 else 0) + 1) ^ 2 ≤ 4 ^ 2
    apply Nat.pow_le_pow_left
    split <;> omega
  have h₁ : RamBinOp.lt.eval s.input.1 2 ≤ 1 := by
    change (if s.input.1 < 2 then 1 else 0) ≤ 1
    split <;> omega
  have h₂ : RamBinOp.eq.eval M.n 0 ≤ 1 := by
    change (if M.n = 0 then 1 else 0) ≤ 1
    split <;> omega
  have ho := hor _ _ h₁ h₂
  simp only [onlineGuard, RamExpr.eval, order, get, zero, hin, hn]
  omega

theorem onlineProgram_eq_of_word (s : RamState) (M : GraphMatrix) (hword : s.input.2 = M.word) :
    onlineProgram.exec s =
      if s.input.1 < 2 ∨ M.n = 0 then trivialOutput.exec (onlineBranchState s)
      else packedOutput.exec (onlineBranchState s) := by
  let parsed := (put 0 .unaryPrefix).exec s
  have hinput : parsed.input = s.input := rfl
  have horder : parsed.registers 0 = M.n := by simp [parsed, put, RamCommand.exec, RamExpr.eval, hword]
  have hg : (onlineGuard.eval parsed).1 = (if s.input.1 < 2 ∨ M.n = 0 then 1 else 0) := by
    by_cases hr : s.input.1 < 2 <;> by_cases hn : M.n = 0 <;>
      simp [onlineGuard, RamExpr.eval, RamBinOp.eval, order, get, zero, hinput, horder, hr, hn]
  simp only [onlineProgram, exec_seq]
  change (if (onlineGuard.eval parsed).1 = 0 then packedOutput.exec (onlineBranchState s)
    else trivialOutput.exec (onlineBranchState s)) = _
  rw [hg]
  split <;> simp

/-- The two fixed outputs are the complete and edgeless graphs on two vertices. -/
def trivialMatrix (yes : Bool) : GraphMatrix where
  n := 2
  bits := [false, yes, yes, false]
  length_bits := rfl
  symmetric := by cases yes <;> decide
  loopless := by cases yes <;> decide

theorem trivialMatrix_graph_true : (trivialMatrix true).graph = ⊤ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem trivialMatrix_graph_false : (trivialMatrix false).graph = ⊥ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def trivialCliqueInstance (r n : ℕ) : MatrixClique :=
  (2, trivialMatrix (decide (r = 0 ∨ (r = 1 ∧ 0 < n))))

theorem trivialOutput_spec (s : RamState) :
    let out := trivialOutput.exec s
    let target := trivialCliqueInstance s.input.1 (s.registers 0)
    out.outputParameter = target.1 ∧
    out.outputRev.reverse = s.outputRev.reverse ++ target.2.word ∧
    out.ticks ≤ s.ticks + 125 + 4 * s.input.1 + 2 * s.registers 0 +
      2 * ((s.input.1 + 2) ^ 2 + (s.input.1 + 3) ^ 2 + (s.registers 0 + 2) ^ 2) := by
  have h₁ : RamBinOp.eq.cost s.input.1 1 ≤ (s.input.1 + 3) ^ 2 := by
    change (s.input.1 + 1 + (if s.input.1 = 1 then 1 else 0) + 1) ^ 2 ≤ _
    apply Nat.pow_le_pow_left
    split <;> omega
  have hzero : RamBinOp.eq.cost s.input.1 0 ≤ (s.input.1 + 2) ^ 2 := by
    change (s.input.1 + 0 + (if s.input.1 = 0 then 1 else 0) + 1) ^ 2 ≤ _
    apply Nat.pow_le_pow_left
    split <;> omega
  have hp : RamBinOp.lt.cost 0 (s.registers 0) ≤ (s.registers 0 + 2) ^ 2 := by
    change (0 + s.registers 0 + (if 0 < s.registers 0 then 1 else 0) + 1) ^ 2 ≤ _
    apply Nat.pow_le_pow_left
    split <;> omega
  have hboolCost : ∀ a b : Fin 2, RamBinOp.and.cost a b ≤ 16 ∧ RamBinOp.or.cost a b ≤ 16 := by
    decide
  have ha00 := hboolCost 0 0
  have ha01 := hboolCost 0 1
  have ha10 := hboolCost 1 0
  have ha11 := hboolCost 1 1
  simp only [Fin.val_zero, Fin.val_one] at ha00 ha01 ha10 ha11
  by_cases hr₀ : s.input.1 = 0 <;> by_cases hr₁ : s.input.1 = 1 <;>
    by_cases hn : 0 < s.registers 0 <;>
    simp [trivialOutput, trivialOutput.trivialYes, header, order, get, one, zero, RamCommand.exec,
      RamExpr.eval, RamBinOp.eval, iterateIndexed_succ, trivialCliqueInstance, trivialMatrix,
      GraphMatrix.word, hr₀, hr₁, hn] <;>
    (try simp [hr₀, hr₁] at hzero h₁) <;> omega

theorem trivial_source_yes_iff {r : ℕ} (M : GraphMatrix) (ht : r < 2 ∨ M.n = 0) :
    r ≤ M.graph.cliqueNum ↔ r = 0 ∨ (r = 1 ∧ 0 < M.n) := by
  by_cases hn : 0 < M.n
  · let : Nonempty (Fin M.n) := ⟨⟨0, hn⟩⟩
    have hclique := Nat.pos_of_ne_zero (M.graph.cliqueNum_ne_zero_of_finite)
    have hr := ht.resolve_right (by omega)
    omega
  · let : IsEmpty (Fin M.n) := ⟨fun i => (hn (Nat.zero_lt_of_lt i.isLt)).elim⟩
    rw [M.graph.cliqueNum_of_isEmpty]
    omega

theorem trivialCliqueInstance_correct {ε : ℝ} (hε : 0 < ε) {r : ℕ} (M : GraphMatrix)
    (ht : r < 2 ∨ M.n = 0) :
    let out := trivialCliqueInstance r M.n
    out.2.graph.Colorable out.1 ∧
      (matrixCliqueYes (r, M) → out.2.graph.cliqueNum = out.1) ∧
      (¬matrixCliqueYes (r, M) → (out.2.graph.cliqueNum : ℝ) < (out.1 : ℝ) ^ ε) := by
  let out := trivialCliqueInstance r M.n
  have hcolor : out.2.graph.Colorable 2 := by
    simpa [out, trivialCliqueInstance, trivialMatrix] using out.2.graph.colorable_of_fintype
  refine ⟨hcolor, ?_, ?_⟩
  · intro h
    have hyes := (trivial_source_yes_iff M ht).mp h
    have hb : decide (r = 0 ∨ (r = 1 ∧ 0 < M.n)) = true := decide_eq_true hyes
    have heq : out = (2, trivialMatrix true) := congrArg (fun b => (2, trivialMatrix b)) hb
    change out.2.graph.cliqueNum = out.1
    rw [heq]
    simp [trivialMatrix_graph_true]
    rfl
  · intro h
    have hno : ¬ (r = 0 ∨ (r = 1 ∧ 0 < M.n)) :=
      fun hyes => h ((trivial_source_yes_iff M ht).mpr hyes)
    have hb : decide (r = 0 ∨ (r = 1 ∧ 0 < M.n)) = false := decide_eq_false hno
    have heq : out = (2, trivialMatrix false) := congrArg (fun b => (2, trivialMatrix b)) hb
    change (out.2.graph.cliqueNum : ℝ) < (out.1 : ℝ) ^ ε
    rw [heq]
    rw [trivialMatrix_graph_false]
    change ((⊥ : SimpleGraph (Fin 2)).cliqueNum : ℝ) < (2 : ℝ) ^ ε
    simpa using Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hε

end SubspaceClique.ReductionProgram
