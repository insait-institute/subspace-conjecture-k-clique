module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import SubspaceClique.Complexity

/-! Polynomial cost bounds from bounds on the data inspected by the RAM program. -/

@[expose] public section

namespace SubspaceClique.Complexity

open Polynomial

/-- The state-free sequence of accumulator values of a bounded expression fold. -/
def RamExpr.foldValue (s : RamState) (index accumulator : ℕ) (initial body : RamExpr)
    (n : ℕ) : ℕ :=
  iterateIndexed (fun i a => (body.eval ((s.write index i).write accumulator a)).1)
    (initial.eval s).1 n

theorem RamExpr.fold_eval_value (s : RamState) (index accumulator : ℕ)
    (bound initial body : RamExpr) :
    ((.fold index accumulator bound initial body : RamExpr).eval s).1 =
      foldValue s index accumulator initial body (bound.eval s).1 := by
  simp only [eval, foldValue]
  generalize (bound.eval s).1 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterateIndexed_succ]
    exact congrArg (fun a => (body.eval ((s.write index n).write accumulator a)).1) ih

@[simp] theorem RamExpr.foldValue_succ (s : RamState) (index accumulator : ℕ)
    (initial body : RamExpr) (n : ℕ) :
    foldValue s index accumulator initial body (n + 1) =
      (body.eval ((s.write index n).write accumulator
        (foldValue s index accumulator initial body n))).1 := rfl

/-- An arithmetic fold that implements universal Boolean testing. -/
theorem RamExpr.eval_andFold (s : RamState) (index accumulator : ℕ)
    (bound test : RamExpr) (good : ℕ → Prop) [DecidablePred good]
    (he : ∀ i < (bound.eval s).1, ∀ a,
      (test.eval ((s.write index i).write accumulator a)).1 ≠ 0 ↔ good i) :
    ((.fold index accumulator bound (.lit 1)
      (.binary .and (.load (.lit accumulator)) test) : RamExpr).eval s).1 ≠ 0 ↔
      ∀ i < (bound.eval s).1, good i := by
  rw [fold_eval_value]
  have h (n : ℕ) (hn : n ≤ (bound.eval s).1) :
      foldValue s index accumulator (.lit 1) (.binary .and (.load (.lit accumulator)) test) n ≠ 0 ↔
        ∀ i < n, good i := by
    induction n with
    | zero => simp [foldValue, iterateIndexed, eval]
    | succ n ih =>
      have hnext := he n hn (foldValue s index accumulator (.lit 1)
        (.binary .and (.load (.lit accumulator)) test) n)
      have hprev := ih (Nat.le_of_succ_le hn)
      rw [foldValue_succ]
      simp only [eval, RamBinOp.eval, RamState.write, Function.update_self]
      have hite (p : Prop) [Decidable p] : (if p then (1 : ℕ) else 0) ≠ 0 ↔ p := by
        by_cases hp : p <;> simp [hp]
      rw [hite]
      simp only [RamState.write] at hnext
      rw [hnext, hprev]
      exact ⟨fun ⟨hl, hg⟩ i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (hl i)
        (fun hh => hh ▸ hg), fun hh => ⟨fun i hi => hh i (Nat.lt_succ_of_lt hi), hh n (Nat.lt_succ_self n)⟩⟩
  exact h _ le_rfl

/-- Every arithmetic operand and intermediate value visited in an evaluation is
at most `B`. Only the branch and fold iterations actually evaluated are checked. -/
def RamExpr.ValuesBounded (B : ℕ) (s : RamState) (e : RamExpr) : Prop :=
  (e.eval s).1 ≤ B ∧
  match e with
  | .lit _ | .parameter | .inputLength | .unaryPrefix => s.input.2.length ≤ B
  | .inputBit i | .setupAt i | .load i => i.ValuesBounded B s
  | .binary _ l r => l.ValuesBounded B s ∧ r.ValuesBounded B s
  | .letValue slot a body =>
      a.ValuesBounded B s ∧ body.ValuesBounded B (s.write slot (a.eval s).1)
  | .branch g t f =>
      g.ValuesBounded B s ∧ (if (g.eval s).1 = 0 then f.ValuesBounded B s else t.ValuesBounded B s)
  | .fold index accumulator bound initial body =>
      bound.ValuesBounded B s ∧ initial.ValuesBounded B s ∧
        ∀ i < (bound.eval s).1,
          body.ValuesBounded B ((s.write index i).write accumulator
            (foldValue s index accumulator initial body i))

theorem RamExpr.ValuesBounded.value_le {B : ℕ} {s : RamState} {e : RamExpr}
    (h : e.ValuesBounded B s) : (e.eval s).1 ≤ B := by
  cases e <;> exact h.1

theorem indicator_le_one (p : Prop) [Decidable p] : (if p then (1 : ℕ) else 0) ≤ 1 := by
  by_cases hp : p <;> simp [hp]

theorem RamExpr.bound_lit {B n : ℕ} {s : RamState}
    (hn : n ≤ B) (hl : s.input.2.length ≤ B) : (lit n).ValuesBounded B s :=
  ⟨by simpa only [eval] using hn, hl⟩

theorem RamExpr.bound_parameter {B : ℕ} {s : RamState} (hp : s.input.1 ≤ B)
    (hl : s.input.2.length ≤ B) : parameter.ValuesBounded B s :=
  ⟨by simpa only [eval] using hp, hl⟩

theorem RamExpr.bound_load_lit {B index : ℕ} {s : RamState}
    (hi : index ≤ B) (hv : s.registers index ≤ B) (hl : s.input.2.length ≤ B) :
    (load (lit index)).ValuesBounded B s :=
  ⟨by simpa only [eval] using hv, bound_lit hi hl⟩

theorem RamExpr.bound_setup_lit {B index : ℕ} {s : RamState}
    (hi : index ≤ B) (hv : s.setup[index]?.getD 0 ≤ B) (hl : s.input.2.length ≤ B) :
    (setupAt (lit index)).ValuesBounded B s :=
  ⟨by simpa only [eval] using hv, bound_lit hi hl⟩

theorem RamExpr.bound_inputBit {B : ℕ} {s : RamState} {i : RamExpr}
    (hB : 1 ≤ B) (hi : i.ValuesBounded B s) : (inputBit i).ValuesBounded B s := by
  refine ⟨?_, hi⟩
  simp only [eval]
  exact (indicator_le_one _).trans hB

theorem RamExpr.bound_binary {B : ℕ} {s : RamState} {op : RamBinOp} {l r : RamExpr}
    (hl : l.ValuesBounded B s) (hr : r.ValuesBounded B s)
    (h : op.eval (l.eval s).1 (r.eval s).1 ≤ B) :
    (binary op l r).ValuesBounded B s :=
  ⟨by simpa only [eval] using h, hl, hr⟩

theorem RamExpr.bound_branch {B : ℕ} {s : RamState} {g t f : RamExpr}
    (hg : g.ValuesBounded B s) (ht : t.ValuesBounded B s) (hf : f.ValuesBounded B s) :
    (branch g t f).ValuesBounded B s := by
  by_cases hz : (g.eval s).1 = 0
  · exact ⟨by simpa only [eval, ite_eq_left hz] using hf.value_le, hg,
      by simpa only [ite_eq_left hz] using hf⟩
  · exact ⟨by simpa only [eval, ite_eq_right hz] using ht.value_le, hg,
      by simpa only [ite_eq_right hz] using ht⟩

theorem RamExpr.bound_letValue {B slot : ℕ} {s : RamState} {a b : RamExpr}
    (ha : a.ValuesBounded B s) (hb : b.ValuesBounded B (s.write slot (a.eval s).1)) :
    (letValue slot a b).ValuesBounded B s :=
  ⟨by simpa only [eval] using hb.value_le, ha, hb⟩

theorem RamExpr.bound_fold {B index accumulator : ℕ} {s : RamState}
    {bound initial body : RamExpr}
    (hb : bound.ValuesBounded B s) (hi : initial.ValuesBounded B s)
    (hs : ∀ i < (bound.eval s).1,
      body.ValuesBounded B ((s.write index i).write accumulator
        (foldValue s index accumulator initial body i))) :
    (fold index accumulator bound initial body).ValuesBounded B s := by
  refine ⟨?_, hb, hi, hs⟩
  rw [fold_eval_value]
  generalize he : (bound.eval s).1 = n
  cases n with
  | zero => exact hi.value_le
  | succ n => rw [foldValue_succ]; exact (hs n (he ▸ Nat.lt_succ_self n)).value_le

/-- Boolean operands and the outcome of an arithmetic comparison exceed neither one nor the
supplied bound. -/
theorem RamExpr.bound_test {B : ℕ} {s : RamState} {l r : RamExpr}
    (hB : 1 ≤ B) (hl : l.ValuesBounded B s) (hr : r.ValuesBounded B s)
    {op : RamBinOp} (hop : op = .lt ∨ op = .eq ∨ op = .and ∨ op = .or) :
    (binary op l r).ValuesBounded B s := by
  apply bound_binary hl hr
  rcases hop with rfl | rfl | rfl | rfl <;> exact (indicator_le_one _).trans hB

/-- In a Boolean conjunction fold, the accumulator always has value zero or one. -/
theorem RamExpr.bound_andFold {B index accumulator : ℕ} {s : RamState}
    {bound test : RamExpr} (hB : 1 ≤ B) (hlength : s.input.2.length ≤ B)
    (haddr : accumulator ≤ B) (hb : bound.ValuesBounded B s)
    (ht : ∀ i < (bound.eval s).1, ∀ a ≤ 1,
      test.ValuesBounded B ((s.write index i).write accumulator a)) :
    (fold index accumulator bound (.lit 1)
      (.binary .and (.load (.lit accumulator)) test)).ValuesBounded B s := by
  let body := binary .and (.load (.lit accumulator)) test
  have ha (i : ℕ) : foldValue s index accumulator (.lit 1) body i ≤ 1 := by
    cases i with
    | zero => simp [foldValue, eval, iterateIndexed]
    | succ i =>
      rw [foldValue_succ]
      simp only [body, eval, RamBinOp.eval]
      exact indicator_le_one _
  apply bound_fold hb (show (.lit 1 : RamExpr).ValuesBounded B s from ⟨hB, hlength⟩)
  intro i hi
  apply bound_test hB _ (ht i hi _ (ha i)) (by simp)
  have hc := (ha i).trans hB
  refine ⟨?_, haddr, hlength⟩
  simpa only [eval, RamState.write, Function.update_self] using hc

/-- A polynomial that bounds the work of an expression whose values are bounded by its argument. -/
noncomputable def RamExpr.work : RamExpr → ℕ[X]
  | .lit _ | .parameter | .inputLength | .unaryPrefix => X + 1
  | .inputBit i => i.work + X + 1
  | .setupAt i | .load i => i.work + 2 * X + 1
  | .binary _ a b => a.work + b.work + (3 * X + 1) ^ 2
  | .letValue slot a b => a.work + b.work + C slot + X + 1
  | .branch g t f => g.work + t.work + f.work + 1
  | .fold index accumulator bound initial body =>
      bound.work + initial.work + 1 + X * (body.work + C index + C accumulator + 2 * X + 1)

private theorem RamExpr.foldValue_le {B : ℕ} {s : RamState} {index accumulator : ℕ}
    {bound initial body : RamExpr}
    (hi : initial.ValuesBounded B s)
    (hstep : ∀ i < (bound.eval s).1, body.ValuesBounded B ((s.write index i).write accumulator
      (foldValue s index accumulator initial body i)))
    (i : ℕ) (his : i ≤ (bound.eval s).1) :
    foldValue s index accumulator initial body i ≤ B := by
  cases i with
  | zero => exact hi.value_le
  | succ i =>
    have h := (hstep i his).value_le
    simpa only [foldValue, iterateIndexed_succ] using h

theorem RamExpr.eval_cost_le_work (e : RamExpr) (s : RamState) (B : ℕ)
    (h : e.ValuesBounded B s) : (e.eval s).2 ≤ e.work.eval B := by
  induction e generalizing s with
  | lit n => simpa [work, eval] using Nat.add_le_add_right h.1 1
  | parameter => simpa [work, eval] using Nat.add_le_add_right h.1 1
  | inputLength => simpa [work, eval] using Nat.add_le_add_right h.1 1
  | unaryPrefix => simpa [work, eval] using Nat.add_le_add_right h.2 1
  | inputBit i ih =>
    have he := ih s h.2
    have hv := h.2.value_le
    simp [work, eval]
    omega
  | setupAt i ih | load i ih =>
    have he := ih s h.2
    have hv := h.2.value_le
    have hval := h.1
    simp only [eval] at hval
    simp [work, eval]
    omega
  | binary op a b iha ihb =>
    obtain ⟨ho, ha, hb⟩ := h
    have he := iha s ha
    have hf := ihb s hb
    have hp : op.cost (a.eval s).1 (b.eval s).1 ≤ (3 * B + 1) ^ 2 := by
      unfold RamBinOp.cost
      have hv : op.eval (a.eval s).1 (b.eval s).1 ≤ B := ho
      exact Nat.pow_le_pow_left (by have := ha.value_le; have := hb.value_le; omega) _
    simpa [work, eval] using Nat.add_le_add (Nat.add_le_add he hf) hp
  | letValue slot a b iha ihb =>
    obtain ⟨_, ha, hb⟩ := h
    have he := iha s ha
    have hf := ihb _ hb
    have hv := ha.value_le
    simp [work, eval]
    omega
  | branch g t f ihg iht ihf =>
    obtain ⟨_, hg, hm⟩ := h
    have he := ihg s hg
    by_cases hz : (g.eval s).1 = 0
    · have hfb : f.ValuesBounded B s := by simpa only [ite_eq_left hz] using hm
      have hf := ihf s hfb
      simp [work, eval, hz]
      omega
    · have htb : t.ValuesBounded B s := by simpa only [ite_eq_right hz] using hm
      have ht := iht s htb
      simp [work, eval, hz]
      omega
  | fold index accumulator bound initial body ihb ihi ihop =>
    obtain ⟨_, hbound, hinit, hstep⟩ := h
    let step := body.work.eval B + index + accumulator + 2 * B + 1
    have hv := (eval_fold_of_invariant s index accumulator bound initial body
      (foldValue s index accumulator initial body) step rfl (by
        intro i hi
        refine ⟨?_, ?_⟩
        · simp only [foldValue, iterateIndexed_succ]
        · have hb := ihop _ (hstep i hi)
          have hacc := foldValue_le hinit hstep i hi.le
          have hindex := hi.le.trans hbound.value_le
          dsimp [step]
          omega)).2
    apply hv.trans
    have hmul := Nat.mul_le_mul_right step hbound.value_le
    dsimp [step] at hmul
    simp [work, step, eval_add, eval_mul]
    have hb := ihb s hbound
    have hi := ihi s hinit
    omega

end SubspaceClique.Complexity
