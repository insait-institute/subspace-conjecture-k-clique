module

public import SubspaceClique.HardnessClock

/-! The deterministic reduction and its complexity consequences. -/

@[expose] public section

namespace SubspaceClique

open Complexity

/-- For fixed `R`, the online RAM computation is bounded by a computable
function of the source parameter times a power of its input length. The
exponent is linear in `R`. -/
theorem deterministic_clique_running_time (R : ℕ) (hR : 2 ≤ R) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ x : MatrixClique,
      ((cliqueStage R hR).run (matrixCliqueEncoding.input x)).2 ≤
        f x.1 * (x.2.word.length + 1) ^ cliqueClockExponent R :=
  ⟨(cliqueReductionClock R hR).factor, (cliqueReductionClock R hR).factor_computable,
    fun x => (cliqueReductionClock R hR).bounds x x.1 le_rfl⟩

/-- An absolute coefficient controls the exponent for all `R`. -/
theorem cliqueClockExponent_linear : ∃ c : ℕ, ∀ R, cliqueClockExponent R ≤ c * (R + 1) := by
  refine ⟨4 * cliqueWork.natDegree + 2, fun R => ?_⟩
  unfold cliqueClockExponent
  calc
    _ ≤ (4 * (R + 1)) * cliqueWork.natDegree + 2 * (R + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
    _ = _ := by ring

/-- Uniform setup and online execution have a joint FPT bound in their respective
cost units. The setup trace is a bounded evaluation in mathlib's partial-recursive
machine model, and the online bound counts the RAM operations and output writes. -/
theorem deterministic_clique_total_time (R : ℕ) (hR : 2 ≤ R) :
    ∃ (code : Nat.Partrec.Code) (fuel factor : ℕ → ℕ),
      Computable fuel ∧ Computable factor ∧
      (∀ r, code.evaln (fuel r) r = some (Encodable.encode (protocolSetup R hR r))) ∧
      ∀ (x : MatrixClique), fuel x.1 + ((cliqueStage R hR).run (matrixCliqueEncoding.input x)).2 ≤
        factor x.1 * (x.2.word.length + 1) ^ cliqueClockExponent R := by
  obtain ⟨code, fuel, factor, hfuel, hfactor, htrace, hbound⟩ :=
    totalHybridRuntime_of_clock (cliqueReductionClock R hR)
  exact ⟨code, fuel, factor, hfuel, hfactor, htrace, fun x => hbound x x.1 le_rfl⟩

/-- The same total bound in terms of the number of input vertices, as in the
paper. The adjacency-matrix word contributes at most a constant times `(n + 1)^2`. -/
theorem deterministic_clique_total_time_vertices (R : ℕ) (hR : 2 ≤ R) :
    ∃ (code : Nat.Partrec.Code) (fuel factor : ℕ → ℕ),
      Computable fuel ∧ Computable factor ∧
      (∀ r, code.evaln (fuel r) r = some (Encodable.encode (protocolSetup R hR r))) ∧
      ∀ (x : MatrixClique), fuel x.1 + ((cliqueStage R hR).run (matrixCliqueEncoding.input x)).2 ≤
        factor x.1 * (x.2.n + 1) ^ (2 * cliqueClockExponent R) := by
  obtain ⟨code, fuel, factor, hfuel, hfactor, htrace, hbound⟩ :=
    deterministic_clique_total_time R hR
  let c := cliqueClockExponent R
  let f (r : ℕ) := factor r * 2 ^ c
  have hf : Computable f :=
    (Primrec₂.to_comp Primrec.nat_mul).comp hfactor (Computable.const (2 ^ c))
  refine ⟨code, fuel, f, hfuel, hf, htrace, fun x => (hbound x).trans ?_⟩
  have hn : x.2.word.length + 1 ≤ 2 * (x.2.n + 1)^2 := by
    rw [GraphMatrix.word_length]
    nlinarith
  calc
    _ ≤ factor x.1 * (2 * (x.2.n + 1)^2)^c :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn c)
    _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc]

/-- The uniform deterministic FPT promise reduction from exact Clique to the
polynomial gap problem on partite graphs. -/
theorem deterministic_polynomial_gap_reduction {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    Nonempty (FPTReduction matrixCliqueProblem (matrixGapProblem ε hε hε')) := by
  obtain ⟨R, hR, hgap⟩ := exists_gap_degree hε
  exact ⟨certifiedMatrixGapReduction hε hε' hR hgap (cliqueReductionClock R hR)⟩

/-- The polynomial gap problem on partite graphs is W[1]-hard, using the
standard characterization by FPT reducibility to exact parameterized Clique. -/
theorem matrixGap_w1Hard {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    W1Hard matrixCliqueProblem (matrixGapProblem ε hε hε') := by
  obtain ⟨reduction⟩ := deterministic_polynomial_gap_reduction hε hε'
  exact w1Hard_of_clique_reduction reduction

/-- A deterministic FPT solver for the polynomial gap yields the collapse
`FPT = W[1]` on total decision problems in the encoded model. -/
theorem matrixGap_solver_collapse {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (solve : InFPT (matrixGapProblem ε hε hε')) {α : Type}
    (P : PromiseProblem α) (hP : P.IsTotal) :
    W1 matrixCliqueProblem P ↔ InFPT P :=
  matrixGap_solver_collapse_of_hardness hε hε' (matrixGap_w1Hard hε hε') solve P hP

end SubspaceClique
