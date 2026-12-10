module

public import SubspaceClique.Reduction

/-!
# Polynomial gap on all finite inputs

The graph-level reduction of Theorem 1.1, including the fixed outputs used for
small clique parameters and for empty source graphs.
-/

@[expose] public section

namespace SubspaceClique

/-- The nontrivial construction uses one part per site. The fixed outputs each use
two parts. -/
def ordinaryGapParameter (r R n : ℕ) : ℕ :=
  if 2 ≤ r ∧ 0 < n then reductionFieldOrder r R ^ R else 2

theorem ordinaryGapParameter_le (r R n : ℕ) :
    ordinaryGapParameter r R n ≤ max 2 (reductionFieldOrder r R ^ R) := by
  unfold ordinaryGapParameter
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem ordinaryGapParameter_pos (r R n : ℕ) : 0 < ordinaryGapParameter r R n := by
  unfold ordinaryGapParameter
  split
  · exact Nat.pow_pos (fieldOrder_pos _ _ _)
  · decide

/-- For each positive exponent, the paper's reduction has a polynomial clique gap on
every finite ordinary clique instance. The two fixed outputs account for the constant
term in the vertex bound. -/
theorem polynomial_gap_all_inputs {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ (r : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
      let n := Nat.card V
      let q := reductionFieldOrder r R
      let K := ordinaryGapParameter r R n
      ∃ (Out : Type) (_ : Finite Out) (H : SimpleGraph Out), H.Colorable K ∧
        (r ≤ G.cliqueNum → H.cliqueNum = K) ∧
        (G.cliqueNum < r → (H.cliqueNum : ℝ) < (K : ℝ) ^ ε) ∧
        Nat.card Out ≤ 2 + (vertexBoundFactor q r R * r ^ (2 * R + 1)) * n ^ (2 * R + 1) := by
  obtain ⟨R, hR, hreduce⟩ := polynomial_gap_reduction hε
  refine ⟨R, hR, ?_⟩
  intro r V hV G
  by_cases hregular : 2 ≤ r ∧ 0 < Nat.card V
  · simp only [ordinaryGapParameter, ite_eq_left hregular]
    obtain ⟨Out, hOut, H, hcolor, hyes, hno, hsize⟩ :=
      hreduce hregular.1 G hregular.2
    exact ⟨Out, hOut, H, hcolor, hyes, hno, Nat.le_trans hsize (Nat.le_add_left _ _)⟩
  · simp only [ordinaryGapParameter, ite_eq_right hregular]
    let H : SimpleGraph (Fin 2) := if r ≤ G.cliqueNum then ⊤ else ⊥
    refine ⟨Fin 2, inferInstance, H, by simpa using H.colorable_of_fintype, ?_, ?_, ?_⟩
    · intro hyes
      simp [H, hyes]
    · intro hno
      simpa [H, hno.not_ge] using Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hε
    · simp only [Nat.card_fin]
      omega

end SubspaceClique
