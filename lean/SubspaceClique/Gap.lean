module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SubspaceClique.Graph

/-!
# Ordinary clique instances and polynomial gaps

The combinatorial steps used to pass from the graph of Theorem 5.1 to the gap in
Theorem 1.1.
-/

@[expose] public section

namespace SubspaceClique

variable {V : Type*}

/-- Copy every vertex into each color class. Copies are adjacent when their colors
differ and their original vertices are adjacent. -/
def colorCopies (G : SimpleGraph V) (r : ℕ) : SimpleGraph (Fin r × V) where
  Adj v w := v.1 ≠ w.1 ∧ G.Adj v.2 w.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (G : SimpleGraph V) (r : ℕ) [DecidableRel G.Adj] :
    DecidableRel (colorCopies G r).Adj := fun v w =>
  inferInstanceAs (Decidable (v.1 ≠ w.1 ∧ G.Adj v.2 w.2))

/-- The copies of a single color class are independent. -/
def colorCopiesColoring (G : SimpleGraph V) (r : ℕ) : (colorCopies G r).Coloring (Fin r) :=
  SimpleGraph.Coloring.mk Prod.fst fun h => h.1

theorem card_colorCopies_vertices (r : ℕ) :
    Nat.card (Fin r × V) = r * Nat.card V := by
  rw [Nat.card_prod, Nat.card_fin]

/-- The usual cartesian color-copy construction preserves exact clique existence. -/
theorem colorCopies_correct [Finite V] (G : SimpleGraph V) (r : ℕ) :
    ColorfulClique (colorCopies G r) Prod.fst ↔ r ≤ G.cliqueNum := by
  classical
  constructor
  · rintro ⟨v, _, hAdj⟩
    have hInjective : Function.Injective (fun i => (v i).2) := by
      intro i j heq
      by_contra hne
      exact (G.ne_of_adj (hAdj i j hne).2) heq
    let e : Fin r ↪ V := ⟨fun i => (v i).2, hInjective⟩
    let s : Finset V := Finset.univ.map e
    have hClique : G.IsClique (s : Set V) := by
      intro x hx y hy hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (show x ∈ s from hx)
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (show y ∈ s from hy)
      exact (hAdj i j (fun heq => hne (congrArg e heq))).2
    simpa [s] using hClique.card_le_cliqueNum
  · intro h
    obtain ⟨t, ht⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨s, hst, hs⟩ := Finset.exists_subset_card_eq (h.trans_eq ht.card_eq.symm)
    let e := (s.equivFinOfCardEq hs).symm
    refine ⟨fun i => (i, (e i).val), fun _ => rfl, fun i j hne => ⟨hne, ?_⟩⟩
    exact ht.isClique (hst (e i).2) (hst (e j).2)
      (fun heq => hne (e.injective (Subtype.ext heq)))

/-- For every positive exponent, the number of row coefficients can be fixed in
advance so that the resulting gap is stronger than that exponent. -/
theorem exists_gap_degree {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 2 ≤ R ∧ 1 < (R : ℝ) * ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  let R := max 2 n
  have hnR : (n : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_max_right 2 n
  refine ⟨R, le_max_left .., ?_⟩
  simpa [inv_mul_cancel₀ hε.ne'] using mul_lt_mul_of_pos_right (hn.trans_le hnR) hε

/-- The no-instance bound `q` is strictly below `K^ε` when `K = q^R`
and `R ε > 1`. -/
theorem polynomial_gap_bound {ε : ℝ} {q R : ℕ} (hq : 1 < q)
    (hR : 1 < (R : ℝ) * ε) :
    (q : ℝ) < ((q ^ R : ℕ) : ℝ) ^ ε := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  calc
    (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hq' hR

end SubspaceClique
