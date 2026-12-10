module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.SetTheory.Cardinal.NatCard
public import SubspaceClique.Recovery

/-!
# Projective site indices

When every column automorphism fixes a common base field, rescaling the
coefficients of a site by a nonzero base-field scalar preserves its row span.
The resulting site indices are projective points, and evaluations can be
compared in the same way, with one additional class for zero.
-/

public section

namespace SubspaceClique

variable {F : Type*} [Field F] {ι : Type*} {R : ℕ}

open scoped BigOperators

/-- The projective points of the coefficient space over the common fixed field. -/
abbrev ProjectiveSites (k F : Type*) [Field k] [Field F] [Algebra k F] (R : ℕ) :=
  Projectivization k (Fin R → F)

/-- A projective evaluation class is either zero or the class of a nonzero value. -/
abbrev ProjectiveEvaluations (k F : Type*) [Field k] [Field F] [Algebra k F] :=
  Option (Projectivization k F)

variable (k : Type*) [Field k] [Algebra k F]

/-- The projective class of a field element, with a separate value for zero. -/
noncomputable def evaluationClass (v : F) : ProjectiveEvaluations k F := by
  classical
  exact if h : v = 0 then none else some (Projectivization.mk k v h)

/-- Equality of evaluation classes allows one value to be rescaled to the other. -/
private theorem exists_unit_smul_of_evaluationClass_eq {v w : F}
    (h : evaluationClass k v = evaluationClass k w) :
    ∃ c : kˣ, c • w = v := by
  classical
  by_cases hv : v = 0 <;> by_cases hw : w = 0
  · exact ⟨1, by simp [hv, hw]⟩
  · simp [evaluationClass, hv, hw] at h
  · simp [evaluationClass, hv, hw] at h
  · exact (Projectivization.mk_eq_mk_iff k v w hv hw).mp
      (by simpa [evaluationClass, hv, hw] using h)

private theorem evaluationClass_unit_smul (c : kˣ) (v : F) :
    evaluationClass k (c • v) = evaluationClass k v := by
  classical
  by_cases hv : v = 0
  · simp [hv]
  · have hc : c • v ≠ 0 := (smul_eq_zero_iff_eq c).not.mpr hv
    simp only [evaluationClass, dite_eq_right hc, dite_eq_right hv, Option.some.injEq]
    exact (Projectivization.mk_eq_mk_iff k _ _ hc hv).mpr ⟨c, rfl⟩

/-- A linear combination of site coefficients commutes with scaling. -/
private theorem eval_unit_smul (c : kˣ) (x : Fin R → F) (a : F) :
    (sitePolynomial (c • x)).eval a = c • (sitePolynomial x).eval a := by
  rw [sitePolynomial_eval, sitePolynomial_eval]
  simp only [Units.smul_def, Pi.smul_apply, Algebra.smul_def]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- The row span is unchanged by rescaling the coefficients by a fixed unit. -/
theorem siteSubspace_unit_smul (σ : ι → F ≃+* F)
    (hfix : ∀ j (u : k), σ j (algebraMap k F u) = algebraMap k F u)
    (c : kˣ) (x : Fin R → F) :
    siteSubspace σ (c • x) = siteSubspace σ x := by
  let z : F := algebraMap k F (c : k)
  have hz : z ≠ 0 := (map_ne_zero (algebraMap k F)).mpr (Units.ne_zero c)
  have hrow (u : Fin R) : twistedRow σ (c • x) u = z • twistedRow σ x u := by
    funext j
    simp only [twistedRow, Units.smul_def, Pi.smul_apply, smul_eq_mul, Algebra.smul_def,
      map_mul, hfix, z]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    rw [hrow]
    exact (siteSubspace σ x).smul_mem _ (Submodule.subset_span (Set.mem_range_self u))
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    have hu : twistedRow σ (c • x) u ∈ siteSubspace σ (c • x) :=
      Submodule.subset_span (Set.mem_range_self u)
    rwa [hrow, (siteSubspace σ (c • x)).smul_mem_iff hz] at hu

/-- Use the row span of a representative for each projective site. -/
noncomputable def projectiveSiteSubspace (σ : ι → F ≃+* F)
    (x : ProjectiveSites k F R) : Submodule F (ι → F) :=
  siteSubspace σ x.rep

/-- Any nonzero representative of a site gives the same row span. -/
theorem projectiveSiteSubspace_mk (σ : ι → F ≃+* F)
    (hfix : ∀ j (u : k), σ j (algebraMap k F u) = algebraMap k F u)
    (x : Fin R → F) (hx : x ≠ 0) :
    projectiveSiteSubspace k σ (Projectivization.mk k x hx) = siteSubspace σ x := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k x hx
  rw [projectiveSiteSubspace, ← hc, siteSubspace_unit_smul k σ hfix]

theorem projectiveSiteSubspace_finrank_le (σ : ι → F ≃+* F)
    (x : ProjectiveSites k F R) :
    Module.finrank F (projectiveSiteSubspace k σ x) ≤ R :=
  siteSubspace_finrank_le σ x.rep

/-- The projective evaluation class at a given point, including the zero class. -/
noncomputable def projectiveSiteEvaluation (a : F) (x : ProjectiveSites k F R) :
    ProjectiveEvaluations k F :=
  evaluationClass k ((sitePolynomial x.rep).eval a)

/-- The projective evaluation can be computed using any nonzero representative. -/
theorem projectiveSiteEvaluation_mk (a : F) (x : Fin R → F) (hx : x ≠ 0) :
    projectiveSiteEvaluation k a (Projectivization.mk k x hx) =
      evaluationClass k ((sitePolynomial x).eval a) := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k x hx
  rw [projectiveSiteEvaluation, ← hc, eval_unit_smul k, evaluationClass_unit_smul]

/-- If a finite collection of sites has fewer evaluation classes than sites,
a collision recovers the prescribed coordinate. The ambient field may be infinite. -/
theorem projectiveSiteSubspace_recover_of_card_image_lt [DecidableEq ι]
    [DecidableEq (ProjectiveEvaluations k F)] (σ : ι → F ≃+* F) (i : ι) (a : F)
    (hfix : ∀ j (u : k), σ j (algebraMap k F u) = algebraMap k F u)
    (horbit : Function.Injective (fun t : Fin R => inverseOrbitPoint (σ i) a t))
    (hfixes : ∀ j, j ≠ i → ∀ t : Fin (R - 1),
      σ j (inverseOrbitPoint (σ i) a t) = inverseOrbitPoint (σ i) a t)
    (S : Finset (ProjectiveSites k F R))
    (hS : (S.image (projectiveSiteEvaluation k a)).card < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      Pi.single i 1 ∈ projectiveSiteSubspace k σ x ⊔ projectiveSiteSubspace k σ y := by
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_image_lt hS
  obtain ⟨c, hc⟩ := exists_unit_smul_of_evaluationClass_eq k heq
  have hrepr : x.rep ≠ c • y.rep := by
    intro he
    apply hxy
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep y]
    exact (Projectivization.mk_eq_mk_iff k _ _ _ _).mpr ⟨c, he.symm⟩
  have hcoll : (sitePolynomial x.rep).eval a = (sitePolynomial (c • y.rep)).eval a := by
    rw [eval_unit_smul k]
    exact hc.symm
  have hmem := single_mem_sup_of_collision_bounded σ i a horbit hfixes hrepr hcoll
  rw [siteSubspace_unit_smul k σ hfix] at hmem
  exact ⟨x, hx, y, hy, hxy, hmem⟩

/-- Above the number of possible projective evaluation classes, every coordinate
has a collision among the surviving sites. -/
theorem projectiveSiteSubspace_recover [Finite F] [DecidableEq ι]
    (a : ι → F) (σ : ι → F ≃+* F)
    (hfix : ∀ j (u : k), σ j (algebraMap k F u) = algebraMap k F u)
    (horbit : ∀ i, Function.Injective (fun t : Fin R => (((σ i).symm) ^ (t : ℕ)) (a i)))
    (hfixes : ∀ i j, j ≠ i → ∀ n : ℕ, σ j ((((σ i).symm) ^ n) (a i)) =
      (((σ i).symm) ^ n) (a i))
    (S : Finset (ProjectiveSites k F R)) (hS : Nat.card (ProjectiveEvaluations k F) < S.card) :
    ∀ i : ι, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      Pi.single i 1 ∈ projectiveSiteSubspace k σ x ⊔ projectiveSiteSubspace k σ y := by
  classical
  let : Fintype (ProjectiveEvaluations k F) := Fintype.ofFinite _
  intro i
  apply projectiveSiteSubspace_recover_of_card_image_lt k σ i (a i) hfix (horbit i)
    (fun j hj t => hfixes i j hj t) S
  rw [Nat.card_eq_fintype_card] at hS
  exact (Finset.card_le_univ _).trans_lt hS

theorem card_projectiveSites (F : Type*) [Field F] [Algebra k F] [Finite F] (R : ℕ) :
    Nat.card F ^ R = Nat.card (ProjectiveSites k F R) * (Nat.card k - 1) + 1 := by
  simpa only [Nat.card_fun, Nat.card_fin] using Projectivization.card' k (Fin R → F)

theorem card_projectiveEvaluations (F : Type*) [Field F] [Algebra k F] [Finite F] :
    Nat.card (ProjectiveEvaluations k F) = Nat.card (Projectivization k F) + 1 :=
  Finite.card_option

/-- Fraction-free count of evaluation classes, including the zero class. -/
theorem card_projectiveEvaluations_balance (F : Type*) [Field F] [Algebra k F]
    [Finite F] [Finite k] :
    Nat.card F + (Nat.card k - 2) = Nat.card (ProjectiveEvaluations k F) * (Nat.card k - 1) := by
  rw [card_projectiveEvaluations, Nat.add_mul]
  have hcard := Projectivization.card' k F
  have hk : 1 < Nat.card k := Finite.one_lt_card
  omega

end SubspaceClique
