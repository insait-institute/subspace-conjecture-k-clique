module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Two-site coordinate recovery

The row span at a site is built by applying the automorphism of each column to
all the coefficients of that site. A polynomial collision at one coordinate
produces a difference row span containing the corresponding standard vector.
-/

@[expose] public section

namespace SubspaceClique

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] {ι : Type*} {R : ℕ}

/-- The coefficient vector of a site as a polynomial of degree less than `R`. -/
noncomputable def sitePolynomial (x : Fin R → F) : F[X] :=
  ∑ u : Fin R, Polynomial.monomial (u : ℕ) (x u)

@[simp] theorem sitePolynomial_coeff (x : Fin R → F) (u : Fin R) :
    (sitePolynomial x).coeff u = x u := by
  simp only [sitePolynomial, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single u]
  · simp
  · intro j _ hju
    have hj : (j : ℕ) ≠ (u : ℕ) := fun h => hju (Fin.ext h)
    simp [hj]
  · simp

private theorem sitePolynomial_injective :
    Function.Injective (sitePolynomial (F := F) (R := R)) := by
  intro x y h
  funext u
  simpa using congrArg (fun p : F[X] => p.coeff (u : ℕ)) h

private theorem sitePolynomial_natDegree_lt (x : Fin R → F) (hR : 0 < R) :
    (sitePolynomial x).natDegree < R := by
  apply Nat.lt_of_le_pred hR
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  change R - 1 < n at hn
  simp only [sitePolynomial, finsetSum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (i : ℕ) ≠ n := by omega
  simp [hi]

@[simp] theorem sitePolynomial_sub (x y : Fin R → F) :
    sitePolynomial (x - y) = sitePolynomial x - sitePolynomial y := by
  classical
  simp [sitePolynomial, Finset.sum_sub_distrib]

@[simp] theorem sitePolynomial_zero : sitePolynomial (0 : Fin R → F) = 0 := by
  simp [sitePolynomial]

@[simp] theorem sitePolynomial_eval (x : Fin R → F) (b : F) :
    (sitePolynomial x).eval b = ∑ u : Fin R, b ^ (u : ℕ) * x u := by
  simp [sitePolynomial, eval_finsetSum, mul_comm]

/-- Row `u` of the paper's twisted matrix at site `x`. -/
def twistedRow (σ : ι → F ≃+* F) (x : Fin R → F) (u : Fin R) : ι → F :=
  fun j => σ j (x u)

/-- The site subspace is the linear span of the twisted rows. -/
def siteSubspace (σ : ι → F ≃+* F) (x : Fin R → F) : Submodule F (ι → F) :=
  Submodule.span F (Set.range (twistedRow σ x))

theorem siteSubspace_finrank_le (σ : ι → F ≃+* F) (x : Fin R → F) :
    Module.finrank F (siteSubspace σ x) ≤ R := by
  change (Set.range (twistedRow σ x)).finrank F ≤ R
  exact (finrank_range_le_card (R := F) (twistedRow σ x)).trans_eq (Fintype.card_fin R)

theorem siteSubspace_sub_le (σ : ι → F ≃+* F) (x y : Fin R → F) :
    siteSubspace σ (x - y) ≤ siteSubspace σ x ⊔ siteSubspace σ y := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  have hx : twistedRow σ x u ∈ siteSubspace σ x ⊔ siteSubspace σ y :=
    (le_sup_left : siteSubspace σ x ≤ _) (Submodule.subset_span (Set.mem_range_self u))
  have hy : twistedRow σ y u ∈ siteSubspace σ x ⊔ siteSubspace σ y :=
    (le_sup_right : siteSubspace σ y ≤ _) (Submodule.subset_span (Set.mem_range_self u))
  have hrow : twistedRow σ (x - y) u = twistedRow σ x u - twistedRow σ y u := by
    funext j
    exact map_sub (σ j) (x u) (y u)
  rw [hrow]
  exact (siteSubspace σ x ⊔ siteSubspace σ y).sub_mem hx hy

/-- The `n`th point obtained by applying the inverse automorphism to `a`. -/
def inverseOrbitPoint (σ : F ≃+* F) (a : F) (n : ℕ) : F :=
  (σ.symm ^ n) a

@[simp] theorem inverseOrbitPoint_zero (σ : F ≃+* F) (a : F) :
    inverseOrbitPoint σ a 0 = a := by
  simp [inverseOrbitPoint]

theorem inverseOrbitPoint_succ (σ : F ≃+* F) (a : F) (n : ℕ) :
    inverseOrbitPoint σ a (n + 1) = σ.symm (inverseOrbitPoint σ a n) := by
  simp [inverseOrbitPoint, Function.iterate_succ_apply']

/-- The row weights `b ^ u` isolate coordinate `i` when the evaluation at the
inverse image of `b` vanishes in every other column and is nonzero at `i`. -/
theorem single_mem_siteSubspace_of_eval [DecidableEq ι] (σ : ι → F ≃+* F)
    (x : Fin R → F) (i : ι) (b : F)
    (hzero : ∀ j, j ≠ i → (sitePolynomial x).eval ((σ j).symm b) = 0)
    (hnonzero : (sitePolynomial x).eval ((σ i).symm b) ≠ 0) :
    Pi.single i 1 ∈ siteSubspace σ x := by
  let c := σ i ((sitePolynomial x).eval ((σ i).symm b))
  have hc : c ≠ 0 := by
    intro h
    apply hnonzero
    apply (σ i).injective
    simpa only [map_zero] using h
  let v : ι → F := ∑ u : Fin R, b ^ (u : ℕ) • twistedRow σ x u
  have hv : v ∈ siteSubspace σ x := by
    apply (siteSubspace σ x).sum_mem
    intro u _
    exact (siteSubspace σ x).smul_mem _ (Submodule.subset_span (Set.mem_range_self u))
  have hcoords (j : ι) : v j = σ j ((sitePolynomial x).eval ((σ j).symm b)) := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twistedRow,
      sitePolynomial_eval, map_sum, map_mul, map_pow, RingEquiv.apply_symm_apply]
  have hvEq : v = c • Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa [c] using hcoords i
    · simpa [Pi.single_eq_of_ne hj, hzero j hj] using hcoords j
  have hscaled := (siteSubspace σ x).smul_mem c⁻¹ hv
  rwa [hvEq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hscaled

private theorem root_before_nonroot (P : ℕ → Prop) (h0 : P 0) (n : ℕ) (hn : ¬ P n) :
    ∃ k < n, P k ∧ ¬ P (k + 1) := by
  induction n with
  | zero => exact (hn h0).elim
  | succ n ih =>
    by_cases h : P n
    · exact ⟨n, Nat.lt_succ_self n, h, hn⟩
    · obtain ⟨k, hkn, hk, hsucc⟩ := ih h
      exact ⟨k, hkn.trans (Nat.lt_succ_self n), hk, hsucc⟩

/-- A finite inverse-orbit segment suffices for recovery. It may have repeated
points as long as it visits more distinct points than the degree of the
difference polynomial. At a root with a successor in the segment, the inverse
maps for the other columns only need to send that root to another root. -/
theorem single_mem_sup_of_collision_segment [DecidableEq ι] [DecidableEq F]
    (σ : ι → F ≃+* F) (i : ι) (a : F) (L : ℕ) {x y : Fin R → F} (hxy : x ≠ y)
    (hdegree : (sitePolynomial (x - y)).natDegree <
      ((Finset.range L).image (inverseOrbitPoint (σ i) a)).card)
    (hroot_closed : ∀ j, j ≠ i → ∀ n, n + 1 < L →
      (sitePolynomial (x - y)).eval (inverseOrbitPoint (σ i) a n) = 0 →
      (sitePolynomial (x - y)).eval ((σ j).symm (inverseOrbitPoint (σ i) a n)) = 0)
    (hcoll : (sitePolynomial x).eval a = (sitePolynomial y).eval a) :
    Pi.single i 1 ∈ siteSubspace σ x ⊔ siteSubspace σ y := by
  let p := sitePolynomial (x - y)
  let orbit := inverseOrbitPoint (σ i) a
  have hp : p ≠ 0 := by
    intro h
    apply hxy
    exact sub_eq_zero.mp (sitePolynomial_injective (h.trans sitePolynomial_zero.symm))
  have hroot : p.eval (orbit 0) = 0 := by
    simpa [p, orbit] using sub_eq_zero.mpr hcoll
  have hnonroot : ∃ t < L, p.eval (orbit t) ≠ 0 := by
    by_contra! h
    have hsubset : (Finset.range L).image orbit ⊆ p.roots.toFinset := by
      intro b hb
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr
        (h t (Finset.mem_range.mp ht)))
    exact hdegree.not_ge ((Finset.card_le_card hsubset).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)))
  obtain ⟨t, htL, ht⟩ := hnonroot
  obtain ⟨k, hkt, hk, hsucc⟩ := root_before_nonroot (fun n => p.eval (orbit n) = 0) hroot t ht
  apply siteSubspace_sub_le σ x y
  apply single_mem_siteSubspace_of_eval σ (x - y) i (orbit k)
  · intro j hj
    exact hroot_closed j hj k (by omega) hk
  · rwa [← inverseOrbitPoint_succ]

/-- A uniform recovery condition for degree less than `R`. It requires `R`
distinct inverse iterates and fixes only the first `R - 1` at other columns. -/
theorem single_mem_sup_of_collision_bounded [DecidableEq ι]
    (σ : ι → F ≃+* F) (i : ι) (a : F)
    (horbit : Function.Injective (fun t : Fin R => inverseOrbitPoint (σ i) a t))
    (hfix : ∀ j, j ≠ i → ∀ n : Fin (R - 1),
      σ j (inverseOrbitPoint (σ i) a n) = inverseOrbitPoint (σ i) a n)
    {x y : Fin R → F} (hxy : x ≠ y)
    (hcoll : (sitePolynomial x).eval a = (sitePolynomial y).eval a) :
    Pi.single i 1 ∈ siteSubspace σ x ⊔ siteSubspace σ y := by
  classical
  apply single_mem_sup_of_collision_segment σ i a R hxy _ _ hcoll
  · have hR : 0 < R := by
      by_contra! h
      apply hxy
      exact funext fun j => (Nat.not_lt_zero (j.val) (by omega)).elim
    have hinj : Set.InjOn (inverseOrbitPoint (σ i) a) (Finset.range R) := by
      intro u hu v hv heq
      exact congrArg Fin.val (horbit (a₁ := ⟨u, Finset.mem_range.mp hu⟩)
        (a₂ := ⟨v, Finset.mem_range.mp hv⟩) heq)
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact sitePolynomial_natDegree_lt (x - y) hR
  · intro j hj n hn hroot
    have hfixed : (σ j).symm (inverseOrbitPoint (σ i) a n) = inverseOrbitPoint (σ i) a n := by
      apply (σ j).injective
      simpa using (hfix j hj ⟨n, by omega⟩).symm
    rwa [hfixed]

/-- A collision at coordinate `i` allows recovery from the two colliding sites. -/
theorem single_mem_sup_of_collision [DecidableEq ι] (a : ι → F) (σ : ι → F ≃+* F)
    (i : ι) (horbit : Function.Injective (fun t : Fin R => (((σ i).symm) ^ (t : ℕ)) (a i)))
    (hfix : ∀ j, j ≠ i → ∀ n : ℕ, σ j ((((σ i).symm) ^ n) (a i)) =
      (((σ i).symm) ^ n) (a i))
    {x y : Fin R → F} (hxy : x ≠ y)
    (hcoll : (sitePolynomial x).eval (a i) = (sitePolynomial y).eval (a i)) :
    Pi.single i 1 ∈ siteSubspace σ x ⊔ siteSubspace σ y :=
  single_mem_sup_of_collision_bounded σ i (a i) horbit (fun j hj n => hfix j hj n) hxy hcoll

/-- A collision gives recovery whenever the survivor count exceeds the number
of distinct evaluation values. This criterion applies over any field. -/
theorem siteSubspace_recover_of_card_image_lt [DecidableEq F] [DecidableEq ι]
    (σ : ι → F ≃+* F) (i : ι) (a : F)
    (horbit : Function.Injective (fun t : Fin R => inverseOrbitPoint (σ i) a t))
    (hfix : ∀ j, j ≠ i → ∀ n : Fin (R - 1),
      σ j (inverseOrbitPoint (σ i) a n) = inverseOrbitPoint (σ i) a n)
    (S : Finset (Fin R → F)) (hS : (S.image (fun z => (sitePolynomial z).eval a)).card < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Pi.single i 1 ∈ siteSubspace σ x ⊔ siteSubspace σ y := by
  obtain ⟨x, hx, y, hy, hxy, hcoll⟩ := Finset.exists_ne_map_eq_of_card_image_lt hS
  exact ⟨x, hx, y, hy, hxy, single_mem_sup_of_collision_bounded σ i a horbit hfix hxy hcoll⟩

/-- Any set of more sites than field elements contains a collision for the
polynomial evaluation chosen for a prescribed coordinate. -/
theorem siteSubspace_recover [Fintype F] [DecidableEq ι] (a : ι → F)
    (σ : ι → F ≃+* F)
    (horbit : ∀ i, Function.Injective (fun t : Fin R => (((σ i).symm) ^ (t : ℕ)) (a i)))
    (hfix : ∀ i j, j ≠ i → ∀ n : ℕ, σ j ((((σ i).symm) ^ n) (a i)) =
      (((σ i).symm) ^ n) (a i))
    (S : Finset (Fin R → F)) (hS : Fintype.card F < S.card) (i : ι) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Pi.single i 1 ∈ siteSubspace σ x ⊔ siteSubspace σ y := by
  classical
  apply siteSubspace_recover_of_card_image_lt σ i (a i) (horbit i) (fun j hj n => hfix i j hj n) S
  exact (Finset.card_le_univ _).trans_lt hS

/-- Linear images of a coordinate-recovery family preserve its rank bound and
the original pair of witness sites for the image of each coordinate vector. -/
theorem map_coordinate_recovery [Finite ι] [DecidableEq ι]
    {I V : Type*} [AddCommGroup V] [Module F V]
    (U : I → Submodule F (ι → F)) (d : ℕ) (survives : Finset I → Prop)
    (hdim : ∀ x, Module.finrank F (U x) ≤ d)
    (hrec : ∀ S : Finset I, survives S → ∀ i : ι,
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Pi.single i 1 ∈ U x ⊔ U y)
    (L : (ι → F) →ₗ[F] V) :
    (∀ x, Module.finrank F ((U x).map L) ≤ d) ∧
      ∀ S : Finset I, survives S → ∀ i : ι,
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ L (Pi.single i 1) ∈ (U x).map L ⊔ (U y).map L := by
  let : Module.Finite F (ι → F) := Module.Finite.of_basis (Pi.basisFun F ι)
  refine ⟨fun x => (Submodule.finrank_map_le L (U x)).trans (hdim x), ?_⟩
  intro S hS i
  obtain ⟨x, hx, y, hy, hxy, hi⟩ := hrec S hS i
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  rw [← Submodule.map_sup]
  exact Submodule.mem_map_of_mem hi

/-- Any finite collection of prescribed target vectors can replace the
coordinate vectors, with the same rank bound and survivor condition. -/
theorem coordinate_recovery_for_targets [Finite ι] [DecidableEq ι]
    {I V : Type*} [AddCommGroup V] [Module F V]
    (U : I → Submodule F (ι → F)) (d : ℕ) (survives : Finset I → Prop)
    (hdim : ∀ x, Module.finrank F (U x) ≤ d)
    (hrec : ∀ S : Finset I, survives S → ∀ i : ι,
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Pi.single i 1 ∈ U x ⊔ U y)
    (target : ι → V) :
    ∃ W : I → Submodule F V, (∀ x, Module.finrank F (W x) ≤ d) ∧
      ∀ S : Finset I, survives S → ∀ i : ι,
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ target i ∈ W x ⊔ W y := by
  let L : (ι → F) →ₗ[F] V := (Pi.basisFun F ι).constr F target
  have hL (i : ι) : L (Pi.single i 1) = target i := by
    simpa only [L, Pi.basisFun_apply] using (Pi.basisFun F ι).constr_basis F target i
  obtain ⟨hdim', hrec'⟩ := map_coordinate_recovery U d survives hdim hrec L
  exact ⟨fun x => (U x).map L, hdim', fun S hS i => by simpa only [hL] using hrec' S hS i⟩

end SubspaceClique
