module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Local labels and agreement by interpolation

Definition 4.2 and Lemma 4.3 of *A Subspace Conjecture and Polynomial Inapproximability
of Parameterized k-Clique*.
-/

@[expose] public section

namespace SubspaceClique

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {r : ℕ}

/-- The polynomials over the extension field with degree less than the number of colors,
viewed as a submodule over the base field. -/
abbrev Polynomials (F E : Type*) [Field F] [Field E] [Algebra F E] (r : ℕ) :=
  (Polynomial.degreeLT E r).restrictScalars F

/-- A local map on the site's subspace and an evaluation vector on the ambient space. -/
structure Label (E : Type*) [Field E] [Algebra F E] (W : Submodule F (Fin r → F)) where
  map : W →ₗ[F] Polynomials F E r
  evaluation : Fin r → E

/-- Extend values on the standard basis to a linear map. -/
noncomputable def linearFromValues {M : Type*} [AddCommMonoid M] [Module F M]
    (p : Fin r → M) : (Fin r → F) →ₗ[F] M :=
  Module.piEquiv (Fin r) F M p

@[simp] theorem linearFromValues_single {M : Type*} [AddCommMonoid M] [Module F M]
    (p : Fin r → M) (i : Fin r) : linearFromValues p (Pi.single i (1 : F)) = p i := by
  rw [← Pi.basisFun_apply]
  exact (Pi.basisFun F (Fin r)).constr_basis F p i

theorem linearFromValues_apply {M : Type*} [AddCommMonoid M] [Module F M]
    (p : Fin r → M) (u : Fin r → F) : linearFromValues p u = ∑ i, u i • p i :=
  Module.piEquiv_apply_apply (Fin r) F M p u

/-- The ordered evaluation test, in its equivalent form on the whole target subspace. -/
def evaluationTest (tag : E) (g : Fin r → E) {W : Submodule F (Fin r → F)}
    (B : W →ₗ[F] Polynomials F E r) : Prop :=
  ∀ u : W, Polynomial.eval tag (B u).1 = linearFromValues g (u : Fin r → F)

private def evalLinear (tag : E) : Polynomials F E r →ₗ[F] E :=
  ((Polynomial.leval tag).restrictScalars F).comp (Polynomials F E r).subtype

/-- It is sufficient to check the evaluation test on any basis of the local subspace. -/
theorem evaluationTest_iff_basis {ι : Type*} {W : Submodule F (Fin r → F)}
    (b : Module.Basis ι F W) (tag : E) (g : Fin r → E)
    (B : W →ₗ[F] Polynomials F E r) :
    evaluationTest tag g B ↔
      ∀ i, Polynomial.eval tag (B (b i)).1 = ∑ j, (b i : Fin r → F) j • g j := by
  constructor
  · intro h i
    rw [← linearFromValues_apply]
    exact h (b i)
  · intro h u
    have heq : (evalLinear tag).comp B = (linearFromValues g).comp W.subtype := by
      apply b.ext
      intro i
      change Polynomial.eval tag (B (b i)).1 = linearFromValues g (b i : Fin r → F)
      rw [linearFromValues_apply]
      exact h i
    exact LinearMap.congr_fun heq u

/-- The local label induced by a single global assignment. -/
def inducedLabel (T : (Fin r → F) →ₗ[F] Polynomials F E r)
    (W : Submodule F (Fin r → F)) (tag : E) : Label E W where
  map := T.comp W.subtype
  evaluation i := Polynomial.eval tag (T (Pi.single i 1)).1

private theorem eval_eq_basis_values (T : (Fin r → F) →ₗ[F] Polynomials F E r)
    (tag : E) (u : Fin r → F) :
    Polynomial.eval tag (T u).1 =
      linearFromValues (fun i => Polynomial.eval tag (T (Pi.single i 1)).1) u := by
  have heq : (evalLinear tag).comp T =
      linearFromValues (fun i => Polynomial.eval tag (T (Pi.single i 1)).1) := by
    apply (Pi.basisFun F (Fin r)).ext
    intro i
    simp only [Pi.basisFun_apply, linearFromValues_single]
    rfl
  exact LinearMap.congr_fun heq u

/-- The forward direction of Lemma 4.3, including the case of a self-test. -/
theorem evaluationTest_inducedLabel (T : (Fin r → F) →ₗ[F] Polynomials F E r)
    (Wx Wy : Submodule F (Fin r → F)) (tagX tagY : E) :
    evaluationTest tagX (inducedLabel T Wx tagX).evaluation (inducedLabel T Wy tagY).map := by
  intro u
  exact eval_eq_basis_values T tagX (u : Fin r → F)

/-- Lemma 4.3. Pairwise ordered evaluation tests on at least `r` distinct tags give
one common extension of all local maps. Self-tests are among the hypotheses. -/
theorem agreement {ι : Type*} (W : ι → Submodule F (Fin r → F)) (tag : ι → E)
    (htag : Function.Injective tag) (S : Finset ι) (hS : r ≤ S.card)
    (labels : ∀ x : S, Label E (W x))
    (h : ∀ x y : S, evaluationTest (tag x) (labels x).evaluation (labels y).map) :
    ∃ T : (Fin r → F) →ₗ[F] Polynomials F E r,
      ∀ x : S, (labels x).map = T.comp (W x).subtype := by
  classical
  have hcard : r ≤ (Finset.univ : Finset S).card := by simpa using hS
  obtain ⟨selected, _, hselected⟩ := Finset.exists_subset_card_eq hcard
  let node (x : S) : E := tag x
  have hnode : Set.InjOn node (selected : Set S) :=
    (htag.comp Subtype.val_injective).injOn
  let p (i : Fin r) : Polynomials F E r :=
    ⟨Lagrange.interpolate selected node (fun x => (labels x).evaluation i),
      Polynomial.mem_degreeLT.mpr (by
        simpa only [hselected] using
          Lagrange.degree_interpolate_lt (fun x => (labels x).evaluation i) hnode)⟩
  have hp (i : Fin r) (x : S) (hx : x ∈ selected) :
      Polynomial.eval (tag x) (p i).1 = (labels x).evaluation i :=
    Lagrange.eval_interpolate_at_node _ hnode hx
  let T : (Fin r → F) →ₗ[F] Polynomials F E r := linearFromValues p
  refine ⟨T, fun y => LinearMap.ext (fun u => Subtype.ext ?_)⟩
  change ((labels y).map u).1 = (T (u : Fin r → F)).1
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq selected hnode
  · rw [hselected]
    exact Polynomial.mem_degreeLT.mp ((labels y).map u).2
  · rw [hselected]
    exact Polynomial.mem_degreeLT.mp (T (u : Fin r → F)).2
  · intro x hx
    change Polynomial.eval (tag x) ((labels y).map u).1 =
      Polynomial.eval (tag x) (T (u : Fin r → F)).1
    rw [h x y u, eval_eq_basis_values]
    simp only [T, linearFromValues_single, hp _ _ hx]

/-- Identify a bounded-degree polynomial with its coefficient vector. -/
def polynomialCoefficients : Polynomials F E r ≃ (Fin r → E) :=
  (((Polynomial.degreeLT E r).restrictScalarsEquiv F).trans
    (Polynomial.degreeLT.basis E r).equivFun).toEquiv

instance [Finite E] : Finite (Polynomials F E r) :=
  Finite.of_equiv _ (polynomialCoefficients (F := F) (E := E) (r := r)).symm

theorem card_polynomials :
    Nat.card (Polynomials F E r) = Nat.card E ^ r := by
  rw [Nat.card_congr (polynomialCoefficients (F := F)), Nat.card_fun, Nat.card_fin]

private def rawLabelEquiv (W : Submodule F (Fin r → F)) :
    Label E W ≃ (Fin (Module.finrank F W) → Polynomials F E r) × (Fin r → E) :=
  let e := (Module.finBasis F W).constr F (M' := Polynomials F E r)
  { toFun := fun l => (e.symm l.map, l.evaluation)
    invFun := fun p => ⟨e p.1, p.2⟩
    left_inv := fun ⟨B, g⟩ => by simp
    right_inv := fun ⟨p, g⟩ => by simp }

instance [Finite E] (W : Submodule F (Fin r → F)) : Finite (Label E W) :=
  Finite.of_equiv _ (rawLabelEquiv (E := E) W).symm

/-- The exact number of candidate labels, before applying the self-test. -/
theorem card_label (W : Submodule F (Fin r → F)) :
    Nat.card (Label E W) = (Nat.card E ^ r) ^ (Module.finrank F W + 1) := by
  rw [Nat.card_congr (rawLabelEquiv (E := E) W), Nat.card_prod, Nat.card_fun,
    Nat.card_fun, Nat.card_fin, Nat.card_fin, card_polynomials, pow_succ]

/-- The bound on candidate labels used for the size estimate in Theorem 5.1. -/
theorem card_label_le [Finite E] (W : Submodule F (Fin r → F)) {d : ℕ}
    (hW : Module.finrank F W ≤ d) :
    Nat.card (Label E W) ≤ (Nat.card E ^ r) ^ (d + 1) := by
  rw [card_label]
  exact pow_le_pow_right' (one_le_pow_of_one_le' Nat.card_pos r) (Nat.succ_le_succ hW)

end

end SubspaceClique
