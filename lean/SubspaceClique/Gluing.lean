module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Prod

/-! Gluing two local linear maps on the sum of their domains (Section 5). -/

@[expose] public section

namespace SubspaceClique

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup P] [Module F P] {U W : Submodule F V}

/-- The two maps give the same value to every vector in the intersection. -/
def AgreeOnIntersection (B : U →ₗ[F] P) (C : W →ₗ[F] P) : Prop :=
  ∀ (u : U) (v : W), (u : V) = (v : V) → B u = C v

def sumMap (U W : Submodule F V) : U × W →ₗ[F] (U ⊔ W : Submodule F V) :=
  (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)

private theorem sumMap_surjective (U W : Submodule F V) :
    Function.Surjective (sumMap U W) := by
  intro z
  obtain ⟨u, hu, v, hv, h⟩ := Submodule.mem_sup.mp z.property
  exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext h⟩

/-- Agreement on the intersection is equivalent to the existence of the unique linear map
on the sum that evaluates a decomposition by adding the two local values. -/
theorem existsUnique_glue_iff (B : U →ₗ[F] P) (C : W →ₗ[F] P) :
    (∃! D : (U ⊔ W : Submodule F V) →ₗ[F] P,
      ∀ (u : U) (v : W), D (sumMap U W (u, v)) = B u + C v) ↔
      AgreeOnIntersection B C := by
  constructor
  · intro ⟨D, hD, _⟩ u v huv
    have h : sumMap U W (u, 0) = sumMap U W (0, v) := by
      apply Subtype.ext
      change (u : V) + 0 = 0 + (v : V)
      simpa using huv
    simpa [map_zero] using (hD u 0).symm.trans ((congrArg D h).trans (hD 0 v))
  · intro h
    have hker : LinearMap.ker (sumMap U W) ≤ LinearMap.ker (B.coprod C) := by
      rintro ⟨u, v⟩ huv
      have hz := congrArg Subtype.val (LinearMap.mem_ker.mp huv)
      change (u : V) + (v : V) = 0 at hz
      have he := h u (-v) (eq_neg_of_add_eq_zero_left hz)
      simp [LinearMap.mem_ker, LinearMap.coprod_apply, he]
    refine ⟨(sumMap U W).liftOfSurjective (sumMap_surjective U W) ⟨B.coprod C, hker⟩,
      ?_, ?_⟩
    · intro u v
      exact LinearMap.equivOfSurjective_apply _ hker
    · intro D hD
      ext z
      obtain ⟨⟨u, v⟩, rfl⟩ := sumMap_surjective U W z
      rw [hD, LinearMap.equivOfSurjective_apply]
      rfl

end SubspaceClique
