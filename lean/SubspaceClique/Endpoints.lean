module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import SubspaceClique.Agreement

/-! Recovering both endpoints of an input color pair, as in Lemma 4.1. -/

@[expose] public section

namespace SubspaceClique

variable {F I : Type*} [Field F] {r : ℕ}

/-- The two endpoint vectors of each color pair are exposed together above the threshold. -/
def EndpointRecovery (W : I → Submodule F (Fin r → F)) (q : ℕ) : Prop :=
  ∀ S : Finset I, q < S.card → ∀ i j : Fin r, i < j →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      Pi.single i 1 ∈ W x ⊔ W y ∧ Pi.single j 1 ∈ W x ⊔ W y

/-- The ambient coordinates in the two-site construction are indexed by color pairs. -/
abbrev ColorPair (r : ℕ) := {ij : Fin r × Fin r // ij.1 < ij.2}

@[simp] theorem card_colorPair (r : ℕ) : Fintype.card (ColorPair r) = r.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Maps each color-pair coordinate to the basis vector for one of its endpoints. -/
noncomputable def endpointProjection {m : ℕ} (e : Fin m ≃ ColorPair r)
    (endpoint : ColorPair r → Fin r) : (Fin m → F) →ₗ[F] (Fin r → F) :=
  linearFromValues fun a => Pi.single (endpoint (e a)) 1

@[simp] theorem endpointProjection_single {m : ℕ} (e : Fin m ≃ ColorPair r)
    (endpoint : ColorPair r → Fin r) (a : Fin m) :
    endpointProjection (F := F) e endpoint (Pi.single a 1) = Pi.single (endpoint (e a)) 1 := by
  unfold endpointProjection
  rw [linearFromValues_single]

/-- Each new site stores the sum of the two projections of its original row space. -/
noncomputable def endpointSubspaces {m : ℕ} (e : Fin m ≃ ColorPair r)
    (U : I → Submodule F (Fin m → F)) : I → Submodule F (Fin r → F) :=
  fun x => (U x).map (endpointProjection e fun a => a.val.1) ⊔
    (U x).map (endpointProjection e fun a => a.val.2)

theorem finrank_endpointSubspaces_le {m R : ℕ} (e : Fin m ≃ ColorPair r)
    (U : I → Submodule F (Fin m → F))
    (hU : ∀ x, Module.finrank F (U x) ≤ R) (x : I) :
    Module.finrank F (endpointSubspaces e U x) ≤ 2 * R := by
  unfold endpointSubspaces
  apply (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (le_trans (Submodule.finrank_map_le _ _) (hU x))
    (le_trans (Submodule.finrank_map_le _ _) (hU x))

theorem endpointSubspaces_recover {m q : ℕ} (e : Fin m ≃ ColorPair r)
    (U : I → Submodule F (Fin m → F))
    (hU : ∀ S : Finset I, q < S.card → ∀ a : Fin m, ∃ x ∈ S, ∃ y ∈ S,
      x ≠ y ∧ Pi.single a 1 ∈ U x ⊔ U y) :
    EndpointRecovery (endpointSubspaces e U) q := by
  intro S hS i j hij
  let a := e.symm ⟨(i, j), hij⟩
  obtain ⟨x, hx, y, hy, hxy, hab⟩ := hU S hS a
  refine ⟨x, hx, y, hy, hxy, ?_, ?_⟩
  · have h := Submodule.mem_map_of_mem (f := endpointProjection e fun k => k.val.1) hab
    rw [Submodule.map_sup] at h
    have le : (U x).map (endpointProjection e fun k => k.val.1) ⊔
        (U y).map (endpointProjection e fun k => k.val.1) ≤
          endpointSubspaces e U x ⊔ endpointSubspaces e U y :=
      sup_le_sup le_sup_left le_sup_left
    exact le (by simpa [a] using h)
  · have h := Submodule.mem_map_of_mem (f := endpointProjection e fun k => k.val.2) hab
    rw [Submodule.map_sup] at h
    have le : (U x).map (endpointProjection e fun k => k.val.2) ⊔
        (U y).map (endpointProjection e fun k => k.val.2) ≤
          endpointSubspaces e U x ⊔ endpointSubspaces e U y :=
      sup_le_sup le_sup_right le_sup_right
    exact le (by simpa [a] using h)

end SubspaceClique
