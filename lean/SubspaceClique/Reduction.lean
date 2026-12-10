module

public import Mathlib.FieldTheory.Finite.Extension
public import SubspaceClique.Conjecture
public import SubspaceClique.Gap
public import SubspaceClique.Parameters

/-! The finite graph reduction of Theorem 5.1. -/

@[expose] public section

namespace SubspaceClique

universe u

/-- The order of the field used for every input with these two parameters. -/
def reductionFieldOrder (r R : ℕ) : ℕ := fieldOrder (r.choose 2) R r

/-- Lemma 4.1. The endpoint system depends only on the two integer parameters. -/
theorem exists_endpoint_system (r R : ℕ) (hr : 2 ≤ r) (hR : 2 ≤ R) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2),
      Fintype.card F = reductionFieldOrder r R ∧
      r ≤ Fintype.card F ∧ ∃ W : (Fin R → F) → Submodule F (Fin r → F),
        (∀ x, Module.finrank F (W x) ≤ 2 * R) ∧ EndpointRecovery W (Fintype.card F) := by
  let m := r.choose 2
  have hm : 1 ≤ m := Nat.choose_pos hr
  let e : Fin m ≃ ColorPair r := (Fintype.equivFinOfCardEq (card_colorPair r)).symm
  obtain ⟨F, field, fintype, charP, horder, hq, U, hdim, hrec⟩ :=
    two_site_coordinate_recovery_with_order m R r hm hR hr
  let : Field F := field
  let : Fintype F := fintype
  let : CharP F 2 := charP
  exact ⟨F, field, fintype, charP, horder, hq, endpointSubspaces e U,
    finrank_endpointSubspaces_le e U hdim, endpointSubspaces_recover e U hrec⟩

/-- The factor depending on the parameters in the output vertex bound. -/
def vertexBoundFactor (q r R : ℕ) : ℕ :=
  q ^ R * ((q ^ R) ^ r) ^ (2 * R + 1)

/-- For a fixed endpoint system the output is built using the least extension degree
that can accommodate the required injections for the tags and vertex polynomials. -/
theorem gap_reduction_of_endpoint_system {F : Type u} {V : Type*} [Field F] [Fintype F] [CharP F 2]
    [Finite V] {r R : ℕ} (hr : 2 ≤ r) (hR : 2 ≤ R) (hqr : r ≤ Fintype.card F)
    (W : (Fin R → F) → Submodule F (Fin r → F))
    (hWdim : ∀ x, Module.finrank F (W x) ≤ 2 * R)
    (hWrec : EndpointRecovery W (Fintype.card F))
    (G : SimpleGraph V) (color : G.Coloring (Fin r)) (hn : 0 < Nat.card V) :
    let q := Fintype.card F
    ∃ (Out : Type u) (_ : Finite Out) (H : SimpleGraph Out), H.Colorable (q ^ R) ∧
      (ColorfulClique G color → H.cliqueNum = q ^ R) ∧
      (¬ColorfulClique G color → H.cliqueNum ≤ q) ∧
      Nat.card Out ≤ vertexBoundFactor q r R * Nat.card V ^ (2 * R + 1) := by
  classical
  let q := Fintype.card F
  let n := Nat.card V
  have hq : 1 < q := by omega
  have hr' : 0 < r := by omega
  let w := extensionExponent R n hq hr'
  have hw : R ≤ w := (extensionExponent_spec R n hq hr').1
  have hnum : n ≤ q ^ (w * r) := (extensionExponent_spec R n hq hr').2
  have hnum_le : q ^ (w * r) ≤ (q ^ R) ^ r * n :=
    extensionExponent_size hq hr' (by omega) hn
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : NeZero w := ⟨by omega⟩
  let E := FiniteField.Extension F 2 w
  let : Fintype E := Fintype.ofFinite E
  let : Fintype V := Fintype.ofFinite V
  let : Fintype (Polynomials F E r) := Fintype.ofFinite _
  have hE : Nat.card E = q ^ w := by
    change Nat.card (FiniteField.Extension F 2 w) = _
    rw [FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have hsites : Fintype.card (Fin R → F) = q ^ R := Fintype.card_pi_const F R
  have htags : Fintype.card (Fin R → F) ≤ Fintype.card E := by
    rw [hsites, ← Nat.card_eq_fintype_card, hE]
    exact Nat.pow_le_pow_right (by omega) hw
  have henc : Fintype.card V ≤ Fintype.card (Polynomials F E r) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_polynomials, hE, ← pow_mul]
    exact hnum
  let tag : (Fin R → F) ↪ E := (Function.Embedding.nonempty_of_card_le htags).some
  let encode : V ↪ Polynomials F E r := (Function.Embedding.nonempty_of_card_le henc).some
  let Out := OutputVertex W tag
  let H : SimpleGraph Out := outputGraph G color encode W tag
  refine ⟨Out, inferInstance, H, ?_, ?_, ?_, ?_⟩
  · rw [← hsites]
    exact (outputColoring G color encode W tag).colorable
  · intro h
    exact (output_cliqueNum_eq_sites G color encode W tag h).trans hsites
  · exact output_cliqueNum_le_of_no_colorfulClique G color encode W tag hqr hr hWrec tag.injective
  · have hsize := card_outputVertex_le W tag hWdim
    rw [hsites, hE, ← pow_mul q w r] at hsize
    apply hsize.trans
    unfold vertexBoundFactor
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnum_le _)

/-- Theorem 5.1's graph construction and guarantees. The field size is a
computable function of the two integer parameters. -/
theorem gap_reduction (r R : ℕ) (hr : 2 ≤ r) (hR : 2 ≤ R) :
    let q := reductionFieldOrder r R
    r ≤ q ∧ ∀ {V : Type*} [Finite V] (G : SimpleGraph V)
      (color : G.Coloring (Fin r)), 0 < Nat.card V →
      ∃ (Out : Type) (_ : Finite Out) (H : SimpleGraph Out), H.Colorable (q ^ R) ∧
        (ColorfulClique G color → H.cliqueNum = q ^ R) ∧
        (¬ColorfulClique G color → H.cliqueNum ≤ q) ∧
        Nat.card Out ≤ vertexBoundFactor q r R * Nat.card V ^ (2 * R + 1) := by
  obtain ⟨F, field, fintype, charP, horder, hq, W, hdim, hrec⟩ :=
    exists_endpoint_system r R hr hR
  let : Field F := field
  let : Fintype F := fintype
  let : CharP F 2 := charP
  change r ≤ reductionFieldOrder r R ∧ _
  rw [← horder]
  exact ⟨hq, fun G color hn => gap_reduction_of_endpoint_system hr hR hq W hdim hrec G color hn⟩

/-- The polynomial gap of Theorem 1.1 at the graph level, for nontrivial ordinary
clique instances. A single exponent parameter `R` serves all input graphs and
all input clique sizes. -/
theorem polynomial_gap_reduction {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ {r : ℕ}, 2 ≤ r → ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      0 < Nat.card V →
      let q := reductionFieldOrder r R
      let K := q ^ R
      ∃ (Out : Type) (_ : Finite Out) (H : SimpleGraph Out), H.Colorable K ∧
        (r ≤ G.cliqueNum → H.cliqueNum = K) ∧
        (G.cliqueNum < r → (H.cliqueNum : ℝ) < (K : ℝ) ^ ε) ∧
        Nat.card Out ≤ (vertexBoundFactor q r R * r ^ (2 * R + 1)) *
          Nat.card V ^ (2 * R + 1) := by
  obtain ⟨R, hR, hgap⟩ := exists_gap_degree hε
  refine ⟨R, hR, ?_⟩
  intro r hr V finiteV G hn
  obtain ⟨hq, reduction⟩ := gap_reduction r R hr hR
  have hn' : 0 < Nat.card (Fin r × V) := by
    rw [card_colorCopies_vertices]
    exact Nat.mul_pos (by omega) hn
  obtain ⟨Out, finiteOut, H, hpartite, hyes, hno, hsize⟩ :=
    reduction (colorCopies G r) (colorCopiesColoring G r) hn'
  refine ⟨Out, finiteOut, H, hpartite, ?_, ?_, ?_⟩
  · intro h
    exact hyes ((colorCopies_correct G r).mpr h)
  · intro h
    have hc := hno (fun hc => h.not_ge ((colorCopies_correct G r).mp hc))
    have hc' : (H.cliqueNum : ℝ) ≤ (reductionFieldOrder r R : ℝ) := by exact_mod_cast hc
    exact hc'.trans_lt (polynomial_gap_bound (show 1 < reductionFieldOrder r R by omega) hgap)
  · rw [card_colorCopies_vertices, mul_pow, ← mul_assoc] at hsize
    exact hsize

end SubspaceClique
