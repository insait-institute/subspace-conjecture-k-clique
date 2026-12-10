module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import SubspaceClique.Agreement
public import SubspaceClique.Endpoints
public import SubspaceClique.Gluing

/-! The labeled graph, its size, and completeness and soundness (Section 5). -/

@[expose] public section

namespace SubspaceClique

variable {F E I V : Type*} [Field F] [Field E] [Algebra F E] {r : ℕ}

/-- An input clique choosing one vertex of each color. -/
def ColorfulClique (G : SimpleGraph V) (color : V → Fin r) : Prop :=
  ∃ v : Fin r → V, (∀ i, color (v i) = i) ∧ ∀ i j, i ≠ j → G.Adj (v i) (v j)

/-- An ordered pair from the encoded input edge table for two colors. -/
def AllowedPair (G : SimpleGraph V) (color : V → Fin r) (encode : V ↪ Polynomials F E r)
    (i j : Fin r) (p p' : Polynomials F E r) : Prop :=
  ∃ v w : V, color v = i ∧ color w = j ∧ G.Adj v w ∧ encode v = p ∧ encode w = p'

/-- The labels in a single part are exactly the labels that pass its self-test. -/
def SelfTestLabel (W : I → Submodule F (Fin r → F)) (tag : I → E) (x : I) :=
  { l : Label E (W x) // evaluationTest (tag x) l.evaluation l.map }

/-- Output vertices consist of a site and a label in that site's part. -/
abbrev OutputVertex (W : I → Submodule F (Fin r → F)) (tag : I → E) :=
  (x : I) × SelfTestLabel W tag x

/-- A global assignment supplies a self-tested vertex in each part. -/
noncomputable def inducedOutputVertex (W : I → Submodule F (Fin r → F)) (tag : I → E)
    (T : (Fin r → F) →ₗ[F] Polynomials F E r) (x : I) : OutputVertex W tag :=
  ⟨x, ⟨inducedLabel T (W x) (tag x),
    evaluationTest_inducedLabel T (W x) (W x) (tag x) (tag x)⟩⟩

/-- Each part is nonempty, including when the input has no colorful clique. -/
theorem output_site_surjective (W : I → Submodule F (Fin r → F)) (tag : I → E) :
    Function.Surjective (Sigma.fst : OutputVertex W tag → I) :=
  fun x => ⟨inducedOutputVertex W tag 0 x, rfl⟩

section Graph

variable (G : SimpleGraph V) (color : V → Fin r) (encode : V ↪ Polynomials F E r)
variable (W : I → Submodule F (Fin r → F)) (tag : I → E)

/-- Test both endpoint values whenever their basis vectors decompose across the two sites. -/
def EdgeTest {x y : I} (B : W x →ₗ[F] Polynomials F E r) (C : W y →ₗ[F] Polynomials F E r) :
    Prop :=
  ∀ i j : Fin r, i < j →
    ∀ (u u' : W x) (v v' : W y),
      (u : Fin r → F) + (v : Fin r → F) = Pi.single i 1 →
      (u' : Fin r → F) + (v' : Fin r → F) = Pi.single j 1 →
      AllowedPair G color encode i j (B u + C v) (B u' + C v')

/-- With compatible local maps the decomposition test is precisely the test on the
glued map at the exposed basis vectors. -/
theorem edgeTest_iff_glued {x y : I} {B : W x →ₗ[F] Polynomials F E r}
    {C : W y →ₗ[F] Polynomials F E r}
    (D : (W x ⊔ W y : Submodule F (Fin r → F)) →ₗ[F] Polynomials F E r)
    (hD : ∀ (u : W x) (v : W y), D (sumMap (W x) (W y) (u, v)) = B u + C v) :
    EdgeTest G color encode W B C ↔
      ∀ i j : Fin r, i < j →
        ∀ (hi : Pi.single i 1 ∈ W x ⊔ W y) (hj : Pi.single j 1 ∈ W x ⊔ W y),
          AllowedPair G color encode i j (D ⟨_, hi⟩) (D ⟨_, hj⟩) := by
  constructor
  · intro h i j hij hi hj
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hi
    obtain ⟨u', hu', v', hv', he'⟩ := Submodule.mem_sup.mp hj
    have hu_eq : sumMap (W x) (W y) (⟨u, hu⟩, ⟨v, hv⟩) = ⟨_, hi⟩ := Subtype.ext he
    have hv_eq : sumMap (W x) (W y) (⟨u', hu'⟩, ⟨v', hv'⟩) = ⟨_, hj⟩ := Subtype.ext he'
    rw [← hu_eq, ← hv_eq, hD, hD]
    exact h i j hij ⟨u, hu⟩ ⟨u', hu'⟩ ⟨v, hv⟩ ⟨v', hv'⟩ he he'
  · intro h i j hij u u' v v' he he'
    have hi : Pi.single i 1 ∈ W x ⊔ W y := Submodule.mem_sup.mpr ⟨u, u.2, v, v.2, he⟩
    have hj : Pi.single j 1 ∈ W x ⊔ W y := Submodule.mem_sup.mpr ⟨u', u'.2, v', v'.2, he'⟩
    have hu_eq : sumMap (W x) (W y) (u, v) = ⟨_, hi⟩ := Subtype.ext he
    have hv_eq : sumMap (W x) (W y) (u', v') = ⟨_, hj⟩ := Subtype.ext he'
    simpa only [← hu_eq, ← hv_eq, hD] using h i j hij hi hj

/-- Adjacency checks both tag directions, agreement on the intersection, and every exposed pair. -/
def outputGraph : SimpleGraph (OutputVertex W tag) where
  Adj a b :=
    a.1 ≠ b.1 ∧
    evaluationTest (tag a.1) a.2.val.evaluation b.2.val.map ∧
    evaluationTest (tag b.1) b.2.val.evaluation a.2.val.map ∧
    AgreeOnIntersection a.2.val.map b.2.val.map ∧
    EdgeTest G color encode W a.2.val.map b.2.val.map
  symm := ⟨by
    rintro a b ⟨hne, hab, hba, hagree, hedge⟩
    refine ⟨hne.symm, hba, hab, fun v u h => (hagree u v h.symm).symm, ?_⟩
    intro i j hij v v' u u' h h'
    simpa only [add_comm] using hedge i j hij u u' v v'
      (by simpa only [add_comm] using h) (by simpa only [add_comm] using h')⟩
  loopless := ⟨fun a ha => ha.1 rfl⟩

/-- Partition the output graph by the occupied site. -/
def outputColoring : (outputGraph G color encode W tag).Coloring I :=
  SimpleGraph.Coloring.mk Sigma.fst fun h => h.1

instance [Finite E] (x : I) : Finite (SelfTestLabel W tag x) := by
  unfold SelfTestLabel
  infer_instance

/-- A clique occupies a different site for each of its vertices. -/
theorem clique_sites_card (C : Finset (OutputVertex W tag))
    (hC : (outputGraph G color encode W tag).IsClique C) [DecidableEq I] :
    (C.image Sigma.fst).card = C.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  by_contra hne
  exact (hC ha hb hne).1 heq

theorem output_cliqueNum_le_sites [Fintype I] :
    (outputGraph G color encode W tag).cliqueNum ≤ Fintype.card I := by
  classical
  obtain ⟨C, hC⟩ := (outputGraph G color encode W tag).exists_isNClique_cliqueNum
  rw [← hC.card_eq, ← clique_sites_card G color encode W tag C hC.isClique]
  exact Finset.card_le_univ _

/-- Completeness. A colorful input clique gives one compatible label at every output site. -/
theorem output_cliqueNum_eq_sites [Finite E] [Fintype I] (hG : ColorfulClique G color) :
    (outputGraph G color encode W tag).cliqueNum = Fintype.card I := by
  classical
  obtain ⟨v, hv, hadj⟩ := hG
  let T : (Fin r → F) →ₗ[F] Polynomials F E r := linearFromValues fun i => encode (v i)
  let a : I ↪ OutputVertex W tag :=
    ⟨inducedOutputVertex W tag T, fun _ _ h => congrArg Sigma.fst h⟩
  let C := (Finset.univ : Finset I).map a
  have hC : (outputGraph G color encode W tag).IsClique C := by
    intro b hb c hc hbc
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hc
    have hxy : x ≠ y := fun h => hbc (congrArg a h)
    refine ⟨hxy, evaluationTest_inducedLabel T (W x) (W y) (tag x) (tag y),
      evaluationTest_inducedLabel T (W y) (W x) (tag y) (tag x), ?_, ?_⟩
    · intro u z huz
      exact congrArg T huz
    · intro i j hij u u' z z' hu hu'
      change AllowedPair G color encode i j
        (T (u : Fin r → F) + T (z : Fin r → F))
        (T (u' : Fin r → F) + T (z' : Fin r → F))
      rw [← map_add, ← map_add, hu, hu']
      refine ⟨v i, v j, hv i, hv j, hadj i j hij.ne, ?_, ?_⟩ <;>
        simp only [T, linearFromValues_single]
  apply (output_cliqueNum_le_sites G color encode W tag).antisymm
  simpa [C] using hC.card_le_cliqueNum

/-- Soundness. Any output clique occupying more than `q` sites decodes to a colorful
input clique when the sites have the pair-recovery property. -/
theorem colorfulClique_of_large_output_clique {q : ℕ} (hqr : r ≤ q) (hr : 2 ≤ r)
    (hW : EndpointRecovery W q) (htag : Function.Injective tag)
    (C : Finset (OutputVertex W tag)) (hC : (outputGraph G color encode W tag).IsClique C)
    (hlarge : q < C.card) : ColorfulClique G color := by
  classical
  let S := C.image Sigma.fst
  have hS : q < S.card := by rwa [show S.card = C.card from clique_sites_card G color encode W tag C hC]
  have hsLabel (x : S) : ∃ l : SelfTestLabel W tag x.val, Sigma.mk x.val l ∈ C := by
    obtain ⟨⟨y, l⟩, hl, hxy⟩ := Finset.mem_image.mp x.property
    change y = x.val at hxy
    subst y
    exact ⟨l, hl⟩
  choose label hlabel using hsLabel
  have hadj {x y : S} (hne : x ≠ y) :
      (outputGraph G color encode W tag).Adj ⟨x.val, label x⟩ ⟨y.val, label y⟩ :=
    hC (hlabel x) (hlabel y) (fun h => hne (Subtype.ext (congrArg Sigma.fst h)))
  obtain ⟨T, hT⟩ := agreement W tag htag S (hqr.trans hS.le)
    (fun x => (label x).val) (by
      intro x y
      by_cases h : x = y
      · subst y
        exact (label x).property
      · exact (hadj h).2.1)
  have he (i j : Fin r) (hij : i < j) : AllowedPair G color encode i j
      (T (Pi.single i 1)) (T (Pi.single j 1)) := by
    obtain ⟨x, hx, y, hy, hxy, hi, hj⟩ := hW S hS i j hij
    let x' : S := ⟨x, hx⟩
    let y' : S := ⟨y, hy⟩
    have hx'y' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hi
    obtain ⟨u', hu', v', hv', huv'⟩ := Submodule.mem_sup.mp hj
    have ht := (hadj hx'y').2.2.2.2 i j hij ⟨u, hu⟩ ⟨u', hu'⟩ ⟨v, hv⟩ ⟨v', hv'⟩ huv huv'
    rw [hT x', hT y'] at ht
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, ← map_add, huv, huv'] using ht
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  have vertex (i : Fin r) : ∃ v : V, color v = i ∧ encode v = T (Pi.single i 1) := by
    obtain ⟨j, hji⟩ := exists_ne i
    rcases lt_or_gt_of_ne hji with hj | hj
    · obtain ⟨_, v, _, hv, _, _, henc⟩ := he j i hj
      exact ⟨v, hv, henc⟩
    · obtain ⟨v, _, hv, _, _, henc, _⟩ := he i j hj
      exact ⟨v, hv, henc⟩
  choose v hv henc using vertex
  have adj (i j : Fin r) (hij : i < j) : G.Adj (v i) (v j) := by
    obtain ⟨a, b, _, _, hab, ha, hb⟩ := he i j hij
    simpa only [encode.injective (ha.trans (henc i).symm),
      encode.injective (hb.trans (henc j).symm)] using hab
  exact ⟨v, hv, fun i j h => (lt_or_gt_of_ne h).elim (adj i j) (fun hj => (adj j i hj).symm)⟩

theorem output_cliqueNum_le_of_no_colorfulClique {q : ℕ}
    (hqr : r ≤ q) (hr : 2 ≤ r) (hW : EndpointRecovery W q) (htag : Function.Injective tag)
    (hG : ¬ ColorfulClique G color) : (outputGraph G color encode W tag).cliqueNum ≤ q := by
  by_contra! h
  obtain ⟨C, hC⟩ := (outputGraph G color encode W tag).exists_isNClique_cliqueNum
  exact hG (colorfulClique_of_large_output_clique G color encode W tag hqr hr hW htag C
    hC.isClique (hC.card_eq.symm ▸ h))

/-- The total number of vertices is bounded by the number of sites times the label
bound for a site of dimension at most `d`. -/
theorem card_outputVertex_le [Finite E] [Fintype I] {d : ℕ}
    (hW : ∀ x, Module.finrank F (W x) ≤ d) :
    Nat.card (OutputVertex W tag) ≤ Fintype.card I * (Nat.card E ^ r) ^ (d + 1) := by
  classical
  rw [Nat.card_sigma]
  calc
    ∑ x : I, Nat.card (SelfTestLabel W tag x) ≤ ∑ _x : I, (Nat.card E ^ r) ^ (d + 1) := by
      exact Finset.sum_le_sum fun x _ =>
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
          (card_label_le (E := E) (W x) (hW x))
    _ = _ := by simp

end Graph
end SubspaceClique
