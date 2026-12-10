module

public import SubspaceClique.PackedGraph

/-! The graph evaluated by the packed protocol, including its finite encoding. -/

@[expose] public section

namespace SubspaceClique

variable {r K L A digits : ℕ} {V : Type*}

abbrev PackedVertex (K L digits : ℕ) := Fin K × (Fin digits → Fin L)

/-- Natural-number indexing by the site followed by the packed label. -/
def packedVertexEquiv : PackedVertex K L digits ≃ Fin (K * L ^ digits) :=
  (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans finProdFinEquiv

/-- An encoding of `n` values into a fixed number of base-`A` symbols. -/
def packedEncoding {n : ℕ} (h : n ≤ A ^ digits) : Fin n ↪ (Fin digits → Fin A) :=
  (Fin.castLEEmb h).trans finFunctionFinEquiv.symm.toEmbedding

/-- Adjacency can be checked using only the protocol's finite tables and the input graph.
Candidate vertices with invalid labels have no incident edges. -/
def packedAdjacent (P : PackedProtocol r K L A) (G : SimpleGraph V)
    (color : V → Fin r) (encode : V ↪ (Fin digits → Fin A))
    (x y : PackedVertex K L digits) : Prop :=
  x.1 ≠ y.1 ∧
  (∀ t, P.valid x.1 (x.2 t) = true ∧ P.valid y.1 (y.2 t) = true ∧
    P.compatible x.1 y.1 (x.2 t) (y.2 t) = true) ∧
  ∀ i j : Fin r, i < j → P.exposes x.1 y.1 i j = true →
    ∃ v w : V, color v = i ∧ color w = j ∧ G.Adj v w ∧
      ∀ t, P.decoded x.1 y.1 (x.2 t) (y.2 t) i = encode v t ∧
        P.decoded x.1 y.1 (x.2 t) (y.2 t) j = encode w t

instance {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (P : PackedProtocol r K L A)
    (color : V → Fin r) (encode : V ↪ (Fin digits → Fin A))
    (x y : PackedVertex K L digits) :
    Decidable (packedAdjacent P G color encode x y) := by
  unfold packedAdjacent
  infer_instance

/-- The finite graph given by the verified protocol. -/
def packedGraph (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (G : SimpleGraph V) (color : V → Fin r) (encode : V ↪ (Fin digits → Fin A)) :
    SimpleGraph (PackedVertex K L digits) where
  Adj := packedAdjacent P G color encode
  symm := ⟨by
    rintro x y ⟨hne, hgood, hedges⟩
    refine ⟨hne.symm, ?_, ?_⟩
    · intro t
      obtain ⟨hx, hy, hxy⟩ := hgood t
      exact ⟨hy, hx, (hP.symmetric.1 y.1 x.1 (y.2 t) (x.2 t)).trans hxy⟩
    · intro i j hij he
      rw [hP.symmetric.2.1 y.1 x.1 i j] at he
      obtain ⟨v, w, hv, hw, hvw, hd⟩ := hedges i j hij he
      refine ⟨v, w, hv, hw, hvw, fun t => ?_⟩
      simp only [hP.symmetric.2.2 y.1 x.1 (y.2 t) (x.2 t)]
      exact hd t⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (P : PackedProtocol r K L A) {q : ℕ}
    (hP : P.Certified q) (color : V → Fin r) (encode : V ↪ (Fin digits → Fin A)) :
    DecidableRel (packedGraph P hP G color encode).Adj :=
  fun _ _ => inferInstanceAs (Decidable (packedAdjacent P G color encode ..))

variable (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
variable (G : SimpleGraph V) (color : V → Fin r) (encode : V ↪ (Fin digits → Fin A))

/-- The site number gives a proper coloring of the output. -/
def packedGraphColoring : (packedGraph P hP G color encode).Coloring (Fin K) :=
  SimpleGraph.Coloring.mk Prod.fst fun h => h.1

private theorem packed_clique_site_card (C : Finset (PackedVertex K L digits))
    (hc : (packedGraph P hP G color encode).IsClique C) : (C.image Prod.fst).card = C.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  by_contra hn
  exact (hc hx hy hn).1 he

theorem packedGraph_complete (h : ColorfulClique G color) :
    (packedGraph P hP G color encode).cliqueNum = K := by
  classical
  obtain ⟨v, hv, hadj⟩ := h
  have oneComponent (t : Fin digits) := hP.complete (fun i => encode (v i) t)
  choose labels hvalid hcompat hdecode using oneComponent
  let chooseVertex : Fin K ↪ PackedVertex K L digits :=
    ⟨fun x => (x, fun t => labels t x), fun _ _ hxy => congrArg Prod.fst hxy⟩
  let C := (Finset.univ : Finset (Fin K)).map chooseVertex
  have hc : (packedGraph P hP G color encode).IsClique C := by
    intro x hx y hy hne
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hy
    have hst : s ≠ t := fun he => hne (congrArg chooseVertex he)
    exact ⟨hst, fun i => ⟨hvalid i s, hvalid i t, hcompat i s t hst⟩,
      fun i j hij he => ⟨v i, v j, hv i, hv j, hadj i j hij.ne,
        fun d => hdecode d s t hst i j hij he⟩⟩
  have hle : (packedGraph P hP G color encode).cliqueNum ≤ K := by
    obtain ⟨D, hD⟩ := (packedGraph P hP G color encode).exists_isNClique_cliqueNum
    rw [← hD.card_eq, ← packed_clique_site_card P hP G color encode D hD.isClique]
    simpa using Finset.card_le_univ (D.image Prod.fst)
  exact hle.antisymm (by simpa [C] using hc.card_le_cliqueNum)

theorem packedGraph_sound (hq : 1 ≤ q) (hr : 2 ≤ r)
    (h : q < (packedGraph P hP G color encode).cliqueNum) : ColorfulClique G color := by
  classical
  obtain ⟨C, hc⟩ := (packedGraph P hP G color encode).exists_isNClique_cliqueNum
  let S := C.image Prod.fst
  have hS : q < S.card := by
    rwa [show S.card = C.card from packed_clique_site_card P hP G color encode C hc.isClique,
      hc.card_eq]
  have preimage (x : S) : ∃ lab : Fin digits → Fin L, (x.val, lab) ∈ C := by
    obtain ⟨⟨y, lab⟩, hy, he⟩ := Finset.mem_image.mp x.property
    change y = x.val at he
    subst y
    exact ⟨lab, hy⟩
  choose label hlabel using preimage
  have hadj {x y : S} (hne : x ≠ y) :
      packedAdjacent P G color encode (x.val, label x) (y.val, label y) :=
    hc.isClique (hlabel x) (hlabel y) (fun he => hne (Subtype.ext (congrArg Prod.fst he)))
  let : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    omega)
  have hvalid (t : Fin digits) (x : S) : P.valid x (label x t) = true := by
    obtain ⟨y, hy⟩ := exists_ne x
    exact ((hadj hy.symm).2.1 t).1
  have hcompat (t : Fin digits) (x y : S) (hne : x ≠ y) :
      P.compatible x y (label x t) (label y t) = true :=
    ((hadj hne).2.1 t).2.2
  have oneComponent (t : Fin digits) :=
    hP.sound S hS (fun x => label x t) (hvalid t) (hcompat t)
  choose assign hdec using oneComponent
  have he (i j : Fin r) (hij : i < j) : ∃ v w : V,
      color v = i ∧ color w = j ∧ G.Adj v w ∧
        encode v = (fun t => assign t i) ∧ encode w = (fun t => assign t j) := by
    obtain ⟨x, hx, y, hy, hxy, hex⟩ := hP.covers S hS i j hij
    let x' : S := ⟨x, hx⟩
    let y' : S := ⟨y, hy⟩
    have hne : x' ≠ y' := fun hh => hxy (congrArg Subtype.val hh)
    obtain ⟨v, w, hv, hw, hvw, hcoord⟩ := (hadj hne).2.2 i j hij hex
    exact ⟨v, w, hv, hw, hvw,
      funext fun t => (hcoord t).1.symm.trans (hdec t x' y' hne i j hij hex).1,
      funext fun t => (hcoord t).2.symm.trans (hdec t x' y' hne i j hij hex).2⟩
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  have vertex (i : Fin r) : ∃ v : V, color v = i ∧ encode v = fun t => assign t i := by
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
  exact ⟨v, hv, fun i j hne => (lt_or_gt_of_ne hne).elim (adj i j) (fun hj => (adj j i hj).symm)⟩

theorem packedGraph_no (hq : 1 ≤ q) (hr : 2 ≤ r) (h : ¬ ColorfulClique G color) :
    (packedGraph P hP G color encode).cliqueNum ≤ q := by
  by_contra! hlarge
  exact h (packedGraph_sound P hP G color encode hq hr hlarge)

end SubspaceClique
