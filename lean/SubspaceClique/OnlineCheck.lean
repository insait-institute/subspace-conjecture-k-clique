module

public import SubspaceClique.GraphEncoding

/-! The adjacency test evaluated by the deterministic online phase. -/

@[expose] public section

namespace SubspaceClique

variable {r K L A digits : ℕ}

def matrixCopyEncoding (M : GraphMatrix) (h : r * M.n ≤ A ^ digits) :
    (Fin r × Fin M.n) ↪ (Fin digits → Fin A) :=
  finProdFinEquiv.toEmbedding.trans (packedEncoding h)

/-- Pack the symbols decoded for a color into a natural number. -/
def decodedCode (P : PackedProtocol r K L A) (x y : PackedVertex K L digits) (i : Fin r) :
    Fin (A ^ digits) :=
  finFunctionFinEquiv (fun t => P.decoded x.1 y.1 (x.2 t) (y.2 t) i)

/-- The quotient of a copied vertex ID by the source order is its color, and the
remainder is the original vertex ID. One bit lookup checks the original adjacency. -/
def copyEdgeBit (M : GraphMatrix) (i j u v : ℕ) : Bool :=
  (u / M.n == i) && (v / M.n == j) &&
    M.bits[v % M.n + M.n * (u % M.n)]?.getD false

theorem copyEdgeBit_iff (M : GraphMatrix) (hn : 0 < M.n) {u v : ℕ} (i j : Fin r) (hij : i < j) :
    copyEdgeBit M i j u v = true ↔
      ∃ (a b : Fin r × Fin M.n), a.1 = i ∧ b.1 = j ∧
        (colorCopies M.graph r).Adj a b ∧ (finProdFinEquiv a).val = u ∧
          (finProdFinEquiv b).val = v := by
  simp only [copyEdgeBit, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hu, hv⟩, hbit⟩
    let a : Fin r × Fin M.n := (⟨u / M.n, hu ▸ i.isLt⟩, ⟨u % M.n, Nat.mod_lt _ hn⟩)
    let b : Fin r × Fin M.n := (⟨v / M.n, hv ▸ j.isLt⟩, ⟨v % M.n, Nat.mod_lt _ hn⟩)
    have ha : a.1 = i := Fin.ext hu
    have hb : b.1 = j := Fin.ext hv
    have hab : a.1 ≠ b.1 := by rw [ha, hb]; exact hij.ne
    refine ⟨a, b, ha, hb, ⟨hab, hbit⟩, ?_, ?_⟩
    · exact Nat.mod_add_div u M.n
    · exact Nat.mod_add_div v M.n
  · rintro ⟨a, b, ha, hb, hab, rfl, rfl⟩
    have hv (x : Fin r × Fin M.n) :
        (finProdFinEquiv x).val / M.n = x.1.val ∧ (finProdFinEquiv x).val % M.n = x.2.val :=
      ⟨congrArg (fun y : Fin r × Fin M.n => y.1.val) (finProdFinEquiv.symm_apply_apply x),
        congrArg (fun y : Fin r × Fin M.n => y.2.val) (finProdFinEquiv.symm_apply_apply x)⟩
    refine ⟨⟨(hv a).1.trans (congrArg Fin.val ha), (hv b).1.trans (congrArg Fin.val hb)⟩, ?_⟩
    rw [(hv a).2, (hv b).2]
    exact hab.2

/-- Bounded loops over the packed coordinates and the color pairs evaluate the
adjacency bit of the constructed graph. -/
def onlineAdjacency (P : PackedProtocol r K L A) (M : GraphMatrix)
    (x y : PackedVertex K L digits) : Bool :=
  (x.1 != y.1) &&
    ((List.finRange digits).all fun t =>
      P.valid x.1 (x.2 t) && P.valid y.1 (y.2 t) && P.compatible x.1 y.1 (x.2 t) (y.2 t)) &&
    (List.finRange r).all fun i => (List.finRange r).all fun j =>
      if i < j ∧ P.exposes x.1 y.1 i j = true then
        copyEdgeBit M i j (decodedCode P x y i) (decodedCode P x y j)
      else true

private theorem decodedCode_eq_iff (P : PackedProtocol r K L A) (M : GraphMatrix)
    (h : r * M.n ≤ A ^ digits) (x y : PackedVertex K L digits) (i : Fin r)
    (v : Fin r × Fin M.n) :
    (decodedCode P x y i).val = (finProdFinEquiv v).val ↔
      ∀ t, P.decoded x.1 y.1 (x.2 t) (y.2 t) i = matrixCopyEncoding M h v t := by
  change (finFunctionFinEquiv (fun t => P.decoded x.1 y.1 (x.2 t) (y.2 t) i)).val =
    (Fin.castLEEmb h (finProdFinEquiv v)).val ↔ _
  rw [Fin.val_inj]
  constructor
  · intro he t
    have ht := congrArg (fun s : Fin (A ^ digits) => finFunctionFinEquiv.symm s t) he
    simpa only [matrixCopyEncoding, packedEncoding, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using ht
  · intro he
    apply finFunctionFinEquiv.symm.injective
    funext t
    simpa only [matrixCopyEncoding, packedEncoding, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using he t

/-- The executable edge test implements exactly the labeled graph's adjacency. -/
theorem onlineAdjacency_iff (P : PackedProtocol r K L A) (M : GraphMatrix)
    (hn : 0 < M.n) (h : r * M.n ≤ A ^ digits) (x y : PackedVertex K L digits) :
    onlineAdjacency P M x y = true ↔
      packedAdjacent P (colorCopies M.graph r) Prod.fst (matrixCopyEncoding M h) x y := by
  simp only [onlineAdjacency, Bool.and_eq_true, bne_iff_ne, List.all_eq_true,
    List.mem_finRange, forall_const, packedAdjacent]
  constructor
  · rintro ⟨⟨hne, hgood⟩, hcheck⟩
    refine ⟨hne, fun t => ⟨(hgood t).1.1, (hgood t).1.2, (hgood t).2⟩, ?_⟩
    intro i j hij he
    have hb : copyEdgeBit M i j (decodedCode P x y i) (decodedCode P x y j) = true := by
      simpa [hij, he] using hcheck i j
    obtain ⟨u, v, hu, hv, huv, hdi, hdj⟩ := (copyEdgeBit_iff M hn i j hij).mp hb
    exact ⟨u, v, hu, hv, huv, fun t => ⟨
      (decodedCode_eq_iff P M h x y i u).mp hdi.symm t,
      (decodedCode_eq_iff P M h x y j v).mp hdj.symm t⟩⟩
  · rintro ⟨hne, hgood, hcheck⟩
    refine ⟨⟨hne, fun t => ⟨⟨(hgood t).1, (hgood t).2.1⟩, (hgood t).2.2⟩⟩, ?_⟩
    intro i j
    by_cases hi : i < j ∧ P.exposes x.1 y.1 i j = true
    · obtain ⟨u, v, hu, hv, huv, hd⟩ := hcheck i j hi.1 hi.2
      have hb := (copyEdgeBit_iff M hn i j hi.1).mpr ⟨u, v, hu, hv, huv,
        ((decodedCode_eq_iff P M h x y i u).mpr (fun t => (hd t).1)).symm,
        ((decodedCode_eq_iff P M h x y j v).mpr (fun t => (hd t).2)).symm⟩
      simp [hi, hb]
    · simp [hi]

/-- The packed graph with its vertices numbered in site and label order. -/
def numberedPackedGraph (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (M : GraphMatrix) (h : r * M.n ≤ A ^ digits) : SimpleGraph (Fin (K * L ^ digits)) :=
  (packedGraph P hP (colorCopies M.graph r) Prod.fst (matrixCopyEncoding M h)).comap
    packedVertexEquiv.symm

/-- Use the executable Boolean check to decide adjacency in the numbered graph. -/
@[instance_reducible]
def numberedPackedGraphDecidable (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (M : GraphMatrix) (hn : 0 < M.n) (h : r * M.n ≤ A ^ digits) :
    DecidableRel (numberedPackedGraph P hP M h).Adj := fun i j =>
  decidable_of_iff (onlineAdjacency P M (packedVertexEquiv.symm i) (packedVertexEquiv.symm j) = true)
    (onlineAdjacency_iff P M hn h _ _)

/-- Write the numbered graph by running the executable online check once per entry. -/
def onlineMatrix (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (M : GraphMatrix) (hn : 0 < M.n) (h : r * M.n ≤ A ^ digits) : GraphMatrix :=
  @GraphMatrix.ofGraph _ (numberedPackedGraph P hP M h) (numberedPackedGraphDecidable P hP M hn h)

@[simp] theorem onlineMatrix_n (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (M : GraphMatrix) (hn : 0 < M.n) (h : r * M.n ≤ A ^ digits) :
    (onlineMatrix P hP M hn h).n = K * L ^ digits := rfl

@[simp] theorem onlineMatrix_graph (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (M : GraphMatrix) (hn : 0 < M.n) (h : r * M.n ≤ A ^ digits) :
    (onlineMatrix P hP M hn h).graph = numberedPackedGraph P hP M h :=
  @GraphMatrix.ofGraph_graph _ (numberedPackedGraph P hP M h) (numberedPackedGraphDecidable P hP M hn h)

/-- The marked position in the output word contains the result of its online adjacency check. -/
theorem onlineMatrix_word_edgeBit (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (M : GraphMatrix) (hn : 0 < M.n) (h : r * M.n ≤ A ^ digits)
    (i j : Fin (K * L ^ digits)) :
    (onlineMatrix P hP M hn h).word[K * L ^ digits + 1 + (j.val + K * L ^ digits * i.val)]?.getD false =
      onlineAdjacency P M (packedVertexEquiv.symm i) (packedVertexEquiv.symm j) := by
  let out := onlineMatrix P hP M hn h
  let a : Fin out.n := i
  let b : Fin out.n := j
  change out.word[out.n + 1 + (finProdFinEquiv (a, b)).val]?.getD false = _
  rw [GraphMatrix.word_edgeBit out a b]
  apply Bool.eq_iff_iff.mpr
  change out.graph.Adj a b ↔ _
  have he : out.graph.Adj a b = (numberedPackedGraph P hP M h).Adj i j :=
    congrArg (fun G : SimpleGraph (Fin (K * L ^ digits)) => G.Adj i j) (onlineMatrix_graph P hP M hn h)
  exact (Iff.of_eq he).trans (onlineAdjacency_iff P M hn h _ _).symm

/-- The least positive word width with enough codes for the color copies. -/
def onlineDigits (A r n : ℕ) (hA : 1 < A) : ℕ :=
  extensionExponent (q := A) (r := 1) 1 (r * n) hA Nat.one_pos

theorem onlineDigits_pos (A r n : ℕ) (hA : 1 < A) : 0 < onlineDigits A r n hA :=
  (extensionExponent_spec (q := A) (r := 1) 1 (r * n) hA Nat.one_pos).1

theorem onlineDigits_le_mul (A r n : ℕ) (hA : 1 < A) (hn : 0 < r * n) :
    onlineDigits A r n hA ≤ r * n :=
  extensionExponent_min 1 (r * n) hA Nat.one_pos hn (by
    simpa only [Nat.mul_one] using (Nat.lt_pow_self hA (n := r * n)).le)

theorem onlineDigits_capacity (A r n : ℕ) (hA : 1 < A) : r * n ≤ A ^ onlineDigits A r n hA := by
  simpa only [onlineDigits, Nat.mul_one] using
    (extensionExponent_spec (q := A) (r := 1) 1 (r * n) hA Nat.one_pos).2

theorem onlineDigits_capacity_le (A r n : ℕ) (hA : 1 < A) (hn : 0 < r * n) :
    A ^ onlineDigits A r n hA ≤ A * (r * n) := by
  simpa only [onlineDigits, Nat.mul_one, pow_one] using
    (extensionExponent_size (q := A) (r := 1) (R := 1) hA Nat.one_pos Nat.one_pos hn)

/-- The online reduction, with the supplied certified protocol as its parameter data. -/
def packedCliqueInstance (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (M : GraphMatrix) (hn : 0 < M.n) (hA : 1 < A) : MatrixClique :=
  (K, onlineMatrix P hP M hn (onlineDigits_capacity A r M.n hA))

@[simp] theorem packedCliqueInstance_n (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (M : GraphMatrix) (hn : 0 < M.n) (hA : 1 < A) :
    (packedCliqueInstance P hP M hn hA).2.n = K * L ^ onlineDigits A r M.n hA := rfl

private theorem cliqueNum_le_of_embedding {X Y : Type*} [Finite Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ↪g H) : G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  have h : H.IsClique (S.map e.toEmbedding : Finset Y) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact e.map_adj_iff.mpr (hS.isClique hx hy (fun he => hab (congrArg e he)))
  have hsend := h.card_le_cliqueNum
  rwa [Finset.card_map, hS.card_eq] at hsend

/-- The online map has the same partite structure and clique guarantees as the protocol. -/
theorem packedCliqueInstance_correct (P : PackedProtocol r K L A) {q : ℕ} (hP : P.Certified q)
    (M : GraphMatrix) (hn : 0 < M.n) (hA : 1 < A) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    let out := packedCliqueInstance P hP M hn hA
    out.2.graph.Colorable K ∧
      (r ≤ M.graph.cliqueNum → out.2.graph.cliqueNum = K) ∧
      (M.graph.cliqueNum < r → out.2.graph.cliqueNum ≤ q) := by
  let h := onlineDigits_capacity A r M.n hA
  let G := packedGraph P hP (colorCopies M.graph r) Prod.fst (matrixCopyEncoding M h)
  let e : (numberedPackedGraph P hP M h) ≃g G := SimpleGraph.Iso.comap packedVertexEquiv.symm G
  have hnum : (numberedPackedGraph P hP M h).cliqueNum = G.cliqueNum :=
    (cliqueNum_le_of_embedding e.toEmbedding).antisymm (cliqueNum_le_of_embedding e.symm.toEmbedding)
  let out := onlineMatrix P hP M hn h
  have he : out.graph = numberedPackedGraph P hP M h := onlineMatrix_graph P hP M hn h
  have houtNum : out.graph.cliqueNum = G.cliqueNum :=
    (congrArg (fun H : SimpleGraph (Fin out.n) => H.cliqueNum) he).trans hnum
  have hpart : (numberedPackedGraph P hP M h).Colorable K :=
    ⟨SimpleGraph.Coloring.mk (fun v => (packedVertexEquiv.symm v).1) (fun ha => ha.1)⟩
  change out.graph.Colorable K ∧ (r ≤ M.graph.cliqueNum → out.graph.cliqueNum = K) ∧
    (M.graph.cliqueNum < r → out.graph.cliqueNum ≤ q)
  refine ⟨he.symm ▸ hpart, ?_, ?_⟩
  · intro hyes
    exact houtNum.trans (packedGraph_complete P hP _ _ _ ((colorCopies_correct M.graph r).mpr hyes))
  · intro hno
    rw [houtNum]
    exact packedGraph_no P hP _ _ _ hq hr (fun hc => hno.not_ge ((colorCopies_correct M.graph r).mp hc))

/-- The number of output vertices has the polynomial degree of the original construction. -/
theorem packedCliqueInstance_size {R : ℕ} (P : PackedProtocol r K (A ^ (2 * R + 1)) A)
    {q : ℕ} (hP : P.Certified q) (M : GraphMatrix) (hn : 0 < M.n) (hA : 1 < A) (hr : 2 ≤ r) :
    (packedCliqueInstance P hP M hn hA).2.n ≤
      (K * (A * r) ^ (2 * R + 1)) * M.n ^ (2 * R + 1) := by
  change K * (A ^ (2 * R + 1)) ^ onlineDigits A r M.n hA ≤ _
  rw [← pow_mul, mul_comm (2 * R + 1), pow_mul, mul_assoc, ← mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left (onlineDigits_capacity_le A r M.n hA
    (Nat.mul_pos (by omega) hn)) _)

end SubspaceClique
