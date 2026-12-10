module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import SubspaceClique.Reduction

/-! A finite certificate for the one-component clique reduction protocol. -/

@[expose] public section

namespace SubspaceClique

/-- The tables of a one-component protocol. `K` is the number of sites, `L`
is the number of candidate labels per site, and `A` is the symbol alphabet size. -/
structure PackedProtocol (r K L A : ℕ) where
  valid : Fin K → Fin L → Bool
  compatible : Fin K → Fin K → Fin L → Fin L → Bool
  exposes : Fin K → Fin K → Fin r → Fin r → Bool
  decoded : Fin K → Fin K → Fin L → Fin L → Fin r → Fin A
  deriving DecidableEq

namespace PackedProtocol

variable {r K L A : ℕ}

set_option synthInstance.maxSize 512 in
instance : Fintype (PackedProtocol r K L A) :=
  Fintype.ofEquiv
    ((Fin K → Fin L → Bool) × (Fin K → Fin K → Fin L → Fin L → Bool) ×
      (Fin K → Fin K → Fin r → Fin r → Bool) × (Fin K → Fin K → Fin L → Fin L → Fin r → Fin A))
    { toFun := fun ⟨v, c, e, d⟩ => ⟨v, c, e, d⟩
      invFun := fun p => ⟨p.valid, p.compatible, p.exposes, p.decoded⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- All edge tables are invariant under reversal of the two sites. -/
def Symmetric (P : PackedProtocol r K L A) : Prop :=
  (∀ x y a b, P.compatible x y a b = P.compatible y x b a) ∧
  (∀ x y i j, P.exposes x y i j = P.exposes y x i j) ∧
  ∀ x y a b i, P.decoded x y a b i = P.decoded y x b a i

/-- The decoded symbols for both ends of each exposed pair agree with the assignment. -/
def Decodes (P : PackedProtocol r K L A) (x y : Fin K) (a b : Fin L)
    (assignment : Fin r → Fin A) : Prop :=
  ∀ i j : Fin r, i < j → P.exposes x y i j = true →
    P.decoded x y a b i = assignment i ∧ P.decoded x y a b j = assignment j

/-- Every assignment induces a valid and compatible local labeling. -/
def Complete (P : PackedProtocol r K L A) : Prop :=
  ∀ assignment : Fin r → Fin A, ∃ label : Fin K → Fin L,
    (∀ x, P.valid x (label x) = true) ∧
    (∀ x y, x ≠ y → P.compatible x y (label x) (label y) = true) ∧
    ∀ x y, x ≠ y → P.Decodes x y (label x) (label y) assignment

/-- More than `q` valid and mutually compatible sites give a global assignment. -/
def Sound (P : PackedProtocol r K L A) (q : ℕ) : Prop :=
  ∀ S : Finset (Fin K), q < S.card → ∀ label : S → Fin L,
    (∀ x : S, P.valid x (label x) = true) →
    (∀ x y : S, x ≠ y → P.compatible x y (label x) (label y) = true) →
    ∃ assignment : Fin r → Fin A, ∀ x y : S, x ≠ y →
      P.Decodes x y (label x) (label y) assignment

/-- Every set of more than `q` sites exposes every color pair somewhere. -/
def Covers (P : PackedProtocol r K L A) (q : ℕ) : Prop :=
  ∀ S : Finset (Fin K), q < S.card → ∀ i j : Fin r, i < j →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ P.exposes x y i j = true

/-- Conditions that can be checked by finite exhaustive search in the parameters. -/
structure Certified (P : PackedProtocol r K L A) (q : ℕ) : Prop where
  symmetric : P.Symmetric
  irreflexive : ∀ x a b, P.compatible x x a b = false
  complete : P.Complete
  sound : P.Sound q
  covers : P.Covers q

instance (P : PackedProtocol r K L A) (x y : Fin K) (a b : Fin L)
    (assignment : Fin r → Fin A) : Decidable (P.Decodes x y a b assignment) := by
  unfold Decodes
  infer_instance

instance (P : PackedProtocol r K L A) : Decidable P.Symmetric := by
  unfold Symmetric
  infer_instance

instance (P : PackedProtocol r K L A) : Decidable P.Complete := by
  unfold Complete
  infer_instance

set_option synthInstance.maxSize 512 in
instance (P : PackedProtocol r K L A) (q : ℕ) : Decidable (P.Sound q) := by
  unfold Sound
  infer_instance

instance (P : PackedProtocol r K L A) (q : ℕ) : Decidable (P.Covers q) := by
  unfold Covers
  infer_instance

instance (P : PackedProtocol r K L A) (q : ℕ) : Decidable (P.Certified q) :=
  decidable_of_iff
    (P.Symmetric ∧ (∀ x a b, P.compatible x x a b = false) ∧ P.Complete ∧ P.Sound q ∧ P.Covers q)
    ⟨fun ⟨hs, hi, hc, hsound, hcov⟩ => ⟨hs, hi, hc, hsound, hcov⟩,
      fun h => ⟨h.symmetric, h.irreflexive, h.complete, h.sound, h.covers⟩⟩

end PackedProtocol

section Algebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {r K L A q d : ℕ}
variable {W : Fin K → Submodule F (Fin r → F)} {tag : Fin K → E}

private noncomputable def readLabel
    (code : ∀ x, SelfTestLabel W tag x ↪ Fin L) (x : Fin K) (a : Fin L) :
    SelfTestLabel W tag x := by
  classical
  exact if h : ∃ v, code x v = a then h.choose else
    ⟨inducedLabel 0 (W x) (tag x), evaluationTest_inducedLabel 0 (W x) (W x) (tag x) (tag x)⟩

private theorem readLabel_code (code : ∀ x, SelfTestLabel W tag x ↪ Fin L)
    (x : Fin K) (v : SelfTestLabel W tag x) : readLabel code x (code x v) = v := by
  have h : ∃ w, code x w = code x v := ⟨v, rfl⟩
  erw [readLabel, dite_eq_left h]
  exact (code x).injective h.choose_spec

private def localCompatible {x y : Fin K}
    (a : SelfTestLabel W tag x) (b : SelfTestLabel W tag y) : Prop :=
  x ≠ y ∧ evaluationTest (tag x) a.val.evaluation b.val.map ∧
    evaluationTest (tag y) b.val.evaluation a.val.map ∧ AgreeOnIntersection a.val.map b.val.map

private theorem localCompatible_comm {x y : Fin K}
    (a : SelfTestLabel W tag x) (b : SelfTestLabel W tag y) :
    localCompatible a b ↔ localCompatible b a := by
  have swap {x y : Fin K} {a : SelfTestLabel W tag x} {b : SelfTestLabel W tag y} :
      localCompatible a b → localCompatible b a := by
    rintro ⟨hne, hab, hba, hagree⟩
    exact ⟨hne.symm, hba, hab, fun v u h => (hagree u v h.symm).symm⟩
  exact ⟨swap, swap⟩

private theorem exists_decomposition {x y : Fin K} {i : Fin r}
    (hi : Pi.single i (1 : F) ∈ W x ⊔ W y) :
    ∃ uv : W x × W y, (uv.1 : Fin r → F) + (uv.2 : Fin r → F) = Pi.single i 1 := by
  obtain ⟨u, hu, v, hv, heq⟩ := Submodule.mem_sup.mp hi
  exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), heq⟩

private noncomputable def localValue {x y : Fin K}
    (a : SelfTestLabel W tag x) (b : SelfTestLabel W tag y) (i : Fin r) : Polynomials F E r := by
  classical
  exact if h : Pi.single i (1 : F) ∈ W x ⊔ W y then
    let uv := (exists_decomposition h).choose
    a.val.map uv.1 + b.val.map uv.2
  else 0

private theorem localValue_eq_global {x y : Fin K}
    (a : SelfTestLabel W tag x) (b : SelfTestLabel W tag y) {i : Fin r}
    (hi : Pi.single i (1 : F) ∈ W x ⊔ W y) {T : (Fin r → F) →ₗ[F] Polynomials F E r}
    (ha : a.val.map = T.comp (W x).subtype) (hb : b.val.map = T.comp (W y).subtype) :
    localValue a b i = T (Pi.single i 1) := by
  rw [localValue, dite_eq_left hi, ha, hb]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, ← map_add,
    (exists_decomposition hi).choose_spec]

private noncomputable def canonicalValue {x y : Fin K}
    (a : SelfTestLabel W tag x) (b : SelfTestLabel W tag y) (i : Fin r) : Polynomials F E r :=
  if x < y then localValue a b i else if y < x then localValue b a i else 0

private theorem canonicalValue_comm {x y : Fin K}
    (a : SelfTestLabel W tag x) (b : SelfTestLabel W tag y) (i : Fin r) :
    canonicalValue a b i = canonicalValue b a i := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · simp [canonicalValue, hxy, not_lt_of_gt hxy]
  · simp [canonicalValue, hxy]
  · simp [canonicalValue, hyx, not_lt_of_gt hyx]

private theorem canonicalValue_eq_global {x y : Fin K} (hxy : x ≠ y)
    (a : SelfTestLabel W tag x) (b : SelfTestLabel W tag y) {i : Fin r}
    (hi : Pi.single i (1 : F) ∈ W x ⊔ W y) {T : (Fin r → F) →ₗ[F] Polynomials F E r}
    (ha : a.val.map = T.comp (W x).subtype) (hb : b.val.map = T.comp (W y).subtype) :
    canonicalValue a b i = T (Pi.single i 1) := by
  rcases lt_or_gt_of_ne hxy with hxy | hyx
  · simpa only [canonicalValue, ite_eq_left hxy] using localValue_eq_global a b hi ha hb
  · simpa only [canonicalValue, ite_eq_right (not_lt_of_gt hyx), ite_eq_left hyx] using
      localValue_eq_global b a (by rwa [sup_comm]) hb ha

/-- The subspaces and distinct tags yield a finite certificate on any alphabet
large enough for the local labels. Unused labels represent the zero assignment. -/
theorem exists_certified_packedProtocol_of_endpoint_system [Finite E]
    (hqr : r ≤ q) (W : Fin K → Submodule F (Fin r → F)) (tag : Fin K ↪ E)
    (hWdim : ∀ x, Module.finrank F (W x) ≤ d) (hWrec : EndpointRecovery W q)
    (hA : Nat.card E ^ r = A) (hL : A ^ (d + 1) ≤ L) :
    ∃ P : PackedProtocol r K L A, P.Certified q := by
  classical
  let : Fintype (Polynomials F E r) := Fintype.ofFinite _
  let codeP : Polynomials F E r ≃ Fin A := Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card, card_polynomials, hA])
  have hcode (x : Fin K) : Nonempty (SelfTestLabel W tag x ↪ Fin L) := by
    let : Fintype (SelfTestLabel W tag x) := Fintype.ofFinite _
    apply Function.Embedding.nonempty_of_card_le
    have hraw : Nat.card (SelfTestLabel W tag x) ≤ Nat.card (Label E (W x)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hbound := hraw.trans (card_label_le (E := E) (W x) (hWdim x))
    rw [hA] at hbound
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hbound.trans hL
  let code (x : Fin K) := (hcode x).some
  let P : PackedProtocol r K L A :=
    { valid := fun _ _ => true
      compatible := fun x y a b => decide (localCompatible (readLabel code x a) (readLabel code y b))
      exposes := fun x y i j => decide
        (Pi.single i (1 : F) ∈ W x ⊔ W y ∧ Pi.single j (1 : F) ∈ W x ⊔ W y)
      decoded := fun x y a b i => codeP (canonicalValue (readLabel code x a) (readLabel code y b) i) }
  have hcomp (x y : Fin K) (a b : Fin L) : P.compatible x y a b = true ↔
      localCompatible (readLabel code x a) (readLabel code y b) := by simp [P]
  have hexpose (x y : Fin K) (i j : Fin r) : P.exposes x y i j = true ↔
      Pi.single i (1 : F) ∈ W x ⊔ W y ∧ Pi.single j (1 : F) ∈ W x ⊔ W y := by simp [P]
  have hdecoded (x y : Fin K) (a b : Fin L) (hxy : x ≠ y)
      (T : (Fin r → F) →ₗ[F] Polynomials F E r)
      (ha : (readLabel code x a).val.map = T.comp (W x).subtype)
      (hb : (readLabel code y b).val.map = T.comp (W y).subtype) :
      P.Decodes x y a b (fun i => codeP (T (Pi.single i 1))) := by
    intro i j _ hij
    obtain ⟨hi, hj⟩ := (hexpose x y i j).mp hij
    exact ⟨congrArg codeP (canonicalValue_eq_global hxy _ _ hi ha hb),
      congrArg codeP (canonicalValue_eq_global hxy _ _ hj ha hb)⟩
  refine ⟨P, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro x y a b
    apply Bool.eq_iff_iff.mpr
    rw [hcomp, hcomp, localCompatible_comm]
  · intro x y i j
    apply Bool.eq_iff_iff.mpr
    rw [hexpose, hexpose, sup_comm (W x) (W y)]
  · intro x y a b i
    exact congrArg codeP (canonicalValue_comm _ _ i)
  · intro x a b
    simp [P, localCompatible]
  · intro assignment
    let T : (Fin r → F) →ₗ[F] Polynomials F E r :=
      linearFromValues (fun i => codeP.symm (assignment i))
    let label (x : Fin K) := code x (inducedOutputVertex W tag T x).2
    have hread (x : Fin K) : readLabel code x (label x) = (inducedOutputVertex W tag T x).2 :=
      readLabel_code code x _
    refine ⟨label, fun _ => rfl, ?_, ?_⟩
    · intro x y hxy
      apply (hcomp _ _ _ _).mpr
      rw [hread, hread]
      exact ⟨hxy, evaluationTest_inducedLabel T (W x) (W y) (tag x) (tag y),
        evaluationTest_inducedLabel T (W y) (W x) (tag y) (tag x), fun _ _ h => congrArg T h⟩
    · intro x y hxy
      have hd := hdecoded x y (label x) (label y) hxy T
        (by rw [hread]; rfl) (by rw [hread]; rfl)
      have he : (fun i => codeP (T (Pi.single i 1))) = assignment := by
        funext i
        simp [T]
      rwa [he] at hd
  · intro S hS label _ hcompatible
    let a (x : S) := readLabel code x (label x)
    have heval (x y : S) : evaluationTest (tag x) (a x).val.evaluation (a y).val.map := by
      by_cases h : x = y
      · subst y
        exact (a x).property
      · exact ((hcomp _ _ _ _).mp (hcompatible x y h)).2.1
    obtain ⟨T, hT⟩ := agreement W tag tag.injective S (hqr.trans hS.le)
      (fun x => (a x).val) heval
    exact ⟨fun i => codeP (T (Pi.single i 1)), fun x y hxy =>
      hdecoded x y (label x) (label y) (fun h => hxy (Subtype.ext h)) T (hT x) (hT y)⟩
  · intro S hS i j hij
    obtain ⟨x, hx, y, hy, hxy, hi, hj⟩ := hWrec S hS i j hij
    exact ⟨x, hx, y, hy, hxy, (hexpose x y i j).mpr ⟨hi, hj⟩⟩

end Algebra

/-- A parameter-only certificate exists using one extension of degree `R`.
Packing several symbols can therefore use this same field and protocol. -/
theorem exists_certified_packedProtocol (r R : ℕ) (hr : 2 ≤ r) (hR : 2 ≤ R) :
    let q := reductionFieldOrder r R
    let K := q ^ R
    let A := K ^ r
    ∃ P : PackedProtocol r K (A ^ (2 * R + 1)) A, P.Certified q := by
  classical
  dsimp only
  obtain ⟨F, field, fintype, charP, horder, hqr, W, hdim, hrec⟩ :=
    exists_endpoint_system r R hr hR
  let : Field F := field
  let : Fintype F := fintype
  let : CharP F 2 := charP
  let q := reductionFieldOrder r R
  let K := q ^ R
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : NeZero R := ⟨by omega⟩
  let E := FiniteField.Extension F 2 R
  let : Fintype E := Fintype.ofFinite E
  have hE : Nat.card E = K := by
    change Nat.card (FiniteField.Extension F 2 R) = q ^ R
    rw [FiniteField.natCard_extension, Nat.card_eq_fintype_card, horder]
  have hsites : Fintype.card (Fin R → F) = K := by
    rw [Fintype.card_pi_const, horder]
  let e : Fin K ≃ (Fin R → F) := (Fintype.equivFinOfCardEq hsites).symm
  let tag : Fin K ↪ E := (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hE])).some
  have hrec' : EndpointRecovery (fun x => W (e x)) q := by
    intro S hS i j hij
    let T := S.map e.toEmbedding
    have ht : Fintype.card F < T.card := by simpa [T, horder] using hS
    obtain ⟨x, hx, y, hy, hxy, hi, hj⟩ := hrec T ht i j hij
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    exact ⟨x', hx', y', hy', fun h => hxy (congrArg e h), hi, hj⟩
  exact exists_certified_packedProtocol_of_endpoint_system (horder ▸ hqr)
    (fun x => W (e x)) tag (fun x => hdim (e x)) hrec' (by rw [hE]) le_rfl

end SubspaceClique
