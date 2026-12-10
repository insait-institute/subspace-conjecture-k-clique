module

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import SubspaceClique.ProtocolEncoding

/-! Parameter-only deterministic search for a certified packed protocol. -/

@[expose] public section

namespace SubspaceClique

/-- A partial labeling uses radix `L+1`, with `L` denoting an absent site. -/
def occupiedCount (L code : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => occupiedCount L code n + if tableDigit (L + 1) code n < L then 1 else 0

/-- The arithmetic decoding consistency check for one pair of occupied sites. -/
def rawDecodes (r K L A : ℕ) (c : ProtocolCodes) (x y a b s : ℕ) : Prop :=
  ∀ i < r, ∀ j < r, i < j → exposesDigit r K c x y i j = 1 →
    decodedDigit r K L A c x y a b i = tableDigit A s i ∧
      decodedDigit r K L A c x y a b j = tableDigit A s j

/-- Every coded assignment has a complete labeling. -/
def rawComplete (r K L A : ℕ) (c : ProtocolCodes) : Prop :=
  let label := tableDigit L
  ∀ s < A ^ r, ∃ t < L ^ K,
    (∀ x < K, validDigit L c x (label t x) = 1) ∧
    (∀ x < K, ∀ y < K, x ≠ y → compatibleDigit K L c x y (label t x) (label t y) = 1) ∧
    ∀ x < K, ∀ y < K, x ≠ y → rawDecodes r K L A c x y (label t x) (label t y) s

/-- The coded partial labeling is sound whenever it occupies more than `q` sites. -/
def rawSound (r q K L A : ℕ) (c : ProtocolCodes) : Prop :=
  let partialLabel := tableDigit (L + 1)
  ∀ t < (L + 1) ^ K, q < occupiedCount L t K →
    (∀ x < K, partialLabel t x < L → validDigit L c x (partialLabel t x) = 1) →
    (∀ x < K, ∀ y < K, partialLabel t x < L → partialLabel t y < L → x ≠ y →
      compatibleDigit K L c x y (partialLabel t x) (partialLabel t y) = 1) →
    ∃ s < A ^ r, ∀ x < K, ∀ y < K, partialLabel t x < L → partialLabel t y < L → x ≠ y →
      rawDecodes r K L A c x y (partialLabel t x) (partialLabel t y) s

/-- The occupied sites of a coded partial labeling cover each pair of colors. -/
def rawCovers (r q K L : ℕ) (c : ProtocolCodes) : Prop :=
  let partialLabel := tableDigit (L + 1)
  ∀ t < (L + 1) ^ K, q < occupiedCount L t K →
    ∀ i < r, ∀ j < r, i < j → ∃ x < K, ∃ y < K,
      partialLabel t x < L ∧ partialLabel t y < L ∧ x ≠ y ∧ exposesDigit r K c x y i j = 1

/-- A bounded arithmetic version of all the protocol checks. -/
def rawCertified (r q K L A : ℕ) (c : ProtocolCodes) : Prop :=
  let compatible := compatibleDigit K L c
  let exposes := exposesDigit r K c
  let decoded := decodedDigit r K L A c
  (∀ x < K, ∀ y < K, ∀ a < L, ∀ b < L, compatible x y a b = compatible y x b a) ∧
  (∀ x < K, ∀ y < K, ∀ i < r, ∀ j < r, exposes x y i j = exposes y x i j) ∧
  (∀ x < K, ∀ y < K, ∀ a < L, ∀ b < L, ∀ i < r, decoded x y a b i = decoded y x b a i) ∧
  (∀ x < K, ∀ a < L, ∀ b < L, compatible x x a b = 0) ∧
  rawComplete r K L A c ∧ rawSound r q K L A c ∧ rawCovers r q K L c

private theorem prBall {α : Type*} [Primcodable α] {p : α → ℕ → Prop} {n : α → ℕ}
    (hn : Primrec n) (hp : PrimrecRel (fun i a => p a i)) :
    PrimrecPred (fun a => ∀ i < n a, p a i) :=
  (hp.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

private theorem prBex {α : Type*} [Primcodable α] {p : α → ℕ → Prop} {n : α → ℕ}
    (hn : Primrec n) (hp : PrimrecRel (fun i a => p a i)) :
    PrimrecPred (fun a => ∃ i < n a, p a i) :=
  (hp.exists_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

private theorem prImp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun a => by
    classical
    by_cases h : p a <;> simp [h]

private theorem prPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem prFst {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β × γ} (hf : Primrec f) : Primrec (fun a => (f a).1) := Primrec.fst.comp hf

private theorem prSnd {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β × γ} (hf : Primrec f) : Primrec (fun a => (f a).2) := Primrec.snd.comp hf

open Lean Elab Tactic in
elab "pr_step" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let fn := target.getAppArgs.back!.consumeMData
  let body := if fn.isLambda then fn.bindingBody!.consumeMData.headBeta else fn
  let head := body.getAppFn.constName?
  let act (s : TSyntax `tactic) := evalTactic s
  match target.getAppFn.constName? with
  | some ``PrimrecRel => act (← `(tactic| unfold PrimrecRel))
  | some ``Primrec₂ => act (← `(tactic| unfold Primrec₂))
  | some ``PrimrecPred =>
    if body.isForall then
      if body.bindingDomain!.isConstOf ``Nat then act (← `(tactic| apply prBall))
      else act (← `(tactic| apply prImp))
    else match head with
      | some ``And => act (← `(tactic| apply PrimrecPred.and))
      | some ``Or => act (← `(tactic| apply PrimrecPred.or))
      | some ``Not | some ``Ne => act (← `(tactic| apply PrimrecPred.not))
      | some ``Exists => act (← `(tactic| apply prBex))
      | some ``Eq => act (← `(tactic| apply Primrec.eq.comp))
      | some ``LT.lt => act (← `(tactic| apply Primrec.nat_lt.comp))
      | some ``LE.le => act (← `(tactic| apply Primrec.nat_le.comp))
      | _ => throwError "Unrecognized primitive recursive predicate {target}"
  | some ``Primrec =>
    if !fn.isLambda && head == some ``Prod.fst then act (← `(tactic| apply Primrec.fst))
    else if !fn.isLambda && head == some ``Prod.snd then act (← `(tactic| apply Primrec.snd))
    else if body.isBVar then act (← `(tactic| apply Primrec.id))
    else if body.isProj then
      if body.projIdx! = 0 then act (← `(tactic| apply prFst))
      else act (← `(tactic| apply prSnd))
    else if !body.hasLooseBVars then act (← `(tactic| apply Primrec.const))
    else match head with
      | some ``HAdd.hAdd => act (← `(tactic| apply Primrec.nat_add.comp))
      | some ``HSub.hSub => act (← `(tactic| apply Primrec.nat_sub.comp))
      | some ``HMul.hMul => act (← `(tactic| apply Primrec.nat_mul.comp))
      | some ``HDiv.hDiv => act (← `(tactic| apply Primrec.nat_div.comp))
      | some ``HMod.hMod => act (← `(tactic| apply Primrec.nat_mod.comp))
      | some ``HPow.hPow => act (← `(tactic| apply prPow.comp))
      | some ``Prod.fst => act (← `(tactic| apply prFst))
      | some ``Prod.snd => act (← `(tactic| apply prSnd))
      | _ => throwError "Unrecognized primitive recursive function {target}"
  | _ => throwError "Expected a primitive recursion goal {target}"

local macro "pr_arithmetic" : tactic => `(tactic| repeat' pr_step)

private theorem prOccupiedCount : Primrec (fun (t : ℕ × ℕ × ℕ) => occupiedCount t.1 t.2.1 t.2.2) := by
  have h : Primrec₂ (fun (a : ℕ × ℕ × ℕ) (st : ℕ × ℕ) =>
      st.2 + if tableDigit (a.1 + 1) a.2.1 st.1 < a.1 then 1 else 0) := by
    apply Primrec₂.mk
    apply Primrec.nat_add.comp
    · pr_arithmetic
    · apply Primrec.ite
      · unfold tableDigit; pr_arithmetic
      · exact Primrec.const 1
      · exact Primrec.const 0
  apply (Primrec.nat_rec' (Primrec.snd.comp Primrec.snd) (Primrec.const 0) h).of_eq
  rintro ⟨L, t, K⟩
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [occupiedCount]
    exact congrArg (· + (if tableDigit (L + 1) t K < L then 1 else 0)) ih

private theorem prCount {α : Type*} [Primcodable α] {f g h : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => occupiedCount (f a) (g a) (h a)) :=
  prOccupiedCount.comp (hf.pair (hg.pair hh))

set_option maxHeartbeats 1500000 in
/-- Certificate verification on the uniform numeric representation is primitive recursive. -/
theorem rawCertified_primrec :
    PrimrecPred (fun a : ℕ × ℕ × ℕ × ℕ × ℕ × ProtocolCodes =>
      rawCertified a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) := by
  dsimp only [rawCertified, rawComplete, rawSound, rawCovers, rawDecodes,
    validDigit, compatibleDigit, exposesDigit, decodedDigit, tableDigit]
  pr_arithmetic
  all_goals apply prCount <;> pr_arithmetic

/-- Every length-`n` word over an alphabet of size `B` has a code less than `B ^ n`. -/
theorem exists_tableCode {B n : ℕ} (hB : 0 < B) (f : Fin n → Fin B) :
    ∃ t < B ^ n, ∀ i : Fin n, tableDigit B t i = (f i : ℕ) := by
  induction n with
  | zero => exact ⟨0, by simp, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨t, ht, hd⟩ := ih (Fin.tail f)
    let c := (f 0 : ℕ) + B * t
    refine ⟨c, ?_, ?_⟩
    · calc
        c < B + B * t := Nat.add_lt_add_right (f 0).isLt _
        _ = B * (t + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ B ^ (n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ht
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [c, tableDigit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      · change ((f 0 : ℕ) + B * t) / B ^ ((j : ℕ) + 1) % B = _
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt (f 0).isLt, zero_add]
        exact hd j

/-- The arithmetic occupied counter counts the sites whose digit is not the sentinel. -/
theorem occupiedCount_eq_card (L t K : ℕ) :
    occupiedCount L t K = (Finset.univ.filter fun x : Fin K => tableDigit (L + 1) t x < L).card := by
  classical
  rw [Finset.card_filter]
  induction K with
  | zero => simp [occupiedCount]
  | succ K ih =>
    rw [occupiedCount, Fin.sum_univ_castSucc, ih]
    rfl

private theorem flattenPair_val {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b) : ℕ) = a * n + b := by
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private def codedBool (b : Bool) : Fin 2 := if b then 1 else 0

private theorem decode_codedBool (b : Bool) : ((codedBool b : ℕ) == 1) = b := by cases b <;> rfl

private theorem packedProtocol_eq {r K L A : ℕ} (P Q : PackedProtocol r K L A)
    (hv : P.valid = Q.valid) (hc : P.compatible = Q.compatible)
    (he : P.exposes = Q.exposes) (hd : P.decoded = Q.decoded) : P = Q := by
  cases P
  cases Q
  simp_all

/-- The serializer can represent each protocol using bounded natural codes. -/
theorem exists_protocolCodes {r K L A : ℕ} (hA : 0 < A) (P : PackedProtocol r K L A) :
    ∃ c : ProtocolCodes,
      c.1 < 2 ^ (K * L) ∧ c.2.1 < 2 ^ (K * K * L * L) ∧ c.2.2.1 < 2 ^ (K * K * r * r) ∧
      c.2.2.2 < A ^ (K * K * L * L * r) ∧ decodeProtocol r K L A hA c = P := by
  let eV : Fin K × Fin L ≃ Fin (K * L) := finProdFinEquiv
  let eXY : Fin K × Fin K ≃ Fin (K * K) := finProdFinEquiv
  let eC₁ : (Fin K × Fin K) × Fin L ≃ Fin (K * K * L) :=
    (eXY.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let eC : ((Fin K × Fin K) × Fin L) × Fin L ≃ Fin (K * K * L * L) :=
    (eC₁.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let eE₁ : (Fin K × Fin K) × Fin r ≃ Fin (K * K * r) :=
    (eXY.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let eE : ((Fin K × Fin K) × Fin r) × Fin r ≃ Fin (K * K * r * r) :=
    (eE₁.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let eD : (((Fin K × Fin K) × Fin L) × Fin L) × Fin r ≃ Fin (K * K * L * L * r) :=
    (eC.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  obtain ⟨v, hv, hV⟩ := exists_tableCode (by decide : 0 < 2)
    (fun z => let a := eV.symm z; codedBool (P.valid a.1 a.2))
  obtain ⟨c, hc, hC⟩ := exists_tableCode (by decide : 0 < 2)
    (fun z => let a := eC.symm z; codedBool (P.compatible a.1.1.1 a.1.1.2 a.1.2 a.2))
  obtain ⟨e, he, hE⟩ := exists_tableCode (by decide : 0 < 2)
    (fun z => let a := eE.symm z; codedBool (P.exposes a.1.1.1 a.1.1.2 a.1.2 a.2))
  obtain ⟨d, hd, hD⟩ := exists_tableCode hA
    (fun z => let a := eD.symm z; P.decoded a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2 a.2)
  refine ⟨(v, c, e, d), hv, hc, he, hd, ?_⟩
  apply packedProtocol_eq
  · funext x a
    have H := hV (eV (x, a))
    simp only [Equiv.symm_apply_apply, eV, flattenPair_val] at H
    change (tableDigit 2 v (x * L + a) == 1) = _
    rw [H, decode_codedBool]
  · funext x y a b
    have H := hC (eC (((x, y), a), b))
    dsimp only at H
    rw [Equiv.symm_apply_apply] at H
    have hi : (eC (((x, y), a), b) : ℕ) = ((x * K + y) * L + a) * L + b := by
      change (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (x, y), a), b) : ℕ) = _
      simp only [flattenPair_val]
    rw [hi] at H
    change (tableDigit 2 c (((x * K + y) * L + a) * L + b) == 1) = _
    rw [H, decode_codedBool]
  · funext x y i j
    have H := hE (eE (((x, y), i), j))
    dsimp only at H
    rw [Equiv.symm_apply_apply] at H
    have hi : (eE (((x, y), i), j) : ℕ) = ((x * K + y) * r + i) * r + j := by
      change (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (x, y), i), j) : ℕ) = _
      simp only [flattenPair_val]
    rw [hi] at H
    change (tableDigit 2 e (((x * K + y) * r + i) * r + j) == 1) = _
    rw [H, decode_codedBool]
  · funext x y a b i
    apply Fin.ext
    have H := hD (eD ((((x, y), a), b), i))
    dsimp only at H
    rw [Equiv.symm_apply_apply] at H
    have hi : (eD ((((x, y), a), b), i) : ℕ) = (((x * K + y) * L + a) * L + b) * r + i := by
      change (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (x, y), a), b), i) : ℕ) = _
      simp only [flattenPair_val]
    rw [hi] at H
    exact H

theorem rawDecodes_iff {r K L A v : ℕ} (hA : 0 < A) (c : ProtocolCodes)
    (x y : Fin K) (a b : Fin L) (s : Fin r → Fin A)
    (HD : ∀ i : Fin r, tableDigit A v i = (s i : ℕ)) :
    rawDecodes r K L A c x y a b v ↔ (decodeProtocol r K L A hA c).Decodes x y a b s := by
  constructor
  · intro h i j hij ht
    have hexp : exposesDigit r K c x y i j = 1 := by simpa [decodeProtocol] using ht
    obtain ⟨hi, hj⟩ := h i i.isLt j j.isLt hij hexp
    exact ⟨Fin.ext (hi.trans (HD i)), Fin.ext (hj.trans (HD j))⟩
  · intro h i hi j hj hij ht
    let i' : Fin r := ⟨i, hi⟩
    let j' : Fin r := ⟨j, hj⟩
    have hexp : (decodeProtocol r K L A hA c).exposes x y i' j' = true := by
      simpa [decodeProtocol, i', j'] using ht
    obtain ⟨hi', hj'⟩ := h i' j' hij hexp
    exact ⟨(congrArg Fin.val hi').trans (HD i').symm, (congrArg Fin.val hj').trans (HD j').symm⟩

private theorem encode_partial_label {K L : ℕ} (S : Finset (Fin K)) (label : S → Fin L) :
    ∃ t < (L + 1) ^ K,
      (∀ x : Fin K, tableDigit (L + 1) t x < L ↔ x ∈ S) ∧
      (∀ x : S, tableDigit (L + 1) t x = (label x : ℕ)) := by
  classical
  let full (x : Fin K) : Fin (L + 1) :=
    if h : x ∈ S then (label ⟨x, h⟩).castSucc else Fin.last L
  obtain ⟨t, ht, hdigits⟩ := exists_tableCode (Nat.zero_lt_succ L) full
  refine ⟨t, ht, ?_, ?_⟩
  · intro x
    rw [hdigits]
    by_cases h : x ∈ S
    · simp [full, h]
    · simp [full, h]
  · intro x
    rw [hdigits]
    simp [full, x.2]

private theorem card_of_partial_label {K L t : ℕ} {S : Finset (Fin K)}
    (ht : ∀ x : Fin K, tableDigit (L + 1) t x < L ↔ x ∈ S) :
    occupiedCount L t K = S.card := by
  rw [occupiedCount_eq_card]
  congr 1
  ext x
  simp [ht]

theorem rawSound_iff {r q K L A : ℕ} (hA : 0 < A) (c : ProtocolCodes) :
    rawSound r q K L A c ↔ (decodeProtocol r K L A hA c).Sound q := by
  classical
  constructor
  · intro h S hS label hvalid hcompatible
    obtain ⟨t, ht, hmem, hlabel⟩ := encode_partial_label S label
    have hcount := card_of_partial_label hmem
    have hvalid' (x : ℕ) (hx : x < K) (hl : tableDigit (L + 1) t x < L) :
        validDigit L c x (tableDigit (L + 1) t x) = 1 := by
      let x' : S := ⟨⟨x, hx⟩, (hmem ⟨x, hx⟩).mp hl⟩
      have hh := hvalid x'
      have hei := hlabel x'
      change tableDigit (L + 1) t x = (label x' : ℕ) at hei
      rw [hei]
      simpa [decodeProtocol, x'] using hh
    have hcompatible' (x : ℕ) (hx : x < K) (y : ℕ) (hy : y < K)
        (hlx : tableDigit (L + 1) t x < L) (hly : tableDigit (L + 1) t y < L)
        (hne : x ≠ y) :
        compatibleDigit K L c x y (tableDigit (L + 1) t x) (tableDigit (L + 1) t y) = 1 := by
      let x' : S := ⟨⟨x, hx⟩, (hmem ⟨x, hx⟩).mp hlx⟩
      let y' : S := ⟨⟨y, hy⟩, (hmem ⟨y, hy⟩).mp hly⟩
      have hh := hcompatible x' y' (fun he => hne (congrArg (fun z : S => z.val.val) he))
      have hex := hlabel x'
      have hey := hlabel y'
      change tableDigit (L + 1) t x = (label x' : ℕ) at hex
      change tableDigit (L + 1) t y = (label y' : ℕ) at hey
      rw [hex, hey]
      simpa [decodeProtocol, x', y'] using hh
    obtain ⟨s, _, hs⟩ := h t ht (hcount ▸ hS) hvalid' hcompatible'
    let assignment (i : Fin r) : Fin A := ⟨tableDigit A s i, Nat.mod_lt _ hA⟩
    refine ⟨assignment, fun x y hxy => (rawDecodes_iff hA c _ _ _ _ assignment (fun _ => rfl)).mp ?_⟩
    have hne : (x.val : ℕ) ≠ (y.val : ℕ) := fun he => hxy (Subtype.ext (Fin.ext he))
    exact (hlabel x) ▸ (hlabel y) ▸
      hs x x.val.isLt y y.val.isLt ((hmem x).mpr x.2) ((hmem y).mpr y.2) hne
  · intro h t ht hcount hvalid hcompatible
    let S := Finset.univ.filter fun x : Fin K => tableDigit (L + 1) t x < L
    have hmem (x : Fin K) : tableDigit (L + 1) t x < L ↔ x ∈ S := by simp [S]
    let label (x : S) : Fin L := ⟨tableDigit (L + 1) t x, (hmem x).mpr x.2⟩
    have hS : q < S.card := (occupiedCount_eq_card L t K) ▸ hcount
    have hvalid' (x : S) : (decodeProtocol r K L A hA c).valid x (label x) = true := by
      simpa [decodeProtocol, label] using hvalid x x.val.isLt ((hmem x).mpr x.2)
    have hcompat' (x y : S) (hne : x ≠ y) :
        (decodeProtocol r K L A hA c).compatible x y (label x) (label y) = true := by
      simpa [decodeProtocol, label] using hcompatible x x.val.isLt y y.val.isLt
        ((hmem x).mpr x.2) ((hmem y).mpr y.2) (fun he => hne (Subtype.ext (Fin.ext he)))
    obtain ⟨assignment, hassignment⟩ := h S hS label hvalid' hcompat'
    obtain ⟨s, hs, hd⟩ := exists_tableCode hA assignment
    refine ⟨s, hs, ?_⟩
    intro x hx y hy hlx hly hne
    let x' : S := ⟨⟨x, hx⟩, (hmem ⟨x, hx⟩).mp hlx⟩
    let y' : S := ⟨⟨y, hy⟩, (hmem ⟨y, hy⟩).mp hly⟩
    have hxy : x' ≠ y' := by
      intro he
      apply hne
      change x'.val.val = y'.val.val
      rw [he]
    change rawDecodes r K L A c x'.val y'.val (label x') (label y') s
    exact (rawDecodes_iff hA c x'.val y'.val (label x') (label y') assignment hd).mpr
      (hassignment x' y' hxy)

theorem rawCovers_iff {r q K L A : ℕ} (hL : 0 < L) (hA : 0 < A) (c : ProtocolCodes) :
    rawCovers r q K L c ↔ (decodeProtocol r K L A hA c).Covers q := by
  classical
  constructor
  · intro h S hS i j hij
    obtain ⟨t, ht, hmem, _⟩ := encode_partial_label S (fun _ => ⟨0, hL⟩)
    have hcount := card_of_partial_label hmem
    obtain ⟨x, hx, y, hy, hxmem, hymem, hne, hexp⟩ :=
      h t ht (hcount ▸ hS) i i.isLt j j.isLt hij
    exact ⟨⟨x, hx⟩, (hmem _).mp hxmem, ⟨y, hy⟩, (hmem _).mp hymem,
      (fun he => hne (congrArg Fin.val he)), by simpa [decodeProtocol] using hexp⟩
  · intro h t ht hcount i hi j hj hij
    let S := Finset.univ.filter fun x : Fin K => tableDigit (L + 1) t x < L
    have hmem (x : Fin K) : tableDigit (L + 1) t x < L ↔ x ∈ S := by simp [S]
    have hS : q < S.card := (occupiedCount_eq_card L t K) ▸ hcount
    obtain ⟨x, hx, y, hy, hne, hexp⟩ := h S hS ⟨i, hi⟩ ⟨j, hj⟩ hij
    exact ⟨x, x.isLt, y, y.isLt, (hmem _).mpr hx, (hmem _).mpr hy,
      (fun he => hne (Fin.ext he)), by simpa [decodeProtocol] using hexp⟩


/-- The arithmetic completeness verifier is equivalent to protocol completeness. -/
theorem rawComplete_iff {r K L A : ℕ} (hL : 0 < L) (hA : 0 < A) (c : ProtocolCodes) :
    rawComplete r K L A c ↔ (decodeProtocol r K L A hA c).Complete := by
  constructor
  · intro h assignment
    obtain ⟨s, hs, hd⟩ := exists_tableCode hA assignment
    obtain ⟨t, _, hv, hc, hr⟩ := h s hs
    let label (x : Fin K) : Fin L := ⟨tableDigit L t x, Nat.mod_lt _ hL⟩
    refine ⟨label, ?_, ?_, ?_⟩
    · intro x
      simpa [decodeProtocol, label] using hv x x.isLt
    · intro x y hxy
      simpa [decodeProtocol, label] using hc x x.isLt y y.isLt (fun h => hxy (Fin.ext h))
    · intro x y hxy
      exact (rawDecodes_iff hA c x y (label x) (label y) assignment hd).mp
        (hr x x.isLt y y.isLt (fun h => hxy (Fin.ext h)))
  · intro h s _
    let assignment (i : Fin r) : Fin A := ⟨tableDigit A s i, Nat.mod_lt _ hA⟩
    obtain ⟨label, hv, hc, hr⟩ := h assignment
    obtain ⟨t, ht, hd⟩ := exists_tableCode hL label
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · intro x hx
      have he := hd ⟨x, hx⟩
      change tableDigit L t x = (label ⟨x, hx⟩ : ℕ) at he
      simpa [decodeProtocol, he] using hv ⟨x, hx⟩
    · intro x hx y hy hxy
      have hex := hd ⟨x, hx⟩
      have hey := hd ⟨y, hy⟩
      change tableDigit L t x = (label ⟨x, hx⟩ : ℕ) at hex
      change tableDigit L t y = (label ⟨y, hy⟩ : ℕ) at hey
      simpa [decodeProtocol, hex, hey] using
        hc ⟨x, hx⟩ ⟨y, hy⟩ (fun he => hxy (congrArg Fin.val he))
    · intro x hx y hy hxy
      have hex := hd ⟨x, hx⟩
      have hey := hd ⟨y, hy⟩
      change tableDigit L t x = (label ⟨x, hx⟩ : ℕ) at hex
      change tableDigit L t y = (label ⟨y, hy⟩ : ℕ) at hey
      rw [hex, hey]
      exact (rawDecodes_iff hA c ⟨x,hx⟩ ⟨y,hy⟩ _ _ assignment (fun _ => rfl)).mpr
        (hr ⟨x,hx⟩ ⟨y,hy⟩ (fun he => hxy (congrArg Fin.val he)))

private theorem eq_of_binary_dif {a b : ℕ} (ha : a < 2) (hb : b < 2)
    (h : (a == 1) = (b == 1)) : a = b := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> trivial

/-- The concrete arithmetic verifier accepts exactly the certified protocols. -/
theorem rawCertified_iff {r q K L A : ℕ} (hL : 0 < L) (hA : 0 < A) (c : ProtocolCodes) :
    rawCertified r q K L A c ↔ (decodeProtocol r K L A hA c).Certified q := by
  constructor
  · intro ⟨hc, he, hd, hn, hcomplete, hsound, hcovers⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, (rawComplete_iff hL hA c).mp hcomplete,
      (rawSound_iff hA c).mp hsound, (rawCovers_iff hL hA c).mp hcovers⟩
    · intro x y a b
      exact congrArg (· == 1) (hc x x.isLt y y.isLt a a.isLt b b.isLt)
    · intro x y i j
      exact congrArg (· == 1) (he x x.isLt y y.isLt i i.isLt j j.isLt)
    · intro x y a b i
      exact Fin.ext (hd x x.isLt y y.isLt a a.isLt b b.isLt i i.isLt)
    · intro x a b
      change (compatibleDigit K L c x x a b == 1) = false
      rw [hn x x.isLt a a.isLt b b.isLt]
      decide
  · intro h
    refine ⟨?_, ?_, ?_, ?_, (rawComplete_iff hL hA c).mpr h.complete,
      (rawSound_iff hA c).mpr h.sound, (rawCovers_iff hL hA c).mpr h.covers⟩
    · intro x hx y hy a ha b hb
      exact eq_of_binary_dif (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (h.symmetric.1 ⟨x,hx⟩ ⟨y,hy⟩ ⟨a,ha⟩ ⟨b,hb⟩)
    · intro x hx y hy i hi j hj
      exact eq_of_binary_dif (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (h.symmetric.2.1 ⟨x,hx⟩ ⟨y,hy⟩ ⟨i,hi⟩ ⟨j,hj⟩)
    · intro x hx y hy a ha b hb i hi
      exact congrArg Fin.val (h.symmetric.2.2 ⟨x,hx⟩ ⟨y,hy⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨i,hi⟩)
    · intro x hx a ha b hb
      have ht : (compatibleDigit K L c x x a b == 1) = (0 == 1) :=
        h.irreflexive ⟨x,hx⟩ ⟨a,ha⟩ ⟨b,hb⟩
      exact eq_of_binary_dif (Nat.mod_lt _ (by decide)) (by decide) ht

/-- The parameter search ranges over `q`, `A` and the four protocol tables. -/
abbrev SetupCandidate := ℕ × ℕ × ProtocolCodes

/-- The candidate with the given natural code. -/
def setupCandidate (n : ℕ) : SetupCandidate := Denumerable.ofNat _ n

/-- A setup candidate must have the prescribed sizes and pass the arithmetic verifier.
The online reduction handles parameters below two without using the protocol. -/
def setupAccept (R r n : ℕ) : Prop :=
  let (q, A, c) := setupCandidate n
  r < 2 ∨ 2 ≤ q ∧ r ≤ q ∧ 2 ≤ A ∧ rawCertified r q (q ^ R) (A ^ (2 * R + 1)) A c

set_option maxHeartbeats 1500000 in
instance (R r n : ℕ) : Decidable (setupAccept R r n) := by
  let x := setupCandidate n
  let q := x.1
  let A := x.2.1
  let c := x.2.2
  let K := q ^ R
  let L := A ^ (2 * R + 1)
  change Decidable (r < 2 ∨ 2 ≤ q ∧ r ≤ q ∧ 2 ≤ A ∧ rawCertified r q K L A c)
  by_cases hA : 0 < A
  · have hL : 0 < L := Nat.pow_pos hA
    let : Decidable (rawCertified r q K L A c) :=
      decidable_of_iff ((decodeProtocol r K L A hA c).Certified q) (rawCertified_iff hL hA c).symm
    infer_instance
  · exact decidable_of_iff (r < 2) (by omega)

set_option maxHeartbeats 1500000 in
private theorem setupAccept_primrec (R : ℕ) : PrimrecRel (setupAccept R) := by
  let C (a : ℕ × ℕ) : SetupCandidate := setupCandidate a.2
  let q (a : ℕ × ℕ) : ℕ := (C a).1
  let A (a : ℕ × ℕ) : ℕ := (C a).2.1
  have hC : Primrec C := (Primrec.ofNat _).comp Primrec.snd
  have hq : Primrec q := prFst hC
  have hA : Primrec A := prFst (prSnd hC)
  have hc : Primrec (fun a => (C a).2.2) := prSnd (prSnd hC)
  have hK : Primrec (fun a => q a ^ R) := prPow.comp hq (Primrec.const R)
  have hL : Primrec (fun a => A a ^ (2 * R + 1)) := prPow.comp hA (Primrec.const _)
  change PrimrecPred (fun a : ℕ × ℕ => a.1 < 2 ∨ 2 ≤ q a ∧ a.1 ≤ q a ∧ 2 ≤ A a ∧
    rawCertified a.1 (q a) (q a ^ R) (A a ^ (2 * R + 1)) (A a) (C a).2.2)
  exact (Primrec.nat_lt.comp Primrec.fst (Primrec.const 2)).or
    ((Primrec.nat_le.comp (Primrec.const 2) hq).and ((Primrec.nat_le.comp Primrec.fst hq).and
      ((Primrec.nat_le.comp (Primrec.const 2) hA).and (rawCertified_primrec.comp
        (Primrec.fst.pair (hq.pair (hK.pair (hL.pair (hA.pair hc)))))))))

/-- A valid certificate exists for each source parameter. -/
theorem setupAccept_exists (R : ℕ) (hR : 2 ≤ R) (r : ℕ) : ∃ n, setupAccept R r n := by
  by_cases hr : 2 ≤ r
  · let q := reductionFieldOrder r R
    let K := q ^ R
    let A := K ^ r
    let L := A ^ (2 * R + 1)
    obtain ⟨_, _, _, _, horder, hq, _, _, _⟩ := exists_endpoint_system r R hr hR
    have hqr : r ≤ q := by
      change r ≤ reductionFieldOrder r R
      rwa [← horder]
    have hq2 := hr.trans hqr
    have hK2 : 2 ≤ K := by
      change 2 ≤ q ^ R
      exact hq2.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ R by omega))
    have hA2 : 2 ≤ A := by
      change 2 ≤ K ^ r
      exact hK2.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < K) (show 1 ≤ r by omega))
    have hL : 0 < L := Nat.pow_pos (by omega : 0 < A)
    obtain ⟨P, hP⟩ := exists_certified_packedProtocol r R hr hR
    obtain ⟨c, _, _, _, _, heq⟩ := exists_protocolCodes (by omega : 0 < A) P
    refine ⟨Encodable.encode (q, A, c), ?_⟩
    unfold setupAccept setupCandidate
    rw [Denumerable.ofNat_encode]
    exact Or.inr ⟨hq2, hqr, hA2, (rawCertified_iff hL (by omega) c).mpr (by rw [heq]; exact hP)⟩
  · exact ⟨0, by unfold setupAccept; exact Or.inl (by omega)⟩

private theorem computable_find {α : Type*} [Primcodable α] (p : α → ℕ → Prop)
    [DecidableRel p] (hp : PrimrecRel p) (hex : ∀ a, ∃ n, p a n) :
    Computable (fun a => Nat.find (hex a)) := by
  have hf : Computable₂ (fun a n => decide (p a n)) := hp.decide.to_comp
  apply (Partrec.rfind hf.partrec₂).of_eq_tot
  intro a
  apply Nat.mem_rfind.mpr
  refine ⟨?_, fun {m} hm => ?_⟩
  · exact ⟨trivial, decide_eq_true (Nat.find_spec (hex a))⟩
  · exact ⟨trivial, decide_eq_false (Nat.find_min (hex a) hm)⟩

/-- The least natural code of an accepted setup candidate. -/
def protocolIndex (R : ℕ) (hR : 2 ≤ R) (r : ℕ) : ℕ :=
  Nat.find (setupAccept_exists R hR r)

/-- Exhaustive search is total and computable in the source parameter. -/
theorem protocolIndex_computable (R : ℕ) (hR : 2 ≤ R) : Computable (protocolIndex R hR) :=
  computable_find (setupAccept R) (setupAccept_primrec R) (setupAccept_exists R hR)

/-- The first successful verification occurs at the least accepted code. -/
theorem protocolIndex_accepts (R : ℕ) (hR : 2 ≤ R) (r : ℕ) :
    setupAccept R r (protocolIndex R hR r) :=
  Nat.find_spec (setupAccept_exists R hR r)

/-- Every verification strictly before the chosen index rejects. -/
theorem protocolIndex_rejects_before (R : ℕ) (hR : 2 ≤ R) (r n : ℕ)
    (hn : n < protocolIndex R hR r) : ¬ setupAccept R r n :=
  Nat.find_min (setupAccept_exists R hR r) hn

/-- A scan starting at zero makes this many verifier calls, including the successful call. -/
def protocolTrialCount (R : ℕ) (hR : 2 ≤ R) (r : ℕ) : ℕ := protocolIndex R hR r + 1

theorem protocolTrialCount_computable (R : ℕ) (hR : 2 ≤ R) :
    Computable (protocolTrialCount R hR) :=
  Computable.succ.comp (protocolIndex_computable R hR)

theorem protocolTrialCount_le_of_accept (R : ℕ) (hR : 2 ≤ R) (r n : ℕ)
    (hn : setupAccept R r n) : protocolTrialCount R hR r ≤ n + 1 :=
  Nat.succ_le_succ (Nat.find_min' (setupAccept_exists R hR r) hn)

/-- Serialize the header expected by the online machine. -/
def protocolHeader (R : ℕ) (a : SetupCandidate) : List ℕ :=
  let (q, A, c) := a
  [q, q ^ R, A ^ (2 * R + 1), A, c.1, c.2.1, c.2.2.1, c.2.2.2]

private theorem protocolHeader_primrec (R : ℕ) : Primrec (protocolHeader R) := by
  have q : Primrec (fun a : SetupCandidate => a.1) := Primrec.fst
  have A : Primrec (fun a : SetupCandidate => a.2.1) := prFst Primrec.snd
  have c : Primrec (fun a : SetupCandidate => a.2.2) := prSnd Primrec.snd
  change Primrec (fun a : SetupCandidate =>
    [a.1, a.1 ^ R, a.2.1 ^ (2 * R + 1), a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2])
  refine Primrec.list_cons.comp q (Primrec.list_cons.comp (prPow.comp q (Primrec.const _))
    (Primrec.list_cons.comp (prPow.comp A (Primrec.const _)) (Primrec.list_cons.comp A ?_)))
  exact Primrec.list_cons.comp (prFst c) (Primrec.list_cons.comp (prFst (prSnd c))
    (Primrec.list_cons.comp (prFst (prSnd (prSnd c)))
      (Primrec.list_cons.comp (prSnd (prSnd (prSnd c))) (Primrec.const []))))

/-- A deterministic parameter-only stage returning the serialized certificate. -/
def protocolSetup (R : ℕ) (hR : 2 ≤ R) (r : ℕ) : List ℕ :=
  protocolHeader R (setupCandidate (protocolIndex R hR r))

/-- The parameter-only stage is computable in the sense of mathlib's recursion theory. -/
theorem protocolSetup_computable (R : ℕ) (hR : 2 ≤ R) : Computable (protocolSetup R hR) :=
  (protocolHeader_primrec R).to_comp.comp
    ((Primrec.ofNat SetupCandidate).to_comp.comp (protocolIndex_computable R hR))

/-- In a nontrivial instance the header has the stated dimensions and its decoded
protocol satisfies the finite certificate. -/
theorem protocolSetup_spec (R : ℕ) (hR : 2 ≤ R) (r : ℕ) (hr : 2 ≤ r) :
    ∃ (q K L A : ℕ) (c : ProtocolCodes) (hA : 0 < A),
      protocolSetup R hR r = [q, K, L, A, c.1, c.2.1, c.2.2.1, c.2.2.2] ∧
      2 ≤ q ∧ r ≤ q ∧ 2 ≤ A ∧ K = q ^ R ∧ L = A ^ (2 * R + 1) ∧
        (decodeProtocol r K L A hA c).Certified q := by
  let n := protocolIndex R hR r
  have hn : setupAccept R r n := Nat.find_spec (setupAccept_exists R hR r)
  rcases hC : setupCandidate n with ⟨q, A, c⟩
  rw [setupAccept, hC] at hn
  obtain ⟨hq, hqr, hA, hc⟩ := hn.resolve_left (by omega)
  let K := q ^ R
  let L := A ^ (2 * R + 1)
  have hL : 0 < L := Nat.pow_pos (by omega : 0 < A)
  refine ⟨q, K, L, A, c, by omega, ?_, hq, hqr, hA, rfl, rfl,
    (rawCertified_iff hL (by omega) c).mp hc⟩
  change protocolHeader R (setupCandidate n) = _
  rw [hC]
  rfl

end SubspaceClique
