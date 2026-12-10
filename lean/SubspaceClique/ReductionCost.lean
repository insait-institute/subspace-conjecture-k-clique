module

public import SubspaceClique.ReductionProgram
public import SubspaceClique.ProtocolEncoding
public import SubspaceClique.CellCorrect

/-! Bounds on the work of the digit selection and matrix-cell computations. -/

@[expose] public section

namespace SubspaceClique.ReductionProgram

open Complexity

/-- All intermediate values in the width-selection loop are bounded by the chosen
alphabet capacity and the size of the input. -/
theorem chooseDigits_bounded (s : RamState) {B A : ℕ} (hA : 1 < A)
    (hsetup : s.setup[3]?.getD 0 = A) (hB : 6 ≤ B)
    (hlen : s.input.2.length ≤ B) (hr : s.input.1 ≤ B)
    (hn : s.registers 0 ≤ B) (hcopy : s.input.1 * s.registers 0 ≤ B)
    (ha : A ≤ B)
    (hd : extensionExponent (q := A) (r := 1) 1 (s.input.1 * s.registers 0) hA Nat.one_pos + 1 ≤ B)
    (hpow : A ^ extensionExponent (q := A) (r := 1) 1 (s.input.1 * s.registers 0)
      hA Nat.one_pos ≤ B) :
    chooseDigits.ValuesBounded B s := by
  let d := extensionExponent (q := A) (r := 1) 1 (s.input.1 * s.registers 0) hA Nat.one_pos
  have hc (t : RamState) (hi : t.input = s.input) (ho : t.registers 0 = s.registers 0) :
      copiedOrder.ValuesBounded B t := by
    exact RamExpr.bound_binary
      (RamExpr.bound_parameter (hi.symm ▸ hr) (hi.symm ▸ hlen))
      (RamExpr.bound_load_lit (by omega) (ho.symm ▸ hn) (hi.symm ▸ hlen))
      (by simpa [RamBinOp.eval, order, get, RamExpr.eval, hi, ho] using hcopy)
  apply RamExpr.bound_fold (hc s rfl rfl) (RamExpr.bound_lit (by omega) hlen)
  intro i hi
  change chooseDigitsStep.ValuesBounded B ((s.write 4 i).write 5
    (RamExpr.foldValue s 4 5 one chooseDigitsStep i))
  rw [chooseDigits_prefix s hA hsetup]
  let a := min (1 + i) d
  let t := (s.write 4 i).write 5 a
  have hacc : (get 5).ValuesBounded B t := by
    apply RamExpr.bound_load_lit (s := t) (index := 5) (by omega) _ (show t.input.2.length ≤ B from hlen)
    have := min_le_right (1 + i) d
    simpa [t, RamState.write] using (show a ≤ B by omega)
  have he : alphabet.ValuesBounded B t :=
    RamExpr.bound_setup_lit (s := t) (index := 3) (by omega) (by simpa [t, RamState.write, hsetup] using ha) (show t.input.2.length ≤ B from hlen)
  have hc' : copiedOrder.ValuesBounded B t := hc t rfl (by simp [t, RamState.write])
  have hval : (alphabet.eval t).1 = A := by
    simp [alphabet, entry, t, RamExpr.eval, RamState.write, hsetup]
  have haccval : ((get 5).eval t).1 = a := by
    simp [get, t, RamExpr.eval, RamState.write]
  apply RamExpr.bound_branch
  · apply RamExpr.bound_test (by omega) _ hc' (by simp)
    exact RamExpr.bound_binary he hacc (by
      rw [RamBinOp.eval, hval, haccval]
      exact (Nat.pow_le_pow_right (by omega) (min_le_right _ _)).trans hpow)
  · exact RamExpr.bound_binary hacc (RamExpr.bound_lit (by omega) (show t.input.2.length ≤ B from hlen)) (by
      rw [RamBinOp.eval, haccval]
      simp only [one, RamExpr.eval]
      have := min_le_right (1 + i) d
      omega)
  · exact hacc


local infixl:65 " +ᵉ " => RamExpr.binary RamBinOp.add
local infixl:70 " *ᵉ " => RamExpr.binary RamBinOp.mul
local infixl:70 " /ᵉ " => RamExpr.binary RamBinOp.div
local infixl:70 " %ᵉ " => RamExpr.binary RamBinOp.mod
local infixr:80 " ^ᵉ " => RamExpr.binary RamBinOp.pow

private theorem value_digit (s : RamState) (base code index : RamExpr) :
    ((digit base code index).eval s).1 =
      tableDigit (base.eval s).1 (code.eval s).1 (index.eval s).1 := by
  simp [digit, RamExpr.eval, RamBinOp.eval, tableDigit]

private theorem bounded_digit {B : ℕ} {s : RamState} {base code index : RamExpr}
    (hb : base.ValuesBounded B s) (hc : code.ValuesBounded B s) (hi : index.ValuesBounded B s)
    (hp : (base.eval s).1 ^ (index.eval s).1 ≤ B) :
    (digit base code index).ValuesBounded B s := by
  have hpow := RamExpr.bound_binary (op := .pow) hb hi hp
  have hdiv := RamExpr.bound_binary (op := .div) hc hpow
    ((Nat.div_le_self _ _).trans hc.value_le)
  exact RamExpr.bound_binary (op := .mod) hdiv hb
    ((Nat.mod_le _ _).trans hdiv.value_le)

private theorem bounded_append {B k a : ℕ} {s : RamState} {e radix digitExpr : RamExpr}
    (he : e.ValuesBounded B s) (hr : radix.ValuesBounded B s)
    (hd : digitExpr.ValuesBounded B s) (hra : (radix.eval s).1 = a)
    (he' : (e.eval s).1 < k) (hd' : (digitExpr.eval s).1 < a) (hmax : k * a ≤ B) :
    (e *ᵉ radix +ᵉ digitExpr).ValuesBounded B s ∧
      ((e *ᵉ radix +ᵉ digitExpr).eval s).1 < k * a := by
  have prod : (e.eval s).1 * a ≤ k * a := Nat.mul_le_mul_right _ he'.le
  have hh : (e.eval s).1 * a + (digitExpr.eval s).1 < k * a := by
    calc
      _ < (e.eval s).1 * a + a := Nat.add_lt_add_left hd' _
      _ = ((e.eval s).1 + 1) * a := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ he'
  refine ⟨RamExpr.bound_binary (RamExpr.bound_binary he hr ?_) hd ?_, ?_⟩
  · simpa only [RamBinOp.eval, hra] using prod.trans hmax
  · simpa only [RamExpr.eval, RamBinOp.eval, hra] using hh.le.trans hmax
  · simpa only [RamExpr.eval, RamBinOp.eval, hra] using hh

/-- An upper bound for the part of a table index determined by the parameters. -/
def tableIndexCap (r K L A : ℕ) : ℕ := (r + K + L + A + 2)^6

/-- A parameter-only operand bound, including the coded tables and their radix powers. -/
def tableOperandCap (r K L A : ℕ) (codes : ProtocolCodes) : ℕ :=
  30 + r + K + L + A + codes.1 + codes.2.1 + codes.2.2.1 + codes.2.2.2 +
    tableIndexCap r K L A + (A+2) ^ tableIndexCap r K L A

/-- All input-dependent register values fit in this envelope during matrix generation. -/
def cellOperandCap (r K L A n d N wordLength : ℕ) (codes : ProtocolCodes) : ℕ :=
  tableOperandCap r K L A codes + n + 1 + n*n + d + N*N + N + L^d + A^d + wordLength

private theorem table_ranges (r K L A : ℕ) :
    K*K ≤ tableIndexCap r K L A ∧ K*L ≤ tableIndexCap r K L A ∧
    K*K*L ≤ tableIndexCap r K L A ∧ K*K*L*L ≤ tableIndexCap r K L A ∧
    K*K*r ≤ tableIndexCap r K L A ∧ K*K*r*r ≤ tableIndexCap r K L A ∧
    K*K*L*L*r ≤ tableIndexCap r K L A := by
  let t := r + K + L + A + 2
  have ht : 1 ≤ t := by omega
  have hr : r ≤ t := by omega
  have hK : K ≤ t := by omega
  have hL : L ≤ t := by omega
  have h2 : K*K ≤ t*t := Nat.mul_le_mul hK hK
  have hKL : K*L ≤ t*t := Nat.mul_le_mul hK hL
  have h3 : K*K*L ≤ t*t*t := Nat.mul_le_mul h2 hL
  have h4 : K*K*L*L ≤ t*t*t*t := Nat.mul_le_mul h3 hL
  have h3r : K*K*r ≤ t*t*t := Nat.mul_le_mul h2 hr
  have h4r : K*K*r*r ≤ t*t*t*t := Nat.mul_le_mul h3r hr
  have h5 : K*K*L*L*r ≤ t*t*t*t*t := Nat.mul_le_mul h4 hr
  change _ ≤ t^6 ∧ _ ≤ t^6 ∧ _ ≤ t^6 ∧ _ ≤ t^6 ∧ _ ≤ t^6 ∧ _ ≤ t^6 ∧ _ ≤ t^6
  have hp (i : ℕ) (hi : i ≤ 6) : t^i ≤ t^6 := Nat.pow_le_pow_right (by omega) hi
  exact ⟨h2.trans (by simpa [pow_succ] using hp 2 (by decide)),
    hKL.trans (by simpa [pow_succ] using hp 2 (by decide)),
    h3.trans (by simpa [pow_succ] using hp 3 (by decide)),
    h4.trans (by simpa [pow_succ] using hp 4 (by decide)),
    h3r.trans (by simpa [pow_succ] using hp 3 (by decide)),
    h4r.trans (by simpa [pow_succ] using hp 4 (by decide)),
    h5.trans (by simpa [pow_succ] using hp 5 (by decide))⟩

structure CellLocals (s : RamState) (r K L A n d N : ℕ) (q : ℕ)
    (codes : ProtocolCodes) : Prop where
  parameter : s.input.1 = r
  setup : s.setup = [q,K,L,A,codes.1,codes.2.1,codes.2.2.1,codes.2.2.2]
  order : s.registers 0 = n
  digits : s.registers 1 = d
  leftSite : s.registers 7 < K
  rightSite : s.registers 8 < K
  leftLabels : s.registers 9 < L^d
  rightLabels : s.registers 10 < L^d

theorem CellLocals.write {s : RamState} {r K L A n d N q : ℕ} {codes : ProtocolCodes}
    (h : CellLocals s r K L A n d N q codes) {slot val : ℕ} (hslot : 10 < slot) :
    CellLocals (s.write slot val) r K L A n d N q codes := by
  have hh (i : ℕ) (hi : i ≤ 10) : (s.write slot val).registers i = s.registers i := by
    have hne : i ≠ slot := by omega
    simp [RamState.write, Function.update_of_ne hne]
  refine ⟨h.parameter, h.setup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh 0 (by decide)]; exact h.order
  · rw [hh 1 (by decide)]; exact h.digits
  · rw [hh 7 (by decide)]; exact h.leftSite
  · rw [hh 8 (by decide)]; exact h.rightSite
  · rw [hh 9 (by decide)]; exact h.leftLabels
  · rw [hh 10 (by decide)]; exact h.rightLabels

section Cell

variable {s : RamState} {r K L A n d N q B : ℕ} {codes : ProtocolCodes}

abbrev capOK (s : RamState) (r K L A n d N B : ℕ) (codes : ProtocolCodes) :=
  cellOperandCap r K L A n d N s.input.2.length codes ≤ B

theorem cap_input (h : capOK s r K L A n d N B codes) : s.input.2.length ≤ B := by
  unfold capOK cellOperandCap at h
  omega

theorem cap_small (h : capOK s r K L A n d N B codes) : 30 ≤ B ∧ r ≤ B ∧
    K ≤ B ∧ L ≤ B ∧ A ≤ B ∧ n + 1 + n*n ≤ B ∧ d ≤ B ∧ L^d ≤ B ∧ A^d ≤ B := by
  unfold capOK cellOperandCap tableOperandCap at h
  omega

theorem cap_table (h : capOK s r K L A n d N B codes) :
    tableIndexCap r K L A ≤ B ∧ (A+2) ^ tableIndexCap r K L A ≤ B ∧
      codes.1 ≤ B ∧ codes.2.1 ≤ B ∧ codes.2.2.1 ≤ B ∧ codes.2.2.2 ≤ B := by
  unfold capOK cellOperandCap tableOperandCap at h
  omega

private theorem bound_table_digit (hcap : capOK s r K L A n d N B codes)
    {base code index : RamExpr} (hb : base.ValuesBounded B s) (hc : code.ValuesBounded B s)
    (hi : index.ValuesBounded B s) (hbase : (base.eval s).1 ≤ A+2)
    (hindex : (index.eval s).1 ≤ tableIndexCap r K L A) :
    (digit base code index).ValuesBounded B s :=
  bounded_digit hb hc hi <| ((Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (by omega) hindex)).trans (cap_table hcap).2.1

private theorem locals_parameter (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) : RamExpr.parameter.ValuesBounded B s :=
  RamExpr.bound_parameter (h.parameter.symm ▸ (cap_small hb).2.1) (cap_input hb)

private theorem locals_labelBase (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) : labelBase.ValuesBounded B s :=
  RamExpr.bound_setup_lit (by have := (cap_small hb).1; omega)
    (by simpa [h.setup] using (cap_small hb).2.2.2.1) (cap_input hb)

private theorem locals_alphabet (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) : alphabet.ValuesBounded B s :=
  RamExpr.bound_setup_lit (by have := (cap_small hb).1; omega)
    (by simpa [h.setup] using (cap_small hb).2.2.2.2.1) (cap_input hb)

private theorem locals_siteCount (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) : siteCount.ValuesBounded B s :=
  RamExpr.bound_setup_lit (by have := (cap_small hb).1; omega)
    (by simpa [h.setup] using (cap_small hb).2.2.1) (cap_input hb)

private theorem locals_digits (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) : digits.ValuesBounded B s :=
  RamExpr.bound_load_lit (by have := (cap_small hb).1; omega)
    (h.digits.symm ▸ (cap_small hb).2.2.2.2.2.2.1) (cap_input hb)

private theorem locals_order (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) : order.ValuesBounded B s :=
  RamExpr.bound_load_lit (by omega)
    (h.order.symm ▸ (show n ≤ B by have := (cap_small hb).2.2.2.2.2.1; omega)) (cap_input hb)

private theorem locals_sites (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) :
    leftSite.ValuesBounded B s ∧ rightSite.ValuesBounded B s := by
  have hK := (cap_small hb).2.2.1
  have h30 := (cap_small hb).1
  exact ⟨RamExpr.bound_load_lit (by omega) (h.leftSite.le.trans hK) (cap_input hb),
    RamExpr.bound_load_lit (by omega) (h.rightSite.le.trans hK) (cap_input hb)⟩

private theorem locals_labelWord (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) :
    leftLabels.ValuesBounded B s ∧ rightLabels.ValuesBounded B s := by
  have hL := (cap_small hb).2.2.2.2.2.2.2.1
  have h30 := (cap_small hb).1
  exact ⟨RamExpr.bound_load_lit (by omega) (h.leftLabels.le.trans hL) (cap_input hb),
    RamExpr.bound_load_lit (by omega) (h.rightLabels.le.trans hL) (cap_input hb)⟩

private theorem locals_labels (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) {i : RamExpr} (hi : i.ValuesBounded B s)
    (hil : (i.eval s).1 < d) (hL : 0 < L) :
    (leftLabel i).ValuesBounded B s ∧ (rightLabel i).ValuesBounded B s ∧
      ((leftLabel i).eval s).1 < L ∧ ((rightLabel i).eval s).1 < L := by
  have hal : (labelBase.eval s).1 = L := by simp [labelBase, entry, RamExpr.eval, h.setup]
  have hpow : (labelBase.eval s).1 ^ (i.eval s).1 ≤ B := by
    rw [hal]
    exact (Nat.pow_le_pow_right hL hil.le).trans (cap_small hb).2.2.2.2.2.2.2.1
  obtain ⟨hl, hr⟩ := locals_labelWord h hb
  refine ⟨bounded_digit (locals_labelBase h hb) hl hi hpow,
    bounded_digit (locals_labelBase h hb) hr hi hpow, ?_, ?_⟩
  · rw [leftLabel, value_digit, hal]
    exact Nat.mod_lt _ hL
  · rw [rightLabel, value_digit, hal]
    exact Nat.mod_lt _ hL

private theorem locals_sitePair (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) :
    sitePair.ValuesBounded B s ∧ (sitePair.eval s).1 < K*K := by
  obtain ⟨hl, hr⟩ := locals_sites h hb
  apply bounded_append hl (locals_siteCount h hb) hr
  · simp [siteCount, entry, RamExpr.eval, h.setup]
  · simpa [leftSite, get, RamExpr.eval] using h.leftSite
  · simpa [rightSite, get, RamExpr.eval] using h.rightSite
  · exact (table_ranges r K L A).1.trans (cap_table hb).1

private theorem locals_labelPair (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) {i : RamExpr} (hi : i.ValuesBounded B s)
    (hil : (i.eval s).1 < d) (hL : 0 < L) :
    (labelPair i).ValuesBounded B s ∧ ((labelPair i).eval s).1 < K*K*L*L := by
  have he : (labelBase.eval s).1 = L := by simp [labelBase, entry, RamExpr.eval, h.setup]
  obtain ⟨hl, hr, hla, hra⟩ := locals_labels h hb hi hil hL
  obtain ⟨hpair, hpairVal⟩ := locals_sitePair h hb
  obtain ⟨hfront, hfrontVal⟩ := bounded_append hpair (locals_labelBase h hb) hl he
    hpairVal hla ((table_ranges r K L A).2.2.1.trans (cap_table hb).1)
  exact bounded_append hfront (locals_labelBase h hb) hr he hfrontVal hra
    ((table_ranges r K L A).2.2.2.1.trans (cap_table hb).1)


private theorem local_checkComponent (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) {i : RamExpr} (hi : i.ValuesBounded B s)
    (hil : (i.eval s).1 < d) (hL : 0 < L) :
    (checkComponent i).ValuesBounded B s := by
  have hsmall := (cap_small hb).1
  have he : (labelBase.eval s).1 = L := by simp [labelBase, entry, RamExpr.eval, h.setup]
  have htwo : (.lit 2 : RamExpr).ValuesBounded B s := RamExpr.bound_lit (by omega) (cap_input hb)
  have hc : validTable.ValuesBounded B s := RamExpr.bound_setup_lit (by omega)
    (by simpa [h.setup] using (cap_table hb).2.2.1) (cap_input hb)
  have hcomp : compatibilityTable.ValuesBounded B s := RamExpr.bound_setup_lit (by omega)
    (by simpa [h.setup] using (cap_table hb).2.2.2.1) (cap_input hb)
  obtain ⟨hl, hr, hla, hra⟩ := locals_labels h hb hi hil hL
  obtain ⟨hsl, hsr⟩ := locals_sites h hb
  have hK := (table_ranges r K L A).2.1
  have hleft := bounded_append hsl (locals_labelBase h hb) hl he
    (show (leftSite.eval s).1 < K from by simpa [leftSite, get, RamExpr.eval] using h.leftSite)
    hla (hK.trans (cap_table hb).1)
  have hright := bounded_append hsr (locals_labelBase h hb) hr he
    (show (rightSite.eval s).1 < K from by simpa [rightSite, get, RamExpr.eval] using h.rightSite)
    hra (hK.trans (cap_table hb).1)
  obtain ⟨hpair, hpairVal⟩ := locals_labelPair h hb hi hil hL
  apply RamExpr.bound_test (by omega) _ _ (by simp)
  · exact bound_table_digit hb htwo hc hleft.1 (by simp [RamExpr.eval]) (hleft.2.le.trans hK)
  · apply RamExpr.bound_test (by omega) _ _ (by simp)
    · exact bound_table_digit hb htwo hc hright.1 (by simp [RamExpr.eval]) (hright.2.le.trans hK)
    · exact bound_table_digit hb htwo hcomp hpair (by simp [RamExpr.eval])
        (hpairVal.le.trans (table_ranges r K L A).2.2.2.1)

theorem local_checkComponents (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) (hL : 0 < L) :
    checkComponents.ValuesBounded B s := by
  have hsmall := (cap_small hb).1
  apply RamExpr.bound_andFold (by omega) (cap_input hb) (by omega) (locals_digits h hb)
  intro i hi a ha
  have hid : i < d := by simpa [digits, get, RamExpr.eval, h.digits] using hi
  let t := (s.write 11 i).write 12 a
  have ht := (h.write (slot := 11) (val := i) (by decide)).write
    (slot := 12) (val := a) (by decide)
  have hbt : capOK t r K L A n d N B codes := hb
  apply local_checkComponent ht hbt _ _ hL
  · apply RamExpr.bound_load_lit (by omega) _ (cap_input hbt)
    simpa [t, RamState.write] using hid.le.trans (cap_small hb).2.2.2.2.2.2.1
  · simpa [get, RamExpr.eval, t, RamState.write] using hid

private theorem local_decodedSymbol (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) {i color : RamExpr} (hi : i.ValuesBounded B s)
    (hil : (i.eval s).1 < d) (hc : color.ValuesBounded B s) (hcr : (color.eval s).1 < r)
    (hL : 0 < L) (hA : 0 < A) :
    (digit alphabet decoderTable (labelPair i *ᵉ .parameter +ᵉ color)).ValuesBounded B s ∧
      ((digit alphabet decoderTable (labelPair i *ᵉ .parameter +ᵉ color)).eval s).1 < A := by
  have hsmall := (cap_small hb).1
  obtain ⟨hlabel, hlabelVal⟩ := locals_labelPair h hb hi hil hL
  have hcap := (table_ranges r K L A).2.2.2.2.2.2
  obtain ⟨hidx, hidxVal⟩ := bounded_append hlabel (locals_parameter h hb) hc
    (by simp [RamExpr.eval, h.parameter]) hlabelVal hcr (hcap.trans (cap_table hb).1)
  have hal : (alphabet.eval s).1 = A := by simp [alphabet, entry, RamExpr.eval, h.setup]
  have hdecoder : decoderTable.ValuesBounded B s := RamExpr.bound_setup_lit (by omega)
    (by simpa [h.setup] using (cap_table hb).2.2.2.2.2) (cap_input hb)
  exact ⟨bound_table_digit hb (locals_alphabet h hb) hdecoder hidx (by rw [hal]; omega)
      (hidxVal.le.trans hcap), by rw [value_digit, hal]; exact Nat.mod_lt _ hA⟩



private theorem local_decodeColor (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes)
    {c : ℕ} (hcs : c = 17 ∨ c = 19) (hcr : s.registers c < r) (hL : 0 < L) (hA : 0 < A) :
    (decodeColor (get c)).ValuesBounded B s := by
  have hsmall := (cap_small hb).1
  apply RamExpr.bound_fold (locals_digits h hb) (RamExpr.bound_lit (Nat.zero_le B) (cap_input hb))
  intro i hi
  have hid : i < d := by simpa [digits, get, RamExpr.eval, h.digits] using hi
  let a := RamExpr.foldValue s 13 14 zero (decodeColorBody (get c)) i
  change (decodeColorBody (get c)).ValuesBounded B ((s.write 13 i).write 14 a)
  let t := (s.write 13 i).write 14 a
  have hcap : capOK t r K L A n d N B codes := hb
  have hloc := (h.write (slot := 13) (val := i) (by decide)).write
    (slot := 14) (val := a) (by decide)
  have heA : s.setup[3]?.getD 0 = A := by simp [h.setup]
  have ha : a < A^i := decodeColor_prefix_lt s (get c) i hA heA
  have hAipow : A^i ≤ B :=
    (Nat.pow_le_pow_right hA hid.le).trans (cap_small hb).2.2.2.2.2.2.2.2
  have hAiSucc : A^(i+1) ≤ B :=
    (Nat.pow_le_pow_right hA hid).trans (cap_small hb).2.2.2.2.2.2.2.2
  have hreg13 : t.registers 13 = i := by simp [t, RamState.write]
  have hreg14 : t.registers 14 = a := by simp [t, RamState.write]
  have hregC : t.registers c = s.registers c := by
    rcases hcs with rfl | rfl <;> simp [t, RamState.write]
  have hcolor : (get c).ValuesBounded B t := RamExpr.bound_load_lit
    (by rcases hcs with rfl | rfl <;> omega)
    (hregC.symm ▸ hcr.le.trans (cap_small hb).2.1) (cap_input hcap)
  have hindex : (get 13).ValuesBounded B t := RamExpr.bound_load_lit (by omega)
    (hreg13.symm ▸ hid.le.trans (cap_small hb).2.2.2.2.2.2.1) (cap_input hcap)
  have hacc : (get 14).ValuesBounded B t := RamExpr.bound_load_lit (by omega)
    (hreg14.symm ▸ ha.le.trans hAipow) (cap_input hcap)
  let symbol := digit alphabet decoderTable (labelPair (get 13) *ᵉ .parameter +ᵉ get c)
  obtain ⟨hsym, hsymVal⟩ := local_decodedSymbol hloc hcap hindex
    (by simpa [get, RamExpr.eval, hreg13] using hid) hcolor
    (by change t.registers c < r; rwa [hregC]) hL hA
  have hal : (alphabet.eval t).1 = A := heA
  have hpow : (alphabet ^ᵉ get 13).ValuesBounded B t :=
    RamExpr.bound_binary (op := .pow) (locals_alphabet hloc hcap) hindex
      (by simpa [RamBinOp.eval, get, RamExpr.eval, hal, hreg13] using hAipow)
  have hlarge : a + (symbol.eval t).1 * A^i < A^(i+1) := by
    calc
      _ < A^i + (symbol.eval t).1 * A^i := Nat.add_lt_add_right ha _
      _ = ((symbol.eval t).1 + 1) * A^i := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ A * A^i := Nat.mul_le_mul_right _ hsymVal
      _ = _ := by rw [pow_succ']
  apply RamExpr.bound_binary (op := .add) hacc
    (RamExpr.bound_binary (op := .mul) hsym hpow ?_)
  · change t.registers 14 + (symbol.eval t).1 * ((alphabet.eval t).1 ^ t.registers 13) ≤ B
    rw [hreg14, hal, hreg13]
    exact hlarge.le.trans hAiSucc
  · have hm := Nat.le_trans (Nat.le_add_left ((symbol.eval t).1 * A^i) a)
      (hlarge.le.trans hAiSucc)
    change (symbol.eval t).1 * ((alphabet.eval t).1 ^ t.registers 13) ≤ B
    rw [hal, hreg13]
    exact hm

private theorem local_checkInputEdge (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) (h17 : s.registers 17 < r)
    (h19 : s.registers 19 < r) (hn : 0 < n) (hL : 0 < L) (hA : 0 < A) :
    (checkInputEdge (get 17) (get 19)).ValuesBounded B s := by
  have hsmall := (cap_small hb).1
  have hd17 := local_decodeColor h hb (Or.inl (rfl : 17 = 17)) h17 hL hA
  apply RamExpr.bound_letValue hd17
  let u := ((decodeColor (get 17)).eval s).1
  let t := s.write 15 u
  have he : t.registers 19 < r := by simpa [t, RamState.write] using h19
  have ht := h.write (slot := 15) (val := u) (by decide)
  have hct : capOK t r K L A n d N B codes := hb
  have hd19 := local_decodeColor ht hct (Or.inr (rfl : 19 = 19)) he hL hA
  apply RamExpr.bound_letValue hd19
  let v := ((decodeColor (get 19)).eval t).1
  let w := t.write 16 v
  have hcw : capOK w r K L A n d N B codes := hb
  have hw := ht.write (slot := 16) (val := v) (by decide)
  have hu : (get 15).ValuesBounded B w := RamExpr.bound_load_lit (by omega)
    (by simpa [w, t, RamState.write] using hd17.value_le) (cap_input hcw)
  have hv : (get 16).ValuesBounded B w := RamExpr.bound_load_lit (by omega)
    (by change v ≤ B; exact hd19.value_le) (cap_input hcw)
  have hi : (get 17).ValuesBounded B w := RamExpr.bound_load_lit (by omega)
    (by simpa [w, t, RamState.write] using h17.le.trans (cap_small hb).2.1) (cap_input hcw)
  have hj : (get 19).ValuesBounded B w := RamExpr.bound_load_lit (by omega)
    (by simpa [w, t, RamState.write] using h19.le.trans (cap_small hb).2.1) (cap_input hcw)
  have ho := locals_order hw hcw
  have hon : (order.eval w).1 = n := hw.order
  have huMod : (get 15 %ᵉ order).ValuesBounded B w :=
    RamExpr.bound_binary (op := .mod) hu ho ((Nat.mod_le _ _).trans hu.value_le)
  have hvMod : (get 16 %ᵉ order).ValuesBounded B w :=
    RamExpr.bound_binary (op := .mod) hv ho ((Nat.mod_le _ _).trans hv.value_le)
  have hu_lt : ((get 15 %ᵉ order).eval w).1 < n := by
    simpa only [RamExpr.eval, RamBinOp.eval, hon] using Nat.mod_lt ((get 15).eval w).1 hn
  have hv_lt : ((get 16 %ᵉ order).eval w).1 < n := by
    simpa only [RamExpr.eval, RamBinOp.eval, hon] using Nat.mod_lt ((get 16).eval w).1 hn
  have hnm : n + 1 + n*n ≤ B := (cap_small hb).2.2.2.2.2.1
  have hmul := Nat.mul_le_mul_left n hu_lt.le
  have hadd : ((get 16 %ᵉ order).eval w).1 + n * ((get 15 %ᵉ order).eval w).1 ≤ n*n := by
    calc
      _ ≤ n + n * (((get 15 %ᵉ order).eval w).1) := Nat.add_le_add_right hv_lt.le _
      _ = n * (((get 15 %ᵉ order).eval w).1 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hu_lt
  change (RamExpr.binary .and (RamExpr.binary .eq (get 15 /ᵉ order) (get 17))
    (RamExpr.binary .and (RamExpr.binary .eq (get 16 /ᵉ order) (get 19))
      (.inputBit (order +ᵉ one +ᵉ ((get 16 %ᵉ order) +ᵉ (order *ᵉ (get 15 %ᵉ order))))))).ValuesBounded B w
  apply RamExpr.bound_test (by omega) _ _ (by simp)
  · exact RamExpr.bound_test (by omega)
      (RamExpr.bound_binary (op := .div) hu ho ((Nat.div_le_self _ _).trans hu.value_le)) hi (by simp)
  · apply RamExpr.bound_test (by omega) _ _ (by simp)
    · exact RamExpr.bound_test (by omega)
        (RamExpr.bound_binary (op := .div) hv ho ((Nat.div_le_self _ _).trans hv.value_le)) hj (by simp)
    · apply RamExpr.bound_inputBit (by omega)
      apply RamExpr.bound_binary (op := .add)
      · exact RamExpr.bound_binary (op := .add) ho (RamExpr.bound_lit (by omega) (cap_input hcw))
          (by change (order.eval w).1 + 1 ≤ B; rw [hon]; omega)
      · apply RamExpr.bound_binary (op := .add) hvMod
        · exact RamExpr.bound_binary (op := .mul) ho huMod (by
            simp only [RamBinOp.eval, hon]
            exact hmul.trans (show n*n ≤ B by omega))
        · simpa only [RamBinOp.eval, RamExpr.eval, hon] using hadd.trans (show n*n ≤ B by omega)
      · change (order.eval w).1 + 1 + (((get 16 %ᵉ order).eval w).1 +
            (order.eval w).1 * ((get 15 %ᵉ order).eval w).1) ≤ B
        rw [hon]
        omega



private theorem local_checkPair (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes)
    (h17 : s.registers 17 < r) (h19 : s.registers 19 < r) (hn : 0 < n) (hL : 0 < L)
    (hA : 0 < A) : (checkColorPair (get 17) (get 19)).ValuesBounded B s := by
  have hsmall := (cap_small hb).1
  have hi : (get 17).ValuesBounded B s := RamExpr.bound_load_lit (by omega)
    (h17.le.trans (cap_small hb).2.1) (cap_input hb)
  have hj : (get 19).ValuesBounded B s := RamExpr.bound_load_lit (by omega)
    (h19.le.trans (cap_small hb).2.1) (cap_input hb)
  have hpar := locals_parameter h hb
  have harg : (RamExpr.parameter.eval s).1 = r := h.parameter
  obtain ⟨hp, hpval⟩ := locals_sitePair h hb
  obtain ⟨hmid, hmidval⟩ := bounded_append hp hpar hi harg hpval h17
    ((table_ranges r K L A).2.2.2.2.1.trans (cap_table hb).1)
  have hcap := (table_ranges r K L A).2.2.2.2.2.1
  obtain ⟨hidx, hidxval⟩ := bounded_append hmid hpar hj harg hmidval h19
    (hcap.trans (cap_table hb).1)
  have htwo : (.lit 2 : RamExpr).ValuesBounded B s := RamExpr.bound_lit (by omega) (cap_input hb)
  have htable : exposureTable.ValuesBounded B s := RamExpr.bound_setup_lit (by omega)
    (by simpa [h.setup] using (cap_table hb).2.2.2.2.1) (cap_input hb)
  apply RamExpr.bound_branch _ (local_checkInputEdge h hb h17 h19 hn hL hA)
    (RamExpr.bound_lit (by omega) (cap_input hb))
  exact RamExpr.bound_test (by omega) (RamExpr.bound_test (by omega) hi hj (by simp))
    (bound_table_digit hb htwo htable hidx (by simp [RamExpr.eval]) (hidxval.le.trans hcap))
    (by simp)

/-- The nested color checks are bounded on every reachable local cell state. -/
theorem local_checkAllColorPairs (h : CellLocals s r K L A n d N q codes)
    (hb : capOK s r K L A n d N B codes) (hn : 0 < n) (hL : 0 < L) (hA : 0 < A) :
    checkAllColorPairs.ValuesBounded B s := by
  have hsmall := (cap_small hb).1
  apply RamExpr.bound_andFold (by omega) (cap_input hb) (by omega) (locals_parameter h hb)
  intro i hi a ha
  have hir : i < r := by simpa [RamExpr.eval, h.parameter] using hi
  let t := (s.write 17 i).write 18 a
  have ht := (h.write (slot := 17) (val := i) (by decide)).write
    (slot := 18) (val := a) (by decide)
  have hbt : capOK t r K L A n d N B codes := hb
  apply RamExpr.bound_andFold (by omega) (cap_input hbt) (by omega) (locals_parameter ht hbt)
  intro j hj b hh
  have hjr : j < r := by simpa [RamExpr.eval, t, RamState.write, h.parameter] using hj
  let u := (t.write 19 j).write 20 b
  have hu := (ht.write (slot := 19) (val := j) (by decide)).write
    (slot := 20) (val := b) (by decide)
  have hbu : capOK u r K L A n d N B codes := hb
  exact local_checkPair hu hbu (by simpa [u, t, RamState.write] using hir)
    (by simpa [u, t, RamState.write] using hjr) hn hL hA


end Cell

end SubspaceClique.ReductionProgram
