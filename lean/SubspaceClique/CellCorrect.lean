module

public import SubspaceClique.OnlineCheck
public import SubspaceClique.ProtocolEncoding
public import SubspaceClique.ReductionProgram

/-! Correctness of one emitted packed adjacency bit. -/

@[expose] public section

namespace SubspaceClique.ReductionProgram

open Complexity

private theorem eval_and (s : RamState) (a b : RamExpr) :
    ((RamExpr.binary .and a b).eval s).1 ≠ 0 ↔ (a.eval s).1 ≠ 0 ∧ (b.eval s).1 ≠ 0 := by
  simp [RamExpr.eval, RamBinOp.eval]

private theorem digit_value (s : RamState) (base data index : RamExpr) :
    ((digit base data index).eval s).1 =
      tableDigit (base.eval s).1 (data.eval s).1 (index.eval s).1 := rfl

private theorem nonzero_bit (code index : ℕ) :
    tableDigit 2 code index ≠ 0 ↔ (tableDigit 2 code index == 1) = true := by
  have h := Nat.mod_lt (code / 2 ^ index) (by decide : 0 < 2)
  simp only [beq_iff_eq, tableDigit]
  omega

private theorem finFunction_digit {L d : ℕ} (a : Fin d → Fin L) (i : Fin d) :
    tableDigit L (finFunctionFinEquiv a).val i = (a i).val := by
  exact congrArg (fun b : Fin d → Fin L => (b i).val) (finFunctionFinEquiv.symm_apply_apply a)

/-- The arithmetic body of the color decoder, exposed for the prefix bound. -/
def decodeColorBody (i : RamExpr) : RamExpr :=
  .binary .add (get 14) (.binary .mul
    (digit alphabet decoderTable (.binary .add (.binary .mul (labelPair (get 13)) .parameter) i))
    (.binary .pow alphabet (get 13)))

/-- Every prefix accumulator is bounded by the appropriate power of the radix. -/
theorem decodeColor_prefix_lt (s : RamState) (i : RamExpr) (n : ℕ) {A : ℕ} (hA : 0 < A)
    (hsetup : s.setup[3]?.getD 0 = A) :
    RamExpr.foldValue s 13 14 zero (decodeColorBody i) n < A ^ n := by
  induction n with
  | zero => simp [RamExpr.foldValue, zero, RamExpr.eval]
  | succ n ih =>
    rw [RamExpr.foldValue_succ]
    let t := (s.write 13 n).write 14 (RamExpr.foldValue s 13 14 zero (decodeColorBody i) n)
    let index : RamExpr := .binary .add (.binary .mul (labelPair (get 13)) .parameter) i
    change t.registers 14 + ((digit alphabet decoderTable index).eval t).1 *
      ((alphabet.eval t).1 ^ t.registers 13) < _
    have he : (alphabet.eval t).1 = A := hsetup
    rw [digit_value, he]
    have hmod : tableDigit A (decoderTable.eval t).1 (index.eval t).1 < A := Nat.mod_lt _ hA
    have ht14 : t.registers 14 = RamExpr.foldValue s 13 14 zero (decodeColorBody i) n := by simp [t]
    have ht13 : t.registers 13 = n := by simp [t]
    rw [ht14, ht13, pow_succ]
    calc
      _ < A ^ n + tableDigit A (decoderTable.eval t).1 (index.eval t).1 * A ^ n :=
        Nat.add_lt_add_right ih _
      _ = (tableDigit A (decoderTable.eval t).1 (index.eval t).1 + 1) * A ^ n := by rw [Nat.add_mul, one_mul, add_comm]
      _ ≤ A ^ n * A := by rw [mul_comm (A ^ n) A]; exact Nat.mul_le_mul_right _ hmod

/-- A completed decode fits in the number of digits stored in the state. -/
theorem decodeColor_value_lt (s : RamState) (i : RamExpr) {A : ℕ} (hA : 0 < A)
    (hsetup : s.setup[3]?.getD 0 = A) :
    ((decodeColor i).eval s).1 < A ^ s.registers 1 := by
  rw [decodeColor, RamExpr.fold_eval_value]
  exact decodeColor_prefix_lt s i (s.registers 1) hA hsetup

private structure CellData (s : RamState) (M : GraphMatrix) (r K L A d q : ℕ)
    (codes : ProtocolCodes) (x y : PackedVertex K L d) : Prop where
  input : s.input = (r, M.word)
  setup : s.setup = [q, K, L, A, codes.1, codes.2.1, codes.2.2.1, codes.2.2.2]
  n : s.registers 0 = M.n
  digits : s.registers 1 = d
  leftSite : s.registers 7 = x.1.val
  rightSite : s.registers 8 = y.1.val
  leftLabels : s.registers 9 = (finFunctionFinEquiv x.2).val
  rightLabels : s.registers 10 = (finFunctionFinEquiv y.2).val

variable {s : RamState} {M : GraphMatrix} {r K L A d q : ℕ} {codes : ProtocolCodes}
variable {x y : PackedVertex K L d}

private theorem CellData.write (h : CellData s M r K L A d q codes x y) {slot : ℕ}
    (hs : 11 ≤ slot) (a : ℕ) : CellData (s.write slot a) M r K L A d q codes x y where
  input := h.input
  setup := h.setup
  n := (RamState.write_registers_other s a (by omega : 0 ≠ slot)).trans h.n
  digits := (RamState.write_registers_other s a (by omega : 1 ≠ slot)).trans h.digits
  leftSite := (RamState.write_registers_other s a (by omega : 7 ≠ slot)).trans h.leftSite
  rightSite := (RamState.write_registers_other s a (by omega : 8 ≠ slot)).trans h.rightSite
  leftLabels := (RamState.write_registers_other s a (by omega : 9 ≠ slot)).trans h.leftLabels
  rightLabels := (RamState.write_registers_other s a (by omega : 10 ≠ slot)).trans h.rightLabels

private theorem CellData.labelValue (h : CellData s M r K L A d q codes x y)
    (index : RamExpr) (i : Fin d) (hi : (index.eval s).1 = i) :
    ((leftLabel index).eval s).1 = (x.2 i).val ∧
      ((rightLabel index).eval s).1 = (y.2 i).val := by
  rw [leftLabel, rightLabel, digit_value, digit_value, hi]
  have hbase : (labelBase.eval s).1 = L := by
    change s.setup[2]?.getD 0 = L
    simp [h.setup]
  have hl : (ReductionProgram.leftLabels.eval s).1 = (finFunctionFinEquiv x.2).val := h.leftLabels
  have hr : (ReductionProgram.rightLabels.eval s).1 = (finFunctionFinEquiv y.2).val := h.rightLabels
  rw [hbase, hl, hr]
  exact ⟨finFunction_digit x.2 i, finFunction_digit y.2 i⟩

private theorem CellData.labelPairValue (h : CellData s M r K L A d q codes x y)
    (index : RamExpr) (i : Fin d) (hi : (index.eval s).1 = i) :
    ((labelPair index).eval s).1 = ((x.1.val * K + y.1.val) * L + (x.2 i).val) * L + (y.2 i).val := by
  have hh := h.labelValue index i hi
  change ((sitePair.eval s).1 * (labelBase.eval s).1 + ((leftLabel index).eval s).1) *
    (labelBase.eval s).1 + ((rightLabel index).eval s).1 = _
  rw [hh.1, hh.2]
  simp [sitePair, ReductionProgram.leftSite, ReductionProgram.rightSite, siteCount, labelBase, get, entry, RamExpr.eval,
    RamBinOp.eval, h.setup, h.leftSite, h.rightSite]

private theorem checkComponent_correct (h : CellData s M r K L A d q codes x y) (hA : 0 < A)
    (index : RamExpr) (i : Fin d) (hi : (index.eval s).1 = i) :
    ((checkComponent index).eval s).1 ≠ 0 ↔
      (decodeProtocol r K L A hA codes).valid x.1 (x.2 i) = true ∧
      (decodeProtocol r K L A hA codes).valid y.1 (y.2 i) = true ∧
      (decodeProtocol r K L A hA codes).compatible x.1 y.1 (x.2 i) (y.2 i) = true := by
  have hl := h.labelValue index i hi
  have hp := h.labelPairValue index i hi
  simp only [checkComponent, eval_and, digit_value]
  change (tableDigit 2 (validTable.eval s).1
      ((leftSite.eval s).1 * (labelBase.eval s).1 + ((leftLabel index).eval s).1) ≠ 0 ∧
    tableDigit 2 (validTable.eval s).1
      ((rightSite.eval s).1 * (labelBase.eval s).1 + ((rightLabel index).eval s).1) ≠ 0 ∧
    tableDigit 2 (compatibilityTable.eval s).1 ((labelPair index).eval s).1 ≠ 0) ↔ _
  rw [hl.1, hl.2, hp]
  simp only [validTable, compatibilityTable, leftSite, rightSite, labelBase, get, entry,
    RamExpr.eval, h.setup, h.leftSite, h.rightSite]
  exact and_congr (nonzero_bit _ _) (and_congr (nonzero_bit _ _) (nonzero_bit _ _))

private theorem eval_andFoldFin (s : RamState) (index acc n : ℕ) (bound test : RamExpr)
    (hn : (bound.eval s).1 = n) (good : Fin n → Prop)
    (h : ∀ i : Fin n, ∀ a, (test.eval ((s.write index i).write acc a)).1 ≠ 0 ↔ good i) :
    ((RamExpr.fold index acc bound one (.binary .and (get acc) test)).eval s).1 ≠ 0 ↔
      ∀ i : Fin n, good i := by
  classical
  let ok (i : ℕ) : Prop := if hi : i < n then good ⟨i, hi⟩ else False
  have ht (i : ℕ) (hi : i < (bound.eval s).1) (a : ℕ) :
      (test.eval ((s.write index i).write acc a)).1 ≠ 0 ↔ ok i := by
    rw [hn] at hi
    simpa only [ok, dite_eq_left hi] using h ⟨i, hi⟩ a
  unfold one get
  rw [RamExpr.eval_andFold s index acc bound test ok ht, hn]
  constructor
  · intro hall i
    simpa only [ok, dite_eq_left i.isLt] using hall i i.isLt
  · intro hall i hi
    simpa only [ok, dite_eq_left hi] using hall ⟨i, hi⟩

private theorem checkComponents_correct (h : CellData s M r K L A d q codes x y) (hA : 0 < A) :
    (checkComponents.eval s).1 ≠ 0 ↔ ∀ i : Fin d,
      (decodeProtocol r K L A hA codes).valid x.1 (x.2 i) = true ∧
      (decodeProtocol r K L A hA codes).valid y.1 (y.2 i) = true ∧
      (decodeProtocol r K L A hA codes).compatible x.1 y.1 (x.2 i) (y.2 i) = true := by
  apply eval_andFoldFin s 11 12 d digits (checkComponent (get 11)) h.digits
  intro i a
  apply checkComponent_correct ((h.write (by decide : 11 ≤ 11) i).write (by decide : 11 ≤ 12) a) hA _ i
  simp [get, RamExpr.eval]

private theorem decodeColor_value (h : CellData s M r K L A d q codes x y) (hA : 0 < A)
    {slot : ℕ} (h13 : slot ≠ 13) (h14 : slot ≠ 14) (i : Fin r) (hi : s.registers slot = i) :
    ((decodeColor (get slot)).eval s).1 = (decodedCode (decodeProtocol r K L A hA codes) x y i).val := by
  let P := decodeProtocol r K L A hA codes
  let entryValue (k : ℕ) := if hk : k < d then
    (P.decoded x.1 y.1 (x.2 ⟨k, hk⟩) (y.2 ⟨k, hk⟩) i).val * A ^ k else 0
  let fold (k : ℕ) := RamExpr.foldValue s 13 14 zero (decodeColorBody (get slot)) k
  have hf (k : ℕ) (hk : k ≤ d) : fold k = ∑ n ∈ Finset.range k, entryValue n := by
    induction k with
    | zero => simp [fold, RamExpr.foldValue, zero, RamExpr.eval]
    | succ k ih =>
      have hk' : k < d := hk
      let t := (s.write 13 k).write 14 (fold k)
      have ht := (h.write (by decide : 11 ≤ 13) k).write (by decide : 11 ≤ 14) (fold k)
      let ix : RamExpr := .binary .add (.binary .mul (labelPair (get 13)) .parameter) (get slot)
      have hget : (t.registers 13) = k := by simp [t]
      have hacc : t.registers 14 = fold k := by simp [t]
      have hslot : t.registers slot = i := by simp [t, h13, h14, hi]
      have hp := ht.labelPairValue (get 13) ⟨k, hk'⟩ hget
      have hx : (ix.eval t).1 = (((x.1.val * K + y.1.val) * L + (x.2 ⟨k, hk'⟩).val) * L +
          (y.2 ⟨k, hk'⟩).val) * r + i.val := by
        change ((labelPair (get 13)).eval t).1 * t.input.1 + t.registers slot = _
        rw [hp, hslot, ht.input]
      have hbase : (alphabet.eval t).1 = A := by
        change s.setup[3]?.getD 0 = A
        simp [h.setup]
      have htab : (decoderTable.eval t).1 = codes.2.2.2 := by
        change s.setup[7]?.getD 0 = codes.2.2.2
        simp [h.setup]
      rw [show fold (k + 1) = ((decodeColorBody (get slot)).eval t).1 from rfl, Finset.sum_range_succ]
      change t.registers 14 + ((digit alphabet decoderTable ix).eval t).1 *
        ((alphabet.eval t).1 ^ t.registers 13) = _
      rw [digit_value, hbase, htab, hx, hget, hacc, ih (by omega)]
      simp only [entryValue, dite_eq_left hk', P, decodeProtocol, decodedDigit]
  unfold decodeColor
  rw [RamExpr.fold_eval_value]
  change fold (s.registers 1) = _
  rw [h.digits, hf d le_rfl, decodedCode, finFunctionFinEquiv_apply]
  rw [← Fin.sum_univ_eq_sum_range entryValue]
  apply Finset.sum_congr rfl
  intro j _
  simp [entryValue, j.isLt, P]

private theorem checkInputEdge_correct (h : CellData s M r K L A d q codes x y)
    (hA : 0 < A) (hn : 0 < M.n) (i j : Fin r)
    (hi : s.registers 17 = i) (hj : s.registers 19 = j) :
    ((checkInputEdge (get 17) (get 19)).eval s).1 ≠ 0 ↔
    copyEdgeBit M i j (decodedCode (decodeProtocol r K L A hA codes) x y i)
      (decodedCode (decodeProtocol r K L A hA codes) x y j) = true := by
  let P := decodeProtocol r K L A hA codes
  let u := (decodedCode P x y i).val
  let v := (decodedCode P x y j).val
  let t1 := s.write 15 u
  let t2 := t1.write 16 v
  have hu : ((decodeColor (get 17)).eval s).1 = u := decodeColor_value h hA (by decide) (by decide) i hi
  have hv : ((decodeColor (get 19)).eval t1).1 = v :=
    decodeColor_value (h.write (by decide : 11 ≤ 15) u) hA (by decide) (by decide) j (by simp [hj])
  let body : RamExpr := .binary .and (.binary .eq (.binary .div (get 15) order) (get 17))
    (.binary .and (.binary .eq (.binary .div (get 16) order) (get 19))
      (.inputBit (.binary .add (.binary .add order one)
        (.binary .add (.binary .mod (get 16) order) (.binary .mul order (.binary .mod (get 15) order))))))
  have he : ((checkInputEdge (get 17) (get 19)).eval s).1 = (body.eval t2).1 := by
    change (body.eval ((s.write 15 ((decodeColor (get 17)).eval s).1).write 16
      ((decodeColor (get 19)).eval (s.write 15 ((decodeColor (get 17)).eval s).1)).1)).1 = _
    rw [hu, show s.write 15 u = t1 from rfl, hv]
  rw [he]
  simp only [body, eval_and]
  have hword : M.word[M.n + 1 + (v % M.n + M.n * (u % M.n))]?.getD false =
      M.bits[v % M.n + M.n * (u % M.n)]?.getD false :=
    GraphMatrix.word_edgeBit M ⟨u % M.n, Nat.mod_lt _ hn⟩ ⟨v % M.n, Nat.mod_lt _ hn⟩
  change _ ↔ copyEdgeBit M i j u v = true
  simp [RamExpr.eval, RamBinOp.eval, order, one, get, t2, t1, h.n, h.input, hi, hj,
    hword, copyEdgeBit, and_assoc]

private theorem eval_branch_nonzero (s : RamState) (g t f : RamExpr) :
    ((RamExpr.branch g t f).eval s).1 ≠ 0 ↔
      if (g.eval s).1 = 0 then (f.eval s).1 ≠ 0 else (t.eval s).1 ≠ 0 := by
  by_cases h : (g.eval s).1 = 0 <;> simp only [RamExpr.eval, h, ite_true, ite_false]

private theorem checkColorPair_correct (h : CellData s M r K L A d q codes x y)
    (hA : 0 < A) (hn : 0 < M.n) (i j : Fin r)
    (hi : s.registers 17 = i) (hj : s.registers 19 = j) :
    ((checkColorPair (get 17) (get 19)).eval s).1 ≠ 0 ↔
    (if i < j ∧ (decodeProtocol r K L A hA codes).exposes x.1 y.1 i j = true then
      copyEdgeBit M i j (decodedCode (decodeProtocol r K L A hA codes) x y i)
        (decodedCode (decodeProtocol r K L A hA codes) x y j) else true) = true := by
  let k : RamExpr := .binary .add (.binary .mul (.binary .add (.binary .mul sitePair .parameter)
    (get 17)) .parameter) (get 19)
  let g : RamExpr := .binary .and (.binary .lt (get 17) (get 19)) (digit (.lit 2) exposureTable k)
  have hg : (g.eval s).1 ≠ 0 ↔
      i < j ∧ (decodeProtocol r K L A hA codes).exposes x.1 y.1 i j = true := by
    simp only [g, eval_and, digit_value]
    have hfirst : ((RamExpr.binary .lt (get 17) (get 19)).eval s).1 ≠ 0 ↔ i < j := by
      simp [RamExpr.eval, RamBinOp.eval, get, hi, hj]
    have hsecond : tableDigit 2 (exposureTable.eval s).1 (k.eval s).1 ≠ 0 ↔
        (decodeProtocol r K L A hA codes).exposes x.1 y.1 i j = true := by
      rw [nonzero_bit]
      simp [k, exposureTable, entry, sitePair, siteCount, leftSite, rightSite, get,
        RamExpr.eval, RamBinOp.eval, h.input, h.setup, h.leftSite, h.rightSite, hi, hj,
        decodeProtocol, exposesDigit]
    exact and_congr hfirst hsecond
  change ((RamExpr.branch g (checkInputEdge (get 17) (get 19)) one).eval s).1 ≠ 0 ↔ _
  rw [eval_branch_nonzero, checkInputEdge_correct h hA hn i j hi hj]
  by_cases hh : i < j ∧ (decodeProtocol r K L A hA codes).exposes x.1 y.1 i j = true
  · simp [hh, hg.mpr hh]
  · have hg0 : (g.eval s).1 = 0 := by by_contra hn; exact hh (hg.mp hn)
    simp [hh, hg0, one, RamExpr.eval]

private theorem checkAllColorPairs_correct (h : CellData s M r K L A d q codes x y)
    (hA : 0 < A) (hn : 0 < M.n) : (checkAllColorPairs.eval s).1 ≠ 0 ↔
    ∀ i j : Fin r, (if i < j ∧ (decodeProtocol r K L A hA codes).exposes x.1 y.1 i j = true then
      copyEdgeBit M i j (decodedCode (decodeProtocol r K L A hA codes) x y i)
        (decodedCode (decodeProtocol r K L A hA codes) x y j) else true) = true := by
  apply eval_andFoldFin s 17 18 r .parameter _ (by simp [RamExpr.eval, h.input])
  intro i a
  let t := (s.write 17 i).write 18 a
  have ht := (h.write (by decide : 11 ≤ 17) i).write (by decide : 11 ≤ 18) a
  apply eval_andFoldFin t 19 20 r .parameter _ (by change s.input.1 = r; rw [h.input])
  intro j b
  exact checkColorPair_correct ((ht.write (by decide : 11 ≤ 19) j).write (by decide : 11 ≤ 20) b)
    hA hn i j (by simp) (by simp)

private theorem eval_letValue_value (s : RamState) (slot : ℕ) (a b : RamExpr) :
    ((RamExpr.letValue slot a b).eval s).1 = (b.eval (s.write slot (a.eval s).1)).1 := rfl

/-- The arithmetic cell program computes the corresponding packed adjacency. -/
theorem matrixCell_correct (hn : 0 < M.n) (hA : 0 < A)
    (hinput : s.input = (r, M.word))
    (hsetup : s.setup = [q, K, L, A, codes.1, codes.2.1, codes.2.2.1, codes.2.2.2])
    (h0 : s.registers 0 = M.n) (h1 : s.registers 1 = d) (h2 : s.registers 2 = L ^ d)
    (h3 : s.registers 3 = K * L ^ d) (i j : Fin (K * L ^ d)) :
    (matrixCell.eval (s.write 6 (j.val + K * L ^ d * i.val))).1 ≠ 0 ↔
      onlineAdjacency (decodeProtocol r K L A hA codes) M
        (packedVertexEquiv.symm i) (packedVertexEquiv.symm j) = true := by
  let N := K * L ^ d
  let k := j.val + N * i.val
  let x : PackedVertex K L d := packedVertexEquiv.symm i
  let y : PackedVertex K L d := packedVertexEquiv.symm j
  let s0 := s.write 6 k
  let s7 := s0.write 7 x.1.val
  let s8 := s7.write 8 y.1.val
  let s9 := s8.write 9 (finFunctionFinEquiv x.2).val
  let s1 := s9.write 10 (finFunctionFinEquiv y.2).val
  let body : RamExpr := .branch (.binary .eq leftSite rightSite) zero
    (.binary .and checkComponents checkAllColorPairs)
  have hdiv : k / N = i.val :=
    congrArg (fun p : Fin N × Fin N => p.1.val) (finProdFinEquiv.symm_apply_apply (i, j))
  have hmod : k % N = j.val :=
    congrArg (fun p : Fin N × Fin N => p.2.val) (finProdFinEquiv.symm_apply_apply (i, j))
  have hx : i.val / (L ^ d) = x.1.val := rfl
  have hy : j.val / (L ^ d) = y.1.val := rfl
  have hxlab : i.val % (L ^ d) = (finFunctionFinEquiv x.2).val :=
    (congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply ((finProdFinEquiv.symm i).2))).symm
  have hylab : j.val % (L ^ d) = (finFunctionFinEquiv y.2).val :=
    (congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply ((finProdFinEquiv.symm j).2))).symm
  have hvals (t : RamState) (hk : t.registers 6 = k) (hN : t.registers 3 = N)
      (hl : t.registers 2 = L ^ d) :
      ((RamExpr.binary .div leftVertex labelCount).eval t).1 = x.1.val ∧
      ((RamExpr.binary .div rightVertex labelCount).eval t).1 = y.1.val ∧
      ((RamExpr.binary .mod leftVertex labelCount).eval t).1 = (finFunctionFinEquiv x.2).val ∧
      ((RamExpr.binary .mod rightVertex labelCount).eval t).1 = (finFunctionFinEquiv y.2).val := by
    change (t.registers 6 / t.registers 3 / t.registers 2 = x.1.val) ∧
      (t.registers 6 % t.registers 3 / t.registers 2 = y.1.val) ∧
      (t.registers 6 / t.registers 3 % t.registers 2 = (finFunctionFinEquiv x.2).val) ∧
      (t.registers 6 % t.registers 3 % t.registers 2 = (finFunctionFinEquiv y.2).val)
    simp only [hk, hN, hl, hdiv, hmod, hx, hy, hxlab, hylab, and_self]
  have hbody : (matrixCell.eval s0).1 = (body.eval s1).1 := by
    have e7 := (hvals s0 (by simp [s0]) (by simp [s0, N, h3]) (by simp [s0, h2])).1
    have e8 := (hvals s7 (by simp [s7, s0]) (by simp [s7, s0, N, h3]) (by simp [s7, s0, h2])).2.1
    have e9 := (hvals s8 (by simp [s8, s7, s0]) (by simp [s8, s7, s0, N, h3])
      (by simp [s8, s7, s0, h2])).2.2.1
    have e10 := (hvals s9 (by simp [s9, s8, s7, s0]) (by simp [s9, s8, s7, s0, N, h3])
      (by simp [s9, s8, s7, s0, h2])).2.2.2
    simp only [matrixCell, eval_letValue_value]
    rw [e7, show s0.write 7 x.1.val = s7 from rfl, e8, show s7.write 8 y.1.val = s8 from rfl,
      e9, show s8.write 9 (finFunctionFinEquiv x.2).val = s9 from rfl, e10]
  have hs : CellData s1 M r K L A d q codes x y := by
    constructor <;> simp [s1, s9, s8, s7, s0, hinput, hsetup, h0, h1]
  change (matrixCell.eval s0).1 ≠ 0 ↔ onlineAdjacency _ M x y = true
  rw [hbody, show body = _ from rfl, eval_branch_nonzero]
  have htest : ((RamExpr.binary .eq leftSite rightSite).eval s1).1 = 0 ↔ x.1 ≠ y.1 := by
    simp [RamExpr.eval, RamBinOp.eval, leftSite, rightSite, get, hs.leftSite, hs.rightSite, Fin.val_inj]
  simp only [htest, eval_and, checkComponents_correct hs hA, checkAllColorPairs_correct hs hA hn]
  by_cases hxy : x.1 = y.1
  · simp [hxy, zero, RamExpr.eval, onlineAdjacency]
  · rw [ite_eq_left hxy]
    simp only [onlineAdjacency, Bool.and_eq_true,
      bne_iff_ne, List.all_eq_true, List.mem_finRange, forall_const, and_assoc]
    exact ⟨fun h => ⟨hxy, h⟩, fun h => h.2⟩

end SubspaceClique.ReductionProgram
