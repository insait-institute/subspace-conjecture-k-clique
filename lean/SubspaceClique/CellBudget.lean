module

public import SubspaceClique.ReductionCost

/-! Register and operand bounds for the matrix-cell program. -/

@[expose] public section

namespace SubspaceClique.ReductionProgram

open Complexity

local infixl:70 " /ᵉ " => RamExpr.binary RamBinOp.div
local infixl:70 " %ᵉ " => RamExpr.binary RamBinOp.mod

private theorem bound_div {B : ℕ} {s : RamState} {u v : RamExpr}
    (hu : u.ValuesBounded B s) (hv : v.ValuesBounded B s) : (u /ᵉ v).ValuesBounded B s :=
  RamExpr.bound_binary hu hv ((Nat.div_le_self _ _).trans hu.value_le)

private theorem bound_mod {B : ℕ} {s : RamState} {u v : RamExpr}
    (hu : u.ValuesBounded B s) (hv : v.ValuesBounded B s) : (u %ᵉ v).ValuesBounded B s :=
  RamExpr.bound_binary hu hv ((Nat.mod_le _ _).trans hu.value_le)

/-- The four initializers and both possible branches of a matrix cell stay in the
operand envelope. The inner color-pair bound is supplied on states satisfying
`CellLocals`. -/
theorem matrixCell_bounded {s : RamState} {r K L A n d N q B : ℕ} {codes : ProtocolCodes}
    (hb : capOK s r K L A n d N B codes) (hL : 0 < L) (hN : N = K * L ^ d)
    (hparam : s.input.1 = r)
    (hsetup : s.setup = [q, K, L, A, codes.1, codes.2.1, codes.2.2.1, codes.2.2.2])
    (h0 : s.registers 0 = n) (h1 : s.registers 1 = d) (h2 : s.registers 2 = L ^ d)
    (h3 : s.registers 3 = N) {k : ℕ} (hk : k < N * N)
    (hColors : ∀ t, CellLocals t r K L A n d N q codes →
      capOK t r K L A n d N B codes → checkAllColorPairs.ValuesBounded B t) :
    matrixCell.ValuesBounded B (s.write 6 k) := by
  have hsmall : 30 ≤ B ∧ K ≤ B ∧ N ≤ B ∧ N * N ≤ B ∧ L ^ d ≤ B ∧ s.input.2.length ≤ B := by
    change cellOperandCap r K L A n d N s.input.2.length codes ≤ B at hb
    unfold cellOperandCap tableOperandCap at hb
    omega
  obtain ⟨hb30, hKB, hNB, hNNB, hLB, hword⟩ := hsmall
  have hkB : k ≤ B := hk.le.trans hNNB
  let e7 := leftVertex /ᵉ labelCount
  let e8 := rightVertex /ᵉ labelCount
  let e9 := leftVertex %ᵉ labelCount
  let e10 := rightVertex %ᵉ labelCount
  let t0 := s.write 6 k
  let t7 := t0.write 7 (e7.eval t0).1
  let t8 := t7.write 8 (e8.eval t7).1
  let t9 := t8.write 9 (e9.eval t8).1
  let t10 := t9.write 10 (e10.eval t9).1
  have bindBounds (t : RamState) (hi : t.input = s.input) (hk6 : t.registers 6 = k)
      (h2t : t.registers 2 = L ^ d) (h3t : t.registers 3 = N) :
      e7.ValuesBounded B t ∧ e8.ValuesBounded B t ∧ e9.ValuesBounded B t ∧ e10.ValuesBounded B t := by
    have hl := RamExpr.bound_load_lit (index := 2) (by omega) (h2t.symm ▸ hLB) (hi.symm ▸ hword)
    have hp := RamExpr.bound_load_lit (index := 3) (by omega) (h3t.symm ▸ hNB) (hi.symm ▸ hword)
    have hk' := RamExpr.bound_load_lit (index := 6) (by omega) (hk6.symm ▸ hkB) (hi.symm ▸ hword)
    have hleft : leftVertex.ValuesBounded B t := bound_div hk' hp
    have hright : rightVertex.ValuesBounded B t := bound_mod hk' hp
    exact ⟨bound_div hleft hl, bound_div hright hl, bound_mod hleft hl, bound_mod hright hl⟩
  have t0b := bindBounds t0 rfl (by simp [t0]) (by simp [t0, h2]) (by simp [t0, h3])
  have t7b := bindBounds t7 rfl (by simp [t7, t0]) (by simp [t7, t0, h2]) (by simp [t7, t0, h3])
  have t8b := bindBounds t8 rfl (by simp [t8, t7, t0]) (by simp [t8, t7, t0, h2])
    (by simp [t8, t7, t0, h3])
  have t9b := bindBounds t9 rfl (by simp [t9, t8, t7, t0]) (by simp [t9, t8, t7, t0, h2])
    (by simp [t9, t8, t7, t0, h3])
  have hNpos : 0 < N := by
    by_contra! h
    have h' : N = 0 := by omega
    simp [h'] at hk
  have hLpow : 0 < L ^ d := Nat.pow_pos hL
  have hld : k / N < N := Nat.div_lt_of_lt_mul hk
  have hrd : k % N < N := Nat.mod_lt _ hNpos
  have ha : k / N / L ^ d < K := by
    apply Nat.div_lt_of_lt_mul
    exact (hld.trans_eq hN).trans_eq (Nat.mul_comm K _)
  have hbb : k % N / L ^ d < K := by
    apply Nat.div_lt_of_lt_mul
    exact (hrd.trans_eq hN).trans_eq (Nat.mul_comm K _)
  have hlocals : CellLocals t10 r K L A n d N q codes := by
    refine ⟨hparam, hsetup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [t10, t9, t8, t7, t0, h0]
    · simp [t10, t9, t8, t7, t0, h1]
    · simpa [t10, t9, t8, t7, t0, e7, leftVertex, labelCount, vertices, get,
        RamExpr.eval, RamBinOp.eval, h2, h3] using ha
    · simpa [t10, t9, t8, t7, t0, e8, rightVertex, labelCount, vertices, get,
        RamExpr.eval, RamBinOp.eval, h2, h3] using hbb
    · have hlt : k / N % L ^ d < L ^ d := Nat.mod_lt _ hLpow
      simpa [t10, t9, t8, t7, t0, e9, leftVertex, labelCount, vertices, get,
        RamExpr.eval, RamBinOp.eval, h2, h3] using hlt
    · have hlt : k % N % L ^ d < L ^ d := Nat.mod_lt _ hLpow
      simpa [t10, t9, t8, t7, t0, e10, rightVertex, labelCount, vertices, get,
        RamExpr.eval, RamBinOp.eval, h2, h3] using hlt
  have htcap : capOK t10 r K L A n d N B codes := hb
  have hleft : leftSite.ValuesBounded B t10 :=
    RamExpr.bound_load_lit (by omega) (hlocals.leftSite.le.trans hKB) hword
  have hright : rightSite.ValuesBounded B t10 :=
    RamExpr.bound_load_lit (by omega) (hlocals.rightSite.le.trans hKB) hword
  have htest := RamExpr.bound_test (by omega : 1 ≤ B) hleft hright (op := .eq) (by simp)
  have hzero : zero.ValuesBounded B t10 := RamExpr.bound_lit (Nat.zero_le B) hword
  have hcore := RamExpr.bound_test (by omega : 1 ≤ B) (local_checkComponents hlocals htcap hL)
    (hColors t10 hlocals htcap) (op := .and) (by simp)
  exact RamExpr.bound_letValue t0b.1 (RamExpr.bound_letValue t7b.2.1
    (RamExpr.bound_letValue t8b.2.2.1 (RamExpr.bound_letValue t9b.2.2.2
      (RamExpr.bound_branch htest hzero hcore))))

end SubspaceClique.ReductionProgram
