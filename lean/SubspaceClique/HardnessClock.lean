module

public import SubspaceClique.CellBudget
public import SubspaceClique.Hardness
public import SubspaceClique.RuntimeArithmetic

/-! A uniform polynomial clock for the encoded reduction. -/

@[expose] public section

namespace SubspaceClique

open Complexity ReductionProgram

def setupOperandFactor (R : ℕ) (hR : 2 ≤ R) (r : ℕ) : ℕ :=
  let entry (i : ℕ) := ((protocolSetup R hR r)[i]?).getD 0
  let K := entry 1
  let L := entry 2
  let A := entry 3
  let codes := (entry 4, entry 5, entry 6, entry 7)
  cellOperandFactor (tableOperandCap r K L A codes) r K A R

private theorem setupOperandFactor_computable (R : ℕ) (hR : 2 ≤ R) :
    Computable (setupOperandFactor R hR) := by
  let entry (i : ℕ) (r : ℕ) := ((protocolSetup R hR r)[i]?).getD 0
  let code (r : ℕ) : ProtocolCodes := (entry 4 r, entry 5 r, entry 6 r, entry 7 r)
  let T (r : ℕ) := tableOperandCap r (entry 1 r) (entry 2 r) (entry 3 r) (code r)
  let args (r : ℕ) : ℕ × ℕ × ℕ × ℕ := (T r, r, entry 1 r, entry 3 r)
  have he (i : ℕ) : Computable (entry i) := protocolSetup_entry_computable R hR i
  have hr : Computable (fun r : ℕ => r) := Primrec.id.to_comp
  have hc : Computable code := (he 4).pair ((he 5).pair ((he 6).pair (he 7)))
  have hT : Computable T :=
    tableOperandEnvelope_computable (r := fun r : ℕ => r) (K := entry 1) (L := entry 2)
      (A := entry 3) (codes := code) hr (he 1) (he 2) (he 3) hc
  have hargs : Computable args := hT.pair (hr.pair ((he 1).pair (he 3)))
  exact ((cellOperandFactor_primrec R).to_comp.comp hargs).of_eq fun _ => rfl

private theorem setupOperandFactor_selected (R : ℕ) (hR : 2 ≤ R) (r : ℕ) (hr : 2 ≤ r) :
    let p := selectedProtocol R hR r hr
    setupOperandFactor R hR r = cellOperandFactor (tableOperandCap r p.K p.L p.A p.codes) r p.K p.A R := by
  let p := selectedProtocol R hR r hr
  unfold setupOperandFactor
  rw [p.header]
  simp [p]

noncomputable abbrev cliqueWork := packedOnlineWork chooseDigits.work matrixCell.work

/-- The coefficient of the word-length bound before taking the parameter ceiling. -/
noncomputable def cliqueLocalFactor (R : ℕ) (hR : 2 ≤ R) (r : ℕ) : ℕ :=
  trivialOnlineFactor r + cliqueWork.eval 1 * (setupOperandFactor R hR r + 1) ^ cliqueWork.natDegree

theorem cliqueLocalFactor_computable (R : ℕ) (hR : 2 ≤ R) :
    Computable (cliqueLocalFactor R hR) := by
  have hp := (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp.comp
    (Computable.succ.comp (setupOperandFactor_computable R hR)) (Computable.const cliqueWork.natDegree)
  exact Primrec.nat_add.to_comp.comp trivialOnlineFactor_computable
    (Primrec.nat_mul.to_comp.comp (Computable.const (cliqueWork.eval 1)) hp)

/-- A fixed exponent for the online part of the reduction. -/
noncomputable def cliqueClockExponent (R : ℕ) : ℕ := (4 * R + 2) * cliqueWork.natDegree + 2

private theorem cliqueStage_cost_eq (R : ℕ) (hR : 2 ≤ R) (x : MatrixClique) :
    ((cliqueStage R hR).run (matrixCliqueEncoding.input x)).2 =
      (onlineProgram.exec (cliqueInitialState R hR x)).ticks +
      (onlineProgram.exec (cliqueInitialState R hR x)).outputRev.length + 1 := by
  simp only [RamStage.run, cliqueStage, cliqueInitialState, matrixCliqueEncoding]

set_option maxHeartbeats 1200000 in
/-- Uniform FPT bound for the online program at a fixed source parameter. -/
theorem cliqueLocal_clock (R : ℕ) (hR : 2 ≤ R)
    (x : MatrixClique) :
    ((cliqueStage R hR).run (matrixCliqueEncoding.input x)).2 ≤
      cliqueLocalFactor R hR x.1 * (x.2.word.length + 1) ^ cliqueClockExponent R := by
  let r := x.1
  let n := x.2.n
  let len := x.2.word.length
  let s := cliqueInitialState R hR x
  let mid := onlineBranchState s
  have hword : s.input.2 = x.2.word := rfl
  have hsparam : s.input.1 = r := rfl
  have hssetup : s.setup = protocolSetup R hR r := by simp only [s, cliqueInitialState, r]
  have hlen : len = n + 1 + n * n := GraphMatrix.word_length x.2
  have hnlen : n ≤ len := by omega
  obtain ⟨hinput, hsetup, h0, hrev, hmid⟩ := onlineBranchState_spec s x.2 hword
  change mid.input = s.input at hinput
  change mid.setup = s.setup at hsetup
  change mid.registers 0 = n at h0
  change mid.outputRev = [] at hrev
  change mid.ticks ≤ s.ticks + len + 2 * n + r + 27 + (r + 4) ^ 2 + (n + 2) ^ 2 at hmid
  rw [show s.ticks = 0 from rfl, Nat.zero_add] at hmid
  have hexec := onlineProgram_eq_of_word s x.2 hword
  have hrun := cliqueStage_cost_eq R hR x
  by_cases ht : r < 2 ∨ n = 0
  · have htriv := hexec.trans (ite_eq_left (show s.input.1 < 2 ∨ x.2.n = 0 from ht))
    have he := hrun.trans (congrArg (fun st : RamState => st.ticks + st.outputRev.length + 1) htriv)
    apply he.le.trans
    obtain ⟨_, hw, htime⟩ := trivialOutput_spec mid
    change (trivialOutput.exec mid).outputRev.reverse = mid.outputRev.reverse ++
      (trivialCliqueInstance mid.input.1 (mid.registers 0)).2.word at hw
    change (trivialOutput.exec mid).ticks ≤ mid.ticks + 125 + 4 * mid.input.1 + 2 * mid.registers 0 +
      2 * ((mid.input.1 + 2) ^ 2 + (mid.input.1 + 3) ^ 2 + (mid.registers 0 + 2) ^ 2) at htime
    rw [hinput, h0, hsparam] at htime hw
    have hlenOut : (trivialOutput.exec mid).outputRev.length = 7 := by
      rw [← List.length_reverse, hw, hrev]
      simp [trivialCliqueInstance, trivialMatrix]
    rw [hlenOut]
    have hb := trivialOnlineCost_le (r := r) hnlen
    have hticks : (trivialOutput.exec mid).ticks + 7 + 1 ≤ trivialOnlineFactor r * (len + 1) ^ 2 := by
      omega
    exact hticks.trans (Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos len) (by unfold cliqueClockExponent; omega)))
  · have hpack := hexec.trans (ite_eq_right (show ¬ (s.input.1 < 2 ∨ x.2.n = 0) from ht))
    have he := hrun.trans (congrArg (fun st : RamState => st.ticks + st.outputRev.length + 1) hpack)
    apply he.le.trans
    have hr : 2 ≤ r := by omega
    have hn : 0 < n := by omega
    let p := selectedProtocol R hR r hr
    let d := onlineDigits p.A r n p.hA
    let N := p.K * p.L ^ d
    let B := cellOperandCap r p.K p.L p.A n d N len p.codes
    let C := setupOperandFactor R hR r
    have hhead : mid.setup = [p.q, p.K, p.L, p.A, p.codes.1, p.codes.2.1, p.codes.2.2.1,
        p.codes.2.2.2] := (hsetup.trans hssetup).trans p.header
    have hA : mid.setup[3]?.getD 0 = p.A := by
      rw [hhead]
      rfl
    have hK : mid.setup[1]?.getD 0 = p.K := by
      rw [hhead]
      rfl
    have hL : mid.setup[2]?.getD 0 = p.L := by
      rw [hhead]
      rfl
    have hLpos : 0 < p.L := by
      rw [p.exactL]
      exact Nat.pow_pos (Nat.zero_lt_of_lt p.hA)
    have hchoose : (chooseDigits.eval mid).1 = d := by
      rw [chooseDigits_value mid p.hA hA, hinput, h0]
      rfl
    have hcap : capOK mid r p.K p.L p.A n d N B p.codes := by
      change cellOperandCap r p.K p.L p.A n d N mid.input.2.length p.codes ≤ B
      rw [hinput]
      exact le_rfl
    have ⟨hb30, hrB, hKB, hLB, hAB, hlenB, hdB, hLpowB, hApowB⟩ := cap_small hcap
    have hNB : N ≤ B := by dsimp only [B, cellOperandCap]; omega
    have hNNB : N * N ≤ B := by dsimp only [B, cellOperandCap]; omega
    have hd1B : d + 1 ≤ B := by dsimp only [B, cellOperandCap]; omega
    have hmidLen : mid.input.2.length ≤ B := cap_input hcap
    have hcapA : r * n ≤ p.A ^ d := onlineDigits_capacity p.A r n p.hA
    have hchooseBound : chooseDigits.ValuesBounded B mid := by
      apply chooseDigits_bounded mid p.hA hA (by omega : 6 ≤ B) hmidLen
      · rw [hinput, hsparam]; exact hrB
      · rw [h0]; omega
      · rw [hinput, h0]
        exact hcapA.trans hApowB
      · exact hAB
      · rw [hinput, h0]
        exact hd1B
      · rw [hinput, h0]
        exact hApowB
    let fixed := packedMatrixState mid
    obtain ⟨hfin, hfsetup, hf0, hf1, hf2, hf3, _, _, _⟩ :=
      packedMatrixState_spec mid hchoose hK hL (show p.K * p.L ^ d = N from rfl)
        hKB hLB hdB hLpowB hNB
    have hfCap : capOK fixed r p.K p.L p.A n d N B p.codes := by
      change cellOperandCap r p.K p.L p.A n d N fixed.input.2.length p.codes ≤ B
      rw [show fixed.input = mid.input from hfin]
      exact hcap
    let cell (t : ℕ) := ((matrixCell.eval (fixed.write 6 t)).1 != 0)
    have hcell (t : ℕ) (ht : t < N * N) :
        let e := matrixCell.eval (fixed.write 6 t)
        (e.1 != 0) = cell t ∧ e.2 ≤ matrixCell.work.eval B := by
      have hb := matrixCell_bounded hfCap hLpos (show N = p.K * p.L ^ d from rfl)
        (show fixed.input.1 = r from congrArg Prod.fst (hfin.trans hinput))
        (hfsetup.trans hhead) (hf0.trans h0) hf1 hf2 hf3 ht
        (fun _ ht hct => local_checkAllColorPairs ht hct hn hLpos (Nat.zero_lt_of_lt p.hA))
      exact ⟨rfl, RamExpr.eval_cost_le_work _ _ _ hb⟩
    obtain ⟨_, hout, hticks⟩ := packedOutput_spec mid hchoose hK hL (show p.K * p.L ^ d = N from rfl)
      hKB hLB hdB hLpowB hNB hNNB cell hcell
    have hlenOut : (packedOutput.exec mid).outputRev.length = N + 1 + N * N := by
      have hh := congrArg List.length hout
      simpa [hrev, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    rw [hlenOut]
    have hChooseCost := RamExpr.eval_cost_le_work _ _ _ hchooseBound
    have hb := packedOnlineCost_le chooseDigits.work matrixCell.work
      (by omega : len ≤ B) (by omega : n ≤ B) hrB hNB hNNB hChooseCost
      (show matrixCell.work.eval B ≤ matrixCell.work.eval B from le_rfl)
    have hcost : (packedOutput.exec mid).ticks + (N + 1 + N * N) + 1 ≤ cliqueWork.eval B := by
      change (packedOutput.exec mid).ticks ≤ mid.ticks + (chooseDigits.eval mid).2 +
        (12 * B + 71 + 3 * (3 * B + 1) ^ 2 + N * (N + 9) + N * N * (matrixCell.work.eval B + B + 7)) at hticks
      change _ ≤ (packedOnlineWork chooseDigits.work matrixCell.work).eval B
      omega
    have hC := setupOperandFactor_selected R hR r hr
    have hBound : B ≤ C * (len + 1) ^ (4 * R + 2) := by
      have h := cellOperandEnvelope_le (tableOperandCap r p.K p.L p.A p.codes) r p.K p.A R n p.hA
        (Nat.mul_pos (by omega) hn)
      dsimp only at h
      rw [show C = cellOperandFactor (tableOperandCap r p.K p.L p.A p.codes) r p.K p.A R from hC]
      apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n + 1 ≤ len + 1) _))
      simpa only [B, cellOperandCap, N, hlen, p.exactL] using h
    have hw := natPolynomial_eval_le_of_le_mul_pow cliqueWork hBound
    exact hcost.trans (hw.trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos len) (by unfold cliqueClockExponent; omega))))

/-- The packed online program with a uniform bound at every source-parameter ceiling. -/
noncomputable def cliqueReductionClock (R : ℕ) (hR : 2 ≤ R) :
    CliqueReductionClock R hR where
  factor := parameterCeiling (cliqueLocalFactor R hR)
  exponent := cliqueClockExponent R
  factor_computable := parameterCeiling_computable (cliqueLocalFactor_computable R hR)
  bounds x _ hk := (cliqueLocal_clock R hR x).trans
    (Nat.mul_le_mul_right _ (le_parameterCeiling _ hk))

end SubspaceClique
