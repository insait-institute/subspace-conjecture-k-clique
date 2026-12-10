module

public import SubspaceClique.EffectiveSetup
public import SubspaceClique.CellCorrect
public import SubspaceClique.ProgramOutput
public import SubspaceClique.RuntimeArithmetic

/-! The deterministic reduction on encoded Clique instances and its hardness consequences. -/

@[expose] public section

namespace SubspaceClique

open Complexity ReductionProgram

/-- The selected, certified table for a nontrivial source parameter. -/
structure SelectedProtocol (R : ℕ) (hR : 2 ≤ R) (r : ℕ) where
  q : ℕ
  K : ℕ
  L : ℕ
  A : ℕ
  codes : ProtocolCodes
  hA : 1 < A
  header : protocolSetup R hR r =
    [q, K, L, A, codes.1, codes.2.1, codes.2.2.1, codes.2.2.2]
  hq : 2 ≤ q
  exactK : K = q ^ R
  exactL : L = A ^ (2 * R + 1)
  certified : (decodeProtocol r K L A (Nat.zero_lt_of_lt hA) codes).Certified q

noncomputable def selectedProtocol (R : ℕ) (hR : 2 ≤ R) (r : ℕ) (hr : 2 ≤ r) :
    SelectedProtocol R hR r := Classical.choice (by
  obtain ⟨q, K, L, A, codes, hA, hhead, hq, _, hA', hK, hL, hcert⟩ :=
    protocolSetup_spec R hR r hr
  exact ⟨⟨q, K, L, A, codes, by omega, hhead, hq, hK, hL, hcert⟩⟩)

/-- The graph denoted by the deterministic reduction. -/
noncomputable def effectiveCliqueMap (R : ℕ) (hR : 2 ≤ R) (x : MatrixClique) : MatrixClique :=
  if ht : x.1 < 2 ∨ x.2.n = 0 then trivialCliqueInstance x.1 x.2.n
  else
    let p := selectedProtocol R hR x.1 (by omega)
    packedCliqueInstance _ p.certified x.2 (by omega) p.hA

def cliqueStage (R : ℕ) (hR : 2 ≤ R) : RamStage where
  setup := protocolSetup R hR
  setup_computable := protocolSetup_computable R hR
  command := onlineProgram

def cliqueInitialState (R : ℕ) (hR : 2 ≤ R) (x : MatrixClique) : RamState :=
  ⟨matrixCliqueEncoding.input x, protocolSetup R hR x.1, fun _ => 0, x.1, [], 0⟩

/-- The parameter ceiling can be computed without inspecting the graph. -/
def cliqueOutputCeiling (R : ℕ) (hR : 2 ≤ R) (r : ℕ) : ℕ :=
  max 2 ((protocolSetup R hR r)[1]?.getD 0)

theorem cliqueOutputCeiling_computable (R : ℕ) (hR : 2 ≤ R) :
    Computable (cliqueOutputCeiling R hR) := by
  have h := (Computable₂.comp Computable.list_getElem? (protocolSetup_computable R hR)
    (Computable.const 1))
  have hs : Computable (fun r => ((protocolSetup R hR r)[1]?).getD 0) := by
    exact Computable.option_getD h (Computable.const 0)
  exact (Primrec₂.to_comp Primrec.nat_max).comp (Computable.const _) hs

theorem effectiveCliqueMap_parameter (R : ℕ) (hR : 2 ≤ R) (x : MatrixClique) :
    (effectiveCliqueMap R hR x).1 ≤ cliqueOutputCeiling R hR x.1 := by
  unfold effectiveCliqueMap cliqueOutputCeiling
  split
  · exact le_max_left _ _
  · rename_i h
    let p := selectedProtocol R hR x.1 (by omega)
    change p.K ≤ _
    rw [p.header]
    exact le_max_right _ _

private theorem list_from_indices (w : List Bool) :
    ((List.range w.length).map fun i => w[i]?.getD false) = w := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem?_eq_getElem h₂]

/-- Every numbered matrix bit agrees with the cell evaluation at that position. -/
private theorem effective_cell_correct {r q K L A d : ℕ} (hA : 0 < A) (codes : ProtocolCodes)
    (hP : (decodeProtocol r K L A hA codes).Certified q) (M : GraphMatrix)
    (hn : 0 < M.n) (hd : r * M.n ≤ A ^ d) (s : RamState)
    (hinput : s.input = (r, M.word))
    (hsetup : s.setup = [q, K, L, A, codes.1, codes.2.1, codes.2.2.1, codes.2.2.2])
    (h0 : s.registers 0 = M.n) (h1 : s.registers 1 = d) (h2 : s.registers 2 = L ^ d)
    (h3 : s.registers 3 = K * L ^ d) (t : ℕ) (ht : t < (K * L ^ d) * (K * L ^ d)) :
    ((matrixCell.eval (s.write 6 t)).1 != 0) =
      (onlineMatrix _ hP M hn hd).bits[t]?.getD false := by
  let N := K * L ^ d
  let p : Fin N × Fin N := finProdFinEquiv.symm ⟨t, ht⟩
  have hp : (finProdFinEquiv p).val = t :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨t, ht⟩)
  let out := onlineMatrix _ hP M hn hd
  have hbit : out.bits[t]?.getD false =
      onlineAdjacency (decodeProtocol r K L A hA codes) M
        (packedVertexEquiv.symm p.1) (packedVertexEquiv.symm p.2) := by
    have hc := onlineMatrix_word_edgeBit _ hP M hn hd p.1 p.2
    have hw := GraphMatrix.word_edgeBit out p.1 p.2
    have hp' : p.2.val + N * p.1.val = t := hp
    change out.word[N + 1 + (p.2.val + N * p.1.val)]?.getD false = _ at hc
    change out.word[N + 1 + (p.2.val + N * p.1.val)]?.getD false =
      out.bits[(p.2.val + N * p.1.val)]?.getD false at hw
    rw [hp'] at hw hc
    exact hw.symm.trans hc
  rw [hbit]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne]
  have h := matrixCell_correct (d := d) hn hA hinput hsetup h0 h1 h2 h3 p.1 p.2
  change (matrixCell.eval (s.write 6 (p.2.val + N * p.1.val))).1 ≠ 0 ↔ _ at h
  rwa [show p.2.val + N * p.1.val = t from hp] at h

/-- The program produces the exact adjacency-matrix word of the reduction. -/
theorem effectiveCliqueMap_output (R : ℕ) (hR : 2 ≤ R) (x : MatrixClique) :
    ((cliqueStage R hR).run (matrixCliqueEncoding.input x)).1 =
      matrixCliqueEncoding.input (effectiveCliqueMap R hR x) := by
  let s := cliqueInitialState R hR x
  let mid := onlineBranchState s
  have hword : s.input.2 = x.2.word := rfl
  simp only [cliqueStage, RamStage.run]
  have hs : (⟨matrixCliqueEncoding.input x,
    protocolSetup R hR (matrixCliqueEncoding.input x).1, fun _ => 0,
    (matrixCliqueEncoding.input x).1, [], 0⟩ : RamState) = s := rfl
  rw [hs]
  rw [onlineProgram_eq_of_word s x.2 hword]
  obtain ⟨hinput, hsetup, h0, hrev, _⟩ := onlineBranchState_spec s x.2 hword
  change mid.input = s.input at hinput
  change mid.setup = s.setup at hsetup
  change mid.registers 0 = x.2.n at h0
  change mid.outputRev = [] at hrev
  by_cases ht : x.1 < 2 ∨ x.2.n = 0
  · rw [ite_eq_left (show s.input.1 < 2 ∨ x.2.n = 0 from ht)]
    have ⟨hp, hw, _⟩ := trivialOutput_spec mid
    change (trivialOutput.exec mid).outputParameter =
      (trivialCliqueInstance mid.input.1 (mid.registers 0)).1 at hp
    change (trivialOutput.exec mid).outputRev.reverse =
      mid.outputRev.reverse ++ (trivialCliqueInstance mid.input.1 (mid.registers 0)).2.word at hw
    rw [hinput, h0] at hp hw
    rw [hrev] at hw
    simp only [effectiveCliqueMap, dite_eq_left ht]
    exact Prod.ext hp hw
  · rw [ite_eq_right (show ¬ (s.input.1 < 2 ∨ x.2.n = 0) from ht)]
    have hr : 2 ≤ x.1 := by omega
    have hn : 0 < x.2.n := by omega
    let p := selectedProtocol R hR x.1 hr
    let A := p.A
    let d := onlineDigits A x.1 x.2.n p.hA
    let N := p.K * p.L ^ d
    let out := (packedCliqueInstance _ p.certified x.2 hn p.hA).2
    have hhead : mid.setup = [p.q,p.K,p.L,p.A,p.codes.1,p.codes.2.1,p.codes.2.2.1,p.codes.2.2.2] :=
      hsetup.trans p.header
    have hA : mid.setup[3]?.getD 0 = p.A := by simp [hhead]
    have hK : mid.setup[1]?.getD 0 = p.K := by simp [hhead]
    have hL : mid.setup[2]?.getD 0 = p.L := by simp [hhead]
    have hchoose : (chooseDigits.eval mid).1 = d := by
      rw [chooseDigits_value mid p.hA hA, hinput, h0]
      rfl
    let B := p.K + p.L + d + p.L ^ d + N + N * N
    have hprefix := packedMatrixState_spec mid hchoose hK hL (show p.K * p.L ^ d = N from rfl)
      (show p.K ≤ B by dsimp [B]; omega) (show p.L ≤ B by dsimp [B]; omega)
      (show d ≤ B by dsimp [B]; omega) (show p.L ^ d ≤ B by dsimp [B]; omega)
      (show N ≤ B by dsimp [B]; omega)
    obtain ⟨hinput', hsetup', h0', h1', h2', h3', _, _, _⟩ := hprefix
    let cell (t : ℕ) := out.bits[t]?.getD false
    let cellCost := (List.range (N * N)).foldl
      (fun a i => max a (matrixCell.eval ((packedMatrixState mid).write 6 i)).2) 0
    have hcellCost (t : ℕ) (ht : t < N * N) :
        (matrixCell.eval ((packedMatrixState mid).write 6 t)).2 ≤ cellCost := by
      have hfold (l : List ℕ) (a : ℕ) (t : ℕ) (ht : t ∈ l) :
          (matrixCell.eval ((packedMatrixState mid).write 6 t)).2 ≤
            l.foldl (fun a i => max a (matrixCell.eval ((packedMatrixState mid).write 6 i)).2) a := by
        induction l generalizing a with
        | nil => simp at ht
        | cons i l ih =>
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht'
          · have hself (l : List ℕ) (a : ℕ) :
                a ≤ l.foldl (fun a i => max a (matrixCell.eval ((packedMatrixState mid).write 6 i)).2) a := by
              induction l generalizing a with
              | nil => rfl
              | cons i l ih =>
                exact (le_max_left _ _).trans (ih _)
            exact (le_max_right _ _).trans (hself _ _)
          · exact ih _ ht'
      exact hfold _ _ _ (List.mem_range.mpr ht)
    have hcell (t : ℕ) (ht : t < N * N) :
        let v := matrixCell.eval ((packedMatrixState mid).write 6 t)
        (v.1 != 0) = cell t ∧ v.2 ≤ cellCost := by
      exact ⟨effective_cell_correct _ _ p.certified x.2 hn _ _
        (hinput'.trans (hinput.trans rfl)) (hsetup'.trans hhead) (h0'.trans h0)
        h1' h2' h3' _ ht, hcellCost t ht⟩
    obtain ⟨hp, hb, _⟩ := packedOutput_spec mid hchoose hK hL (show p.K * p.L ^ d = N from rfl)
      (show p.K ≤ B by dsimp [B]; omega) (show p.L ≤ B by dsimp [B]; omega)
      (show d ≤ B by dsimp [B]; omega) (show p.L ^ d ≤ B by dsimp [B]; omega)
      (show N ≤ B by dsimp [B]; omega) (show N * N ≤ B by dsimp [B]; omega)
      cell hcell
    rw [hrev] at hb
    have hb' : (List.range (N * N)).map cell = out.bits := by
      rw [← show out.bits.length = N * N from out.length_bits]
      exact list_from_indices out.bits
    simp only [List.reverse_nil, List.nil_append, hb'] at hb
    simp only [effectiveCliqueMap, dite_eq_right ht]
    exact Prod.ext hp hb

/-- The source is exact Clique in the explicit matrix encoding. -/
def matrixCliqueProblem : PromiseProblem MatrixClique :=
  PromiseProblem.decision matrixCliqueEncoding matrixCliqueYes

/-- Polynomial-gap Clique with the paper's yes and no promises. -/
def matrixGapProblem (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) : PromiseProblem MatrixClique where
  encoding := matrixCliqueEncoding
  yes := matrixGapYes
  no := matrixGapNo ε
  disjoint := by
    rintro ⟨K, M⟩ ⟨hy, hn⟩
    have he : M.graph.cliqueNum = K := hy.2
    have hlt : (K : ℝ) < (K : ℝ) ^ ε := he ▸ hn.2
    by_cases hK : K = 0
    · simp [hK, Real.zero_rpow hε.ne'] at hlt
    · have hK' : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      exact hlt.not_ge (by simpa using Real.rpow_le_rpow_of_exponent_le hK' hε')

theorem effectiveCliqueMap_correct {ε : ℝ} (hε : 0 < ε) (R : ℕ) (hR : 2 ≤ R)
    (hgap : 1 < (R : ℝ) * ε) (x : MatrixClique) :
    let out := effectiveCliqueMap R hR x
    (matrixCliqueYes x → matrixGapYes out) ∧ (¬ matrixCliqueYes x → matrixGapNo ε out) := by
  by_cases ht : x.1 < 2 ∨ x.2.n = 0
  · simp only [effectiveCliqueMap, dite_eq_left ht]
    obtain ⟨hcol, hy, hn⟩ := trivialCliqueInstance_correct hε x.2 ht
    exact ⟨fun h => ⟨hcol, hy h⟩, fun h => ⟨hcol, hn h⟩⟩
  · simp only [effectiveCliqueMap, dite_eq_right ht]
    have hr : 2 ≤ x.1 := by omega
    have hn : 0 < x.2.n := by omega
    let p := selectedProtocol R hR x.1 hr
    let out := packedCliqueInstance _ p.certified x.2 hn p.hA
    obtain ⟨hcol, hy, hno⟩ := packedCliqueInstance_correct _ p.certified x.2 hn p.hA
      (by have := p.hq; omega) hr
    refine ⟨fun h => ⟨hcol, hy h⟩, fun h => ⟨hcol, ?_⟩⟩
    have hle : (out.2.graph.cliqueNum : ℝ) ≤ p.q := by
      exact_mod_cast hno (Nat.lt_of_not_ge h)
    have hlt : (p.q : ℝ) < ((p.q ^ R : ℕ) : ℝ) ^ ε :=
      polynomial_gap_bound (by have := p.hq; omega) hgap
    change (out.2.graph.cliqueNum : ℝ) < (p.K : ℝ) ^ ε
    rw [p.exactK]
    exact hle.trans_lt hlt

/-- The executable variant has the same vertex-bound degree as the array of local labels. -/
theorem effectiveCliqueMap_size (R : ℕ) (hR : 2 ≤ R) (x : MatrixClique) :
    let setup := protocolSetup R hR x.1
    let K := setup[1]?.getD 0
    let A := setup[3]?.getD 0
    (effectiveCliqueMap R hR x).2.n ≤
      2 + (K * (A * x.1) ^ (2 * R + 1)) * x.2.n ^ (2 * R + 1) := by
  by_cases ht : x.1 < 2 ∨ x.2.n = 0
  · simp only [effectiveCliqueMap, dite_eq_left ht]
    exact Nat.le_add_right _ _
  · simp only [effectiveCliqueMap, dite_eq_right ht]
    have hr : 2 ≤ x.1 := by omega
    have hn : 0 < x.2.n := by omega
    let p := selectedProtocol R hR x.1 hr
    let out := packedCliqueInstance _ p.certified x.2 hn p.hA
    have hsize :
        out.2.n ≤ (p.K * (p.A * x.1) ^ (2 * R + 1)) * x.2.n ^ (2 * R + 1) := by
      let P := decodeProtocol x.1 p.K p.L p.A (Nat.zero_lt_of_lt p.hA) p.codes
      have h := packedCliqueInstance_n P p.certified x.2 hn p.hA
      change out.2.n = p.K * p.L ^ onlineDigits p.A x.1 x.2.n p.hA at h
      rw [h, p.exactL, ← pow_mul, mul_comm (2 * R + 1), pow_mul, mul_assoc, ← mul_pow,
        mul_assoc]
      exact Nat.mul_le_mul_left p.K (Nat.pow_le_pow_left (onlineDigits_capacity_le p.A x.1
        x.2.n p.hA (Nat.mul_pos (by omega) hn)) _)
    have hK : (protocolSetup R hR x.1)[1]?.getD 0 = p.K := by simp [p.header]
    have hA : (protocolSetup R hR x.1)[3]?.getD 0 = p.A := by simp [p.header]
    rw [hK, hA]
    exact hsize.trans (Nat.le_add_left _ _)

/-- A computable polynomial clock for the certified online construction. -/
structure CliqueReductionClock (R : ℕ) (hR : 2 ≤ R) where
  factor : ℕ → ℕ
  exponent : ℕ
  factor_computable : Computable factor
  bounds : ∀ (x : MatrixClique) k, x.1 ≤ k →
    ((cliqueStage R hR).run (matrixCliqueEncoding.input x)).2 ≤
      factor k * (x.2.word.length + 1) ^ exponent

/-- Any computable parameter-only work charge can be added to the online clock.
Taking a computable ceiling over the allowed parameter values preserves the exponent. -/
theorem cliqueClock_with_setup_charge {R : ℕ} {hR : 2 ≤ R}
    (clock : CliqueReductionClock R hR) (setupCharge : ℕ → ℕ)
    (hsetup : Computable setupCharge) :
    ∃ factor : ℕ → ℕ, Computable factor ∧
      ∀ (x : MatrixClique) k, x.1 ≤ k →
        setupCharge x.1 + ((cliqueStage R hR).run (matrixCliqueEncoding.input x)).2 ≤
          factor k * (x.2.word.length + 1) ^ clock.exponent := by
  let f (k : ℕ) := parameterCeiling setupCharge k + clock.factor k
  refine ⟨f, (Primrec₂.to_comp Primrec.nat_add).comp
    (parameterCeiling_computable hsetup) clock.factor_computable, ?_⟩
  intro x k hk
  have hW : 1 ≤ (x.2.word.length + 1) ^ clock.exponent :=
    Nat.one_le_pow _ _ (by omega)
  have hsetup' : setupCharge x.1 ≤
      parameterCeiling setupCharge k * (x.2.word.length + 1) ^ clock.exponent :=
    (le_parameterCeiling _ hk).trans (by
      have h := Nat.mul_le_mul_left (parameterCeiling setupCharge k) hW
      simpa only [Nat.mul_one] using h)
  rw [show f k = parameterCeiling setupCharge k + clock.factor k from rfl, Nat.add_mul]
  exact Nat.add_le_add hsetup' (clock.bounds x k hk)

/-- The uniform parameter search has an exact executable setup trace. Its computable
bounded-evaluator fuel plus the online RAM work still have the same polynomial exponent.
The fuel is the bound for `Nat.Partrec.Code.evaln`, in the units of that evaluator. -/
theorem totalHybridRuntime_of_clock {R : ℕ} {hR : 2 ≤ R}
    (clock : CliqueReductionClock R hR) :
    ∃ (code : Nat.Partrec.Code) (fuel factor : ℕ → ℕ),
      Computable fuel ∧ Computable factor ∧
      (∀ r, code.evaln (fuel r) r = some (Encodable.encode (protocolSetup R hR r))) ∧
      ∀ (x : MatrixClique) k, x.1 ≤ k →
        fuel x.1 + ((cliqueStage R hR).run (matrixCliqueEncoding.input x)).2 ≤
          factor k * (x.2.word.length + 1) ^ clock.exponent := by
  obtain ⟨code, fuel, hFuel, htrace⟩ := (cliqueStage R hR).exists_setup_trace
  obtain ⟨factor, hf, hbound⟩ := cliqueClock_with_setup_charge clock fuel hFuel
  exact ⟨code, fuel, factor, hFuel, hf, htrace, hbound⟩

/-- Once the explicit program clock is bounded, its mathematical graph guarantees
give the deterministic FPT promise reduction. -/
noncomputable def certifiedMatrixGapReduction {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    {R : ℕ} (hR : 2 ≤ R) (hgap : 1 < (R : ℝ) * ε) (clock : CliqueReductionClock R hR) :
    FPTReduction matrixCliqueProblem (matrixGapProblem ε hε hε') where
  map := effectiveCliqueMap R hR
  algorithm :=
    { program := .single (cliqueStage R hR)
      factor := clock.factor
      exponent := clock.exponent
      parameterBound := parameterCeiling (cliqueOutputCeiling R hR)
      factor_computable := clock.factor_computable
      parameterBound_computable := parameterCeiling_computable (cliqueOutputCeiling_computable R hR)
      output := effectiveCliqueMap_output R hR
      time := clock.bounds
      bound_parameter := fun x _ hk =>
        (effectiveCliqueMap_parameter R hR x).trans (le_parameterCeiling _ hk) }
  maps_yes x h := (effectiveCliqueMap_correct hε R hR hgap x).1 h
  maps_no x h := (effectiveCliqueMap_correct hε R hR hgap x).2 h

theorem matrixGap_w1Hard_of_clock {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    {R : ℕ} (hR : 2 ≤ R) (hgap : 1 < (R : ℝ) * ε) (clock : CliqueReductionClock R hR) :
    W1Hard matrixCliqueProblem (matrixGapProblem ε hε hε') :=
  w1Hard_of_clique_reduction (certifiedMatrixGapReduction hε hε' hR hgap clock)

theorem matrixClique_problem_yes_fixed : matrixCliqueProblem.yes (2, trivialMatrix true) := by
  change 2 ≤ (trivialMatrix true).graph.cliqueNum
  rw [trivialMatrix_graph_true, SimpleGraph.cliqueNum_top]
  change 2 ≤ Nat.card (Fin 2)
  simp

theorem matrixClique_problem_no_fixed : matrixCliqueProblem.no (2, trivialMatrix false) := by
  change ¬ 2 ≤ (trivialMatrix false).graph.cliqueNum
  rw [trivialMatrix_graph_false]
  change ¬ 2 ≤ (⊥ : SimpleGraph (Fin 2)).cliqueNum
  simp

/-- In the standard Clique-closure characterization, an FPT algorithm for the
gap problem would make W[1] and FPT coincide on all total decision problems. -/
theorem matrixGap_solver_collapse_of_hardness {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hard : W1Hard matrixCliqueProblem (matrixGapProblem ε hε hε'))
    (solve : InFPT (matrixGapProblem ε hε hε')) {α : Type}
    (P : PromiseProblem α) (hP : P.IsTotal) :
    W1 matrixCliqueProblem P ↔ InFPT P :=
  w1_iff_inFPT_of_hardness hP matrixClique_problem_yes_fixed matrixClique_problem_no_fixed hard solve

end SubspaceClique
