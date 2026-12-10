module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SubspaceClique.FiniteField
public import SubspaceClique.Projective

/-!
# The subspace conjecture

The affine construction of Theorem 1.2 gives coordinate recovery above the field-size
threshold. Projectivizing over a common fixed field gives recovery even at the
inclusive threshold `K^(1/d)`, for every dimension bound `d ≥ 2`.
-/

@[expose] public section

namespace SubspaceClique

open scoped LinearAlgebra.Projectivization

/-- The subspace conjecture with prescribed constants `d` and `p`.
Each coordinate may use a different pair of sites from the surviving set. -/
def SubspaceProperty (d p : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : ℕ)
      (U : Fin K → Submodule F (Fin m → F)),
      m ^ 2 ≤ K ∧ (∀ x, Module.finrank F (U x) ≤ d) ∧
      ∀ S : Finset (Fin K), (K : ℝ) ^ (1 - (p : ℝ)⁻¹) ≤ (S.card : ℝ) →
        ∀ i : Fin m, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Pi.single i 1 ∈ U x ⊔ U y

/-- The subspace conjecture of Section 1. -/
def SubspaceConjecture : Prop :=
  ∃ d p : ℕ, 1 ≤ d ∧ 2 ≤ p ∧ SubspaceProperty d p

/-- Raising the conjecture's threshold inequality to the positive power `p`
yields an equivalent comparison of natural numbers. -/
theorem threshold_iff_pow_le {K n p : ℕ} (hp : 1 ≤ p) :
    (K : ℝ) ^ (1 - (p : ℝ)⁻¹) ≤ (n : ℝ) ↔ K ^ (p - 1) ≤ n ^ p := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hK _) hn hpos,
    ← Real.rpow_mul hK, Real.rpow_natCast]
  rw [show (1 - (p : ℝ)⁻¹) * (p : ℝ) = ((p - 1 : ℕ) : ℝ) by
    rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne', Nat.cast_sub hp, Nat.cast_one],
    Real.rpow_natCast]
  exact_mod_cast (Iff.rfl : K ^ (p - 1) ≤ n ^ p ↔ K ^ (p - 1) ≤ n ^ p)

/-- Theorem 1.2, with the order of the field specified by the construction. -/
theorem two_site_coordinate_recovery_with_order (m R Q : ℕ)
    (hm : 1 ≤ m) (_hR : 2 ≤ R) (_hQ : 2 ≤ Q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2),
      Fintype.card F = fieldOrder m R Q ∧ Q ≤ Fintype.card F ∧
        ∃ U : (Fin R → F) → Submodule F (Fin m → F),
          (∀ x, Module.finrank F (U x) ≤ R) ∧
          ∀ S : Finset (Fin R → F), Fintype.card F < S.card →
            ∀ i : Fin m, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Pi.single i 1 ∈ U x ⊔ U y := by
  obtain ⟨F, field, fintype, charP, hcard, hQ, ⟨D⟩⟩ :=
    exists_coordinateAutomorphisms_with_order m R Q hm
  let : Field F := field
  let : Fintype F := fintype
  let : CharP F 2 := charP
  exact ⟨F, field, fintype, charP, hcard, hQ, siteSubspace D.σ,
    siteSubspace_finrank_le D.σ, siteSubspace_recover D.a D.σ D.orbit_inv_injective D.fixes_inv_orbit⟩

/-- Theorem 1.2, two-site coordinate recovery. -/
theorem two_site_coordinate_recovery (m R Q : ℕ) (hm : 1 ≤ m) (hR : 2 ≤ R) (hQ : 2 ≤ Q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2),
      Q ≤ Fintype.card F ∧ ∃ U : (Fin R → F) → Submodule F (Fin m → F),
        (∀ x, Module.finrank F (U x) ≤ R) ∧
        ∀ S : Finset (Fin R → F), Fintype.card F < S.card →
          ∀ i : Fin m, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Pi.single i 1 ∈ U x ⊔ U y := by
  obtain ⟨F, field, fintype, charP, _, hQcard, hrec⟩ :=
    two_site_coordinate_recovery_with_order m R Q hm hR hQ
  exact ⟨F, field, fintype, charP, hQcard, hrec⟩

private theorem projective_gap_card {q c N K R : ℕ} (hc : 2 ≤ c) (hN : 2 ≤ N)
    (hq : q = N * c + 1) (hR : 2 ≤ R) (hK : q ^ R = K * c + 1) :
    (N + 1) ^ R < K := by
  have hBq : N + 1 ≤ q := by
    rw [hq]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
  have hbase : (N + 1) ^ 2 * c + 1 < q ^ 2 := by
    have hc' : 0 < c := by omega
    have hN' : 1 < N ^ 2 := Nat.one_lt_pow (by decide) (by omega)
    have hlt : N ^ 2 * c + c < (N * c) ^ 2 := by
      calc
        N ^ 2 * c + c < N ^ 2 * c + N ^ 2 * c :=
          Nat.add_lt_add_left (by simpa using Nat.mul_lt_mul_of_pos_right hN' hc') _
        _ = N ^ 2 * (2 * c) := by ring
        _ ≤ N ^ 2 * c ^ 2 := by
          exact Nat.mul_le_mul_left _ (by simpa [pow_two] using Nat.mul_le_mul_right c hc)
        _ = (N * c) ^ 2 := by rw [mul_pow]
    rw [hq]
    calc
      (N + 1) ^ 2 * c + 1 = N ^ 2 * c + c + (2 * N * c + 1) := by ring
      _ < (N * c) ^ 2 + (2 * N * c + 1) := Nat.add_lt_add_right hlt _
      _ = (N * c + 1) ^ 2 := by ring
  have hstep (n : ℕ) (hn : (N + 1) ^ n * c + 1 < q ^ n) :
      (N + 1) ^ (n + 1) * c + 1 < q ^ (n + 1) := by
    rw [pow_succ, pow_succ]
    calc
      (N + 1) ^ n * (N + 1) * c + 1
        ≤ ((N + 1) ^ n * c + 1) * (N + 1) := by
          rw [add_mul, one_mul, mul_right_comm ((N + 1) ^ n)]
          exact Nat.add_le_add_left (by omega) _
      _ < q ^ n * (N + 1) := Nat.mul_lt_mul_of_pos_right hn (Nat.succ_pos N)
      _ ≤ q ^ n * q := Nat.mul_le_mul_left _ hBq
  have hR' : (N + 1) ^ R * c + 1 < q ^ R :=
    Nat.le_induction hbase (fun n _ => hstep n) R hR
  rw [hK] at hR'
  exact lt_of_not_ge fun h => (Nat.add_le_add_right (Nat.mul_le_mul_right c h) 1).not_gt hR'

private theorem projective_card_ge {q b K R M : ℕ} (hb : 2 ≤ b) (hq : M * b ≤ q)
    (hR : 1 ≤ R) (hK : q ^ R = K * (b - 1) + 1) :
    M ≤ K := by
  by_contra! h
  have hM : 0 < M := by omega
  have hq0 : 0 < q := (Nat.mul_pos hM (by omega)).trans_le hq
  have hqR : q ≤ q ^ R := by
    simpa using Nat.pow_le_pow_right hq0 hR
  have : q ^ R < M * b := by
    rw [hK]
    calc
      K * (b - 1) + 1 ≤ (K + 1) * (b - 1) := by
        rw [add_mul, one_mul]
        exact Nat.add_le_add_left (by omega) _
      _ ≤ M * (b - 1) := Nat.mul_le_mul_right _ (by omega)
      _ < M * b := Nat.mul_lt_mul_of_pos_left (by omega) hM
  exact this.not_ge (hq.trans hqR)

private theorem projective_eval_lines_ge_two {q b N : ℕ} (hb : 3 ≤ b) (hq : 2 * b ≤ q)
    (he : q = N * (b - 1) + 1) : 2 ≤ N := by
  by_contra! h
  have h' : N * (b - 1) + 1 ≤ 1 * (b - 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  omega

private theorem evaluation_bound_lt_of_rpow {B K d n : ℕ} {a : ℝ} (hd : 0 < d)
    (hgap : B ^ d < K) (ha : (d : ℝ)⁻¹ ≤ a) (hn : (K : ℝ) ^ a ≤ n) : B < n := by
  have hK : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn' := (Real.rpow_le_rpow_of_exponent_le hK ha).trans hn
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg K) _) hn' hd'.le
  rw [← Real.rpow_mul (Nat.cast_nonneg K), inv_mul_cancel₀ hd'.ne', Real.rpow_one,
    Real.rpow_natCast] at hp
  have hpn : K ≤ n ^ d := by exact_mod_cast hp
  by_contra! h
  exact (hgap.trans_le hpn).not_ge (Nat.pow_le_pow_left h d)

private theorem inv_dim_le_survival_exponent {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) :
    (d : ℝ)⁻¹ ≤ 1 - (p : ℝ)⁻¹ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hD := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hd'
  have hP := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp'
  norm_num at hD hP
  linarith

/-- Projective coordinate recovery over a finite base field of at least three elements.
There are exactly `(q^d - 1) / (b - 1)` sites, where `q` is the extension order and `b`
is the base-field order. The number `B` of evaluation classes satisfies `B^d < K`,
so recovery already holds at the inclusive threshold `K^(1/d)`. -/
theorem exists_projective_subspace_system_over (k : Type*) [Field k] [Fintype k]
    (hk : 3 ≤ Fintype.card k) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (d M Q : ℕ) (hd : 2 ≤ d) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F),
      Q ≤ Fintype.card F ∧
        ∃ (K B : ℕ) (U : Fin K → Submodule F (ι → F)),
          M ≤ K ∧ Fintype.card F ^ d = K * (Fintype.card k - 1) + 1 ∧
          Fintype.card F + (Fintype.card k - 2) = B * (Fintype.card k - 1) ∧ B ^ d < K ∧
          (∀ x, Module.finrank F (U x) ≤ d) ∧
          ∀ S : Finset (Fin K), B < S.card →
            ∀ i : ι, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Pi.single i 1 ∈ U x ⊔ U y := by
  classical
  let b := Fintype.card k
  let m := Fintype.card ι
  let L := max Q (max (2 * b) (M * b))
  have hm : 0 < max m 1 := by omega
  obtain ⟨F, field, fintype, alg, _, hQ, C, hfixBase⟩ :=
    exists_coordinateAutomorphisms_over_with_fixed_base k (max m 1) d L hm
  let : Field F := field
  let : Fintype F := fintype
  let : Algebra k F := alg
  let q := Fintype.card F
  have hQq : Q ≤ q := (le_max_left ..).trans hQ
  have hqLarge : 2 * b ≤ q :=
    (le_trans (le_max_left ..) (le_max_right Q _)).trans hQ
  have hqM : M * b ≤ q :=
    (le_trans (le_max_right ..) (le_max_right Q _)).trans hQ
  let j : ι ↪ Fin (max m 1) :=
    (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb (le_max_left m 1))
  let a := C.a ∘ j
  let σ := C.σ ∘ j
  let : Fintype (ProjectiveSites k F d) := Fintype.ofFinite _
  let K := Fintype.card (ProjectiveSites k F d)
  let e : Fin K ≃ ProjectiveSites k F d := (Fintype.equivFin _).symm
  let B := Nat.card (ProjectiveEvaluations k F)
  let N := Nat.card (Projectivization k F)
  have heval : q = N * (b - 1) + 1 := by
    simpa only [q, b, N, Nat.card_eq_fintype_card (α := k), Nat.card_eq_fintype_card (α := F)]
      using Projectivization.card' k F
  have hK : q ^ d = K * (b - 1) + 1 := by
    simpa only [q, b, K, Nat.card_eq_fintype_card] using card_projectiveSites k F d
  have hB : B = N + 1 := card_projectiveEvaluations k F
  have hEvalCount : q + (b - 2) = B * (b - 1) := by
    simpa only [q, b, B, Nat.card_eq_fintype_card (α := k), Nat.card_eq_fintype_card (α := F)]
      using card_projectiveEvaluations_balance k F
  have hN := projective_eval_lines_ge_two hk hqLarge heval
  have hBc : B ^ d < K := hB ▸ projective_gap_card (by omega) hN heval hd hK
  refine ⟨F, field, fintype, alg, hQq, K, B, projectiveSiteSubspace k σ ∘ e,
    projective_card_ge (by omega) hqM (by omega) hK, hK, hEvalCount, hBc,
    fun x => projectiveSiteSubspace_finrank_le k σ (e x), ?_⟩
  intro S hS i
  let T := S.map e.toEmbedding
  have hT : B < T.card := by simpa [T] using hS
  have hbase (i : ι) (u : k) : σ i (algebraMap k F u) = algebraMap k F u :=
    hfixBase (j i) u
  have horbit (i : ι) :
      Function.Injective (fun t : Fin d => ((σ i).symm ^ (t : ℕ)) (a i)) :=
    C.orbit_inv_injective (j i)
  have hfix (i l : ι) (hil : l ≠ i) (n : ℕ) :
      σ l (((σ i).symm ^ n) (a i)) = ((σ i).symm ^ n) (a i) :=
    C.fixes_inv_orbit (j i) (j l) (j.injective.ne hil) n
  obtain ⟨x, hx, y, hy, hxy, hi⟩ :=
    projectiveSiteSubspace_recover k a σ hbase horbit hfix T hT i
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  exact ⟨u, hu, v, hv, fun huv => hxy (congrArg e huv), hi⟩

/-- For any finite base field and any finite coordinate type, a finite extension admits
arbitrarily many sites of dimension at most `d`, with two-site coordinate recovery
at every survivor exponent `a ≥ 1/d`. Both minimum sizes `M` and `Q` are arbitrary. -/
theorem exists_subspace_system_over (k : Type*) [Field k] [Fintype k]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (d M Q : ℕ) (hd : 2 ≤ d)
    {a : ℝ} (ha : (d : ℝ)⁻¹ ≤ a) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F),
      Q ≤ Fintype.card F ∧ ∃ (K : ℕ) (U : Fin K → Submodule F (ι → F)),
        M ≤ K ∧ (∀ x, Module.finrank F (U x) ≤ d) ∧
        ∀ S : Finset (Fin K), (K : ℝ) ^ a ≤ (S.card : ℝ) →
          ∀ i : ι, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Pi.single i 1 ∈ U x ⊔ U y := by
  obtain ⟨l, fieldL, fintypeL, algL, hl⟩ := exists_finite_extension_card_ge_three k
  let : Field l := fieldL
  let : Fintype l := fintypeL
  let : Algebra k l := algL
  obtain ⟨F, field, fintype, alg, hQ, K, B, U, hK, _, _, hgap, hdim, hrec⟩ :=
    exists_projective_subspace_system_over l hl ι d M Q hd
  let : Field F := field
  let : Fintype F := fintype
  let : Algebra l F := alg
  let algK : Algebra k F := ((algebraMap l F).comp (algebraMap k l)).toAlgebra
  exact ⟨F, field, fintype, algK, hQ, K, U, hK, hdim, fun S hS =>
    hrec S (evaluation_bound_lt_of_rpow (by omega) hgap ha hS)⟩

/-- The extension field and site count can be chosen uniformly for any collection
of target vectors in a vector space over the extension. The target vectors can be
linearly dependent, and the ambient space can be infinite-dimensional. -/
theorem exists_subspace_system_for_targets_over (k : Type*) [Field k] [Fintype k]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (d M Q : ℕ) (hd : 2 ≤ d)
    {a : ℝ} (ha : (d : ℝ)⁻¹ ≤ a) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F),
      Q ≤ Fintype.card F ∧ ∃ K : ℕ, M ≤ K ∧
        ∀ (V : Type*) [AddCommGroup V] [Module F V] (target : ι → V),
          ∃ U : Fin K → Submodule F V, (∀ x, Module.finrank F (U x) ≤ d) ∧
            ∀ S : Finset (Fin K), (K : ℝ) ^ a ≤ (S.card : ℝ) →
              ∀ i : ι, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ target i ∈ U x ⊔ U y := by
  obtain ⟨F, field, fintype, alg, hQ, K, U, hK, hdim, hrec⟩ :=
    exists_subspace_system_over k ι d M Q hd ha
  let : Field F := field
  refine ⟨F, field, fintype, alg, hQ, K, hK, ?_⟩
  intro V _ _ target
  exact coordinate_recovery_for_targets U d (fun S => (K : ℝ) ^ a ≤ (S.card : ℝ))
    hdim hrec target

/-- All dimension bounds `d ≥ 2` and all survival parameters `p ≥ 2` suffice. -/
theorem subspaceProperty_of_two_le {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) :
    SubspaceProperty d p := by
  intro m _
  obtain ⟨F, field, fintype, _, _, K, U, hK, hdim, hrec⟩ :=
    exists_subspace_system_over (ZMod 2) (Fin m) d (m ^ 2) 2 hd
      (inv_dim_le_survival_exponent hd hp)
  exact ⟨F, field, fintype, K, U, hK, hdim, hrec⟩

/-- Two dimensions suffice even at the inclusive square-root threshold. -/
theorem subspaceProperty_two_two : SubspaceProperty 2 2 :=
  subspaceProperty_of_two_le le_rfl le_rfl

/-- The parameter choice in the paper. -/
theorem subspaceProperty_two_three : SubspaceProperty 2 3 :=
  subspaceProperty_of_two_le le_rfl (by decide)

/-- The paper's subspace conjecture holds. -/
theorem subspace_conjecture : SubspaceConjecture :=
  ⟨2, 2, by decide, by decide, subspaceProperty_two_two⟩

end SubspaceClique
