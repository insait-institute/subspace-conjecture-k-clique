module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import SubspaceClique.Conjecture

/-!
# The obstruction for one-dimensional sites

A finite partition argument takes the place of the entropy estimate in Section
3.1. At each step of a coordinate refinement, keep the largest refined cell
of every previous cell. The arithmetic-geometric mean inequality guarantees
that at least one step keeps enough of the original sites.
-/

public section

namespace SubspaceClique

open scoped BigOperators

section Selection

variable {α β : Type*} {s : ℕ}

private def prefixValues (f : α → Fin s → β) (k : ℕ) (x : α) (j : Fin s) : Option β :=
  if j.val < k then some (f x j) else none

private theorem prefix_eq_iff (f : α → Fin s → β) (k : ℕ) (x y : α) :
    prefixValues f k x = prefixValues f k y ↔ ∀ j : Fin s, j.val < k → f x j = f y j := by
  constructor
  · intro h j hj
    simpa [prefixValues, hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : j.val < k
    · simp [prefixValues, hj, h j hj]
    · simp [prefixValues, hj]

private theorem prefix_eq_of_succ_eq (f : α → Fin s → β) (k : ℕ) {x y : α}
    (h : prefixValues f (k + 1) x = prefixValues f (k + 1) y) : prefixValues f k x = prefixValues f k y :=
  (prefix_eq_iff f k x y).mpr fun j hj =>
    (prefix_eq_iff f (k + 1) x y).mp h j (by omega)

/-- One step of coordinate refinement retains at least `N ^ (1 - 1/s)`
indices, keeping just one value of that coordinate in each prefix class. -/
private theorem exists_large_prefix_selection [Fintype α] [Nonempty α]
    (f : α → Fin s → β) (hs : 0 < s) :
    ∃ (i : Fin s) (S : Finset α),
      (Fintype.card α : ℝ) ^ (1 - (s : ℝ)⁻¹) ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ j : Fin s, j < i → f x j = f y j) → f x i = f y i := by
  classical
  let cell (k : ℕ) (p : Fin s → Option β) : Finset α :=
    Finset.univ.filter (fun x => prefixValues f k x = p)
  let size (k : ℕ) (x : α) : ℝ := ((cell k (prefixValues f k x)).card : ℝ)
  have hcell (k : ℕ) (x : α) : x ∈ cell k (prefixValues f k x) := by simp [cell]
  have hsize (k : ℕ) (x : α) : 0 < size k x := by
    change 0 < ((cell k (prefixValues f k x)).card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨x, hcell k x⟩
  let N : ℝ := Fintype.card α
  have hN : 0 < N := by
    change 0 < (Fintype.card α : ℝ)
    exact_mod_cast Fintype.card_pos (α := α)
  have hprefix0 (x : α) : prefixValues f 0 x = fun _ => none := by
    funext j
    simp [prefixValues]
  have hsize0 (x : α) : size 0 x = N := by simp [N, size, cell, hprefix0]
  have hmax (k : ℕ) (p : Fin s → Option β) : ∃ a : α, (cell k p).Nonempty →
      a ∈ cell k p ∧ ∀ x ∈ cell k p, size (k + 1) x ≤ size (k + 1) a := by
    by_cases h : (cell k p).Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (cell k p) (size (k + 1)) h
      exact ⟨a, fun _ => ⟨ha, hmax⟩⟩
    · exact ⟨Classical.arbitrary α, fun hp => (h hp).elim⟩
  choose a ha using hmax
  let S (i : Fin s) : Finset α := Finset.univ.filter (fun x =>
    prefixValues f (i.val + 1) x = prefixValues f (i.val + 1) (a i (prefixValues f i x)))
  let ratio (i : Fin s) (x : α) : ℝ := size (i.val + 1) x / size i x
  let chosen (i : Fin s) (x : α) : ℝ := size (i.val + 1) (a i (prefixValues f i x)) / size i x
  have hle (i : Fin s) (x : α) : ratio i x ≤ chosen i x := by
    apply div_le_div_of_nonneg_right _ (hsize i x).le
    exact (ha i (prefixValues f i x) ⟨x, hcell i x⟩).2 x (hcell i x)
  have hsum (i : Fin s) : ∑ x : α, chosen i x = (S i).card := by
    let P := Finset.univ.image (prefixValues f i.val)
    have hmap (x : α) : prefixValues f i x ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => hmap x),
      Finset.card_eq_sum_card_fiberwise (fun x _ => hmap x), Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hp
    have hzmem : z ∈ cell i p := by simpa [cell] using hz
    have hap := (ha i p ⟨z, hzmem⟩).1
    have hpa : prefixValues f i (a i p) = p := by simpa [cell] using hap
    have hfiber : (S i).filter (fun x => prefixValues f i x = p) =
        cell (i.val + 1) (prefixValues f (i.val + 1) (a i p)) := by
      ext x
      simp only [S, cell, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hxp⟩
        simpa [hxp] using hx
      · intro hx
        have hxp := (prefix_eq_of_succ_eq f i.val hx).trans hpa
        exact ⟨by simpa [hxp] using hx, hxp⟩
    rw [hfiber]
    change (∑ x ∈ cell i p, chosen i x) = size (i.val + 1) (a i p)
    calc
      _ = ∑ _x ∈ cell i p, size (i.val + 1) (a i p) / (cell i p).card := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxp : prefixValues f i x = p := by simpa [cell] using hx
        simp [chosen, size, hxp]
      _ = _ := by
        have hp0 : ((cell i p).card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr ⟨z, hzmem⟩).ne'
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hp0
  have hprod (x : α) : (∏ i : Fin s, ratio i x) = size s x / N := by
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => size (k + 1) x / size k x)]
    let g (k : ℕ) : ℝˣ := Units.mk0 (size k x) (hsize k x).ne'
    have hunit := congrArg (fun t : ℝˣ => (t : ℝ)) (Finset.prod_range_div g s)
    simpa [g, hsize0] using hunit
  have hNinv (x : α) : N⁻¹ ≤ ∏ i : Fin s, ratio i x := by
    rw [hprod, ← one_div]
    apply div_le_div_of_nonneg_right _ hN.le
    change (1 : ℝ) ≤ ((cell s (prefixValues f s x)).card : ℝ)
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hcell s x⟩ : 1 ≤ _)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have havg (x : α) : (s : ℝ) * (N⁻¹) ^ (s : ℝ)⁻¹ ≤ ∑ i : Fin s, chosen i x := by
    have hgm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin s => 1)
      (fun i => ratio i x) (fun _ _ => zero_le_one) (by simpa using hsR)
      (fun i _ => div_nonneg (hsize _ _).le (hsize _ _).le)
    have hrpow := Real.rpow_le_rpow (inv_nonneg.mpr hN.le) (hNinv x) (inv_nonneg.mpr hsR.le)
    have hle' : (N⁻¹) ^ (s : ℝ)⁻¹ ≤ (∑ i : Fin s, ratio i x) / (s : ℝ) :=
      hrpow.trans (by simpa using hgm)
    have hmul : (s : ℝ) * (N⁻¹) ^ (s : ℝ)⁻¹ ≤ ∑ i : Fin s, ratio i x := by
      simpa [mul_comm] using (le_div_iff₀ hsR).mp hle'
    exact hmul.trans (Finset.sum_le_sum fun i _ => hle i x)
  have hrpow : N * (N⁻¹) ^ (s : ℝ)⁻¹ = N ^ (1 - (s : ℝ)⁻¹) := by
    rw [Real.inv_rpow hN.le, Real.rpow_sub hN, Real.rpow_one, div_eq_mul_inv]
  have htotal : (s : ℝ) * N ^ (1 - (s : ℝ)⁻¹) ≤ ∑ i : Fin s, ((S i).card : ℝ) := by
    have htotal := Finset.sum_le_sum (s := Finset.univ) (fun x _ => havg x)
    rw [Finset.sum_comm] at htotal
    simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
    simpa [← hrpow, N, mul_left_comm] using htotal
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin s))
    (fun i => ((S i).card : ℝ)) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  refine ⟨i, S i, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hsR
    refine htotal.trans ?_
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s))) hi)
  · intro x hx y hy hxy
    have heq : prefixValues f i x = prefixValues f i y := (prefix_eq_iff f i x y).mpr (fun j hj => hxy j hj)
    have hxs : prefixValues f (i.val + 1) x = prefixValues f (i.val + 1) (a i (prefixValues f i x)) := by
      simpa [S] using hx
    have hys : prefixValues f (i.val + 1) y = prefixValues f (i.val + 1) (a i (prefixValues f i y)) := by
      simpa [S] using hy
    rw [heq] at hxs
    exact (prefix_eq_iff f (i.val + 1) x y).mp (hxs.trans hys.symm) i (by omega)

end Selection

section Lines

variable {F : Type*} [Field F] {m : ℕ}

private theorem exists_normalized_generator {U : Submodule F (Fin m → F)}
    (hU : Module.finrank F U ≤ 1) (j : Fin m) (v : Fin m → F) (hv : v ∈ U) (hvj : v j ≠ 0) :
    ∃ w : Fin m → F, w j = 1 ∧ U = Submodule.span F {w} := by
  let w := (v j)⁻¹ • v
  have hw : w ∈ U := U.smul_mem _ hv
  have hwj : w j = 1 := inv_mul_cancel₀ hvj
  have hwne : w ≠ 0 := by
    intro h
    simp [h] at hwj
  have hspan : Submodule.span F {w} ≤ U := (Submodule.span_singleton_le_iff_mem w U).mpr hw
  have hdim : 1 ≤ Module.finrank F U := by
    rw [← finrank_span_singleton (K := F) hwne]
    exact Submodule.finrank_mono hspan
  exact ⟨w, hwj, eq_span_singleton_of_mem_of_finrank_eq_one (le_antisymm hU hdim) hw hwne⟩

private theorem single_not_mem_sup_of_normalized {i j : Fin m} (hji : j ≠ i)
    {v w : Fin m → F} (hv : v j = 1) (hw : w j = 1)
    (hsame : (∀ k : Fin m, k ≠ i → v k = w k) → v i = w i) :
    Pi.single i 1 ∉ Submodule.span F {v} ⊔ Submodule.span F {w} := by
  intro h
  obtain ⟨x, hx, y, hy, heq⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hcoords (k : Fin m) : a * v k + b * w k = (Pi.single i (1 : F) : Fin m → F) k := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun heq k
  have hz : a + b = 0 := by simpa [hv, hw, Pi.single_eq_of_ne hji] using hcoords j
  have hb : b = -a := eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hz)
  have hcoords' (k : Fin m) : a * v k - a * w k = (Pi.single i (1 : F) : Fin m → F) k := by
    simpa [hb, sub_eq_add_neg] using hcoords k
  have ha : a ≠ 0 := by
    intro ha
    simpa [ha] using hcoords' i
  have hoff (k : Fin m) (hk : k ≠ i) : v k = w k := by
    apply mul_left_cancel₀ ha
    apply sub_eq_zero.mp
    simpa [Pi.single_eq_of_ne hk] using hcoords' k
  simpa [hsame hoff] using hcoords' i

private theorem scalar_survival_exponent_pos {s : ℕ} (hs : 2 ≤ s) :
    0 < 1 - (s : ℝ)⁻¹ := by
  apply sub_pos.mpr (inv_lt_one_of_one_lt₀ _)
  exact_mod_cast (show 1 < s by omega)

private theorem rpow_scalar_survival_le_cast {n s : ℕ} (hs : 2 ≤ s) :
    (n : ℝ) ^ (1 - (s : ℝ)⁻¹) ≤ n := by
  obtain rfl | n := n
  · simp [Real.zero_rpow (scalar_survival_exponent_pos hs).ne']
  · have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos n : 1 ≤ n + 1)
    have hle : (1 - (s : ℝ)⁻¹) ≤ 1 := sub_le_self _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le hn hle

/-- Proposition 3.2, with `K/2` in place of `K/8`. For any family of lines,
some coordinate fails to be recoverable in the sum of any two of a large set
of sites. The proof uses a coordinate functional for normalization. -/
theorem one_dimensional_sites_stronger {K : ℕ} (hm : 4 ≤ m)
    (U : Fin K → Submodule F (Fin m → F)) (hU : ∀ x, Module.finrank F (U x) ≤ 1) :
    ∃ (i : Fin m) (S : Finset (Fin K)),
      ((K : ℝ) / 2) ^ (1 - (↑(m / 2) : ℝ)⁻¹) ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S, Pi.single i 1 ∉ U x ⊔ U y := by
  classical
  let j : Fin m := ⟨0, by omega⟩
  let s := m / 2
  have hs : 2 ≤ s := by omega
  let good (x : Fin K) := ∃ v ∈ U x, v j ≠ 0
  let V := Finset.univ.filter good
  let Z := Finset.univ.filter (fun x => ¬ good x)
  have hcards : V.card + Z.card = K := by
    simpa [V, Z] using Finset.card_filter_add_card_filter_not (s := Finset.univ) good
  have half_le (c : ℕ) (hc : K ≤ 2 * c) : (K : ℝ) / 2 ≤ c := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast (by simpa [mul_comm] using hc : K ≤ c * 2)
  have hmono (c : ℕ) (hc : K ≤ 2 * c) :
      ((K : ℝ) / 2) ^ (1 - (s : ℝ)⁻¹) ≤ (c : ℝ) ^ (1 - (s : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) (half_le c hc) (scalar_survival_exponent_pos hs).le
  by_cases hZ : K ≤ 2 * Z.card
  · refine ⟨j, Z, (hmono _ hZ).trans (rpow_scalar_survival_le_cast hs), ?_⟩
    intro x hx y hy hmem
    have hx' : ¬ good x := by simpa [Z] using hx
    have hy' : ¬ good y := by simpa [Z] using hy
    obtain ⟨u, hu, v, hv, heq⟩ := Submodule.mem_sup.mp hmem
    have hu0 : u j = 0 := by by_contra hn; exact hx' ⟨u, hu, hn⟩
    have hv0 : v j = 0 := by by_contra hn; exact hy' ⟨v, hv, hn⟩
    have heq' : u j + v j = (Pi.single j (1 : F) : Fin m → F) j := by
      simpa only [Pi.add_apply] using congrFun heq j
    simp [hu0, hv0] at heq'
  · have hV : K ≤ 2 * V.card := by omega
    have hVpos : 0 < V.card := by omega
    let : Nonempty (↥V) := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hVpos
      exact ⟨⟨x, hx⟩⟩
    have hgen (x : ↥V) : ∃ v : Fin m → F, v j = 1 ∧ U x = Submodule.span F {v} := by
      have hx : good x := (Finset.mem_filter.mp (show (x : Fin K) ∈ V from x.property)).2
      obtain ⟨v, hv, hvj⟩ := hx
      exact exists_normalized_generator (hU x) j v hv hvj
    choose v hv using hgen
    let e (i : Fin s) : Fin m := ⟨i.val + 1, by have := i.isLt; omega⟩
    obtain ⟨i, T, hT, hsel⟩ := exists_large_prefix_selection (fun x k => v x (e k)) (by omega)
    have hj : j ≠ e i := by
      intro hj
      have h := congrArg Fin.val hj
      simp [j, e] at h
    let emb : (↥V) ↪ Fin K := Function.Embedding.subtype (fun x => x ∈ V)
    refine ⟨e i, T.map emb, ?_, ?_⟩
    · rw [Finset.card_map]
      exact (hmono _ hV).trans (by simpa only [Fintype.card_coe] using hT)
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      change Pi.single (e i) 1 ∉ U x ⊔ U y
      rw [(hv x).2, (hv y).2]
      apply single_not_mem_sup_of_normalized hj (hv x).1 (hv y).1
      intro hsame
      apply hsel x hx y hy
      intro k hk
      apply hsame
      intro hki
      have h := congrArg Fin.val hki
      change k.val + 1 = i.val + 1 at h
      exact (ne_of_lt hk) (Fin.ext (by omega))

/-- Proposition 3.2 in the form stated in the paper. -/
theorem one_dimensional_sites {K : ℕ} (hm : 4 ≤ m)
    (U : Fin K → Submodule F (Fin m → F)) (hU : ∀ x, Module.finrank F (U x) ≤ 1) :
    ∃ (i : Fin m) (S : Finset (Fin K)),
      ((K : ℝ) / 8) ^ (1 - (↑(m / 2) : ℝ)⁻¹) ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S, Pi.single i 1 ∉ U x ⊔ U y := by
  obtain ⟨i, S, hS, hfail⟩ := one_dimensional_sites_stronger hm U hU
  refine ⟨i, S, (Real.rpow_le_rpow (by positivity) ?_ ?_).trans hS, hfail⟩
  · have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith
  · exact (scalar_survival_exponent_pos (by omega)).le

end Lines

/-- The survivor count in the one-dimensional obstruction meets the conjecture's
threshold when the dimension is large relative to `p`. -/
private theorem scalar_threshold_compare {p m K : ℕ} (hp : 2 ≤ p) (hmp : 4 * p ≤ m)
    (hm8 : 8 ^ p ≤ m) (hK : m ^ 2 ≤ K) :
    (K : ℝ) ^ (1 - (p : ℝ)⁻¹) ≤ ((K : ℝ) / 8) ^ (1 - ((m / 2 : ℕ) : ℝ)⁻¹) := by
  let s := m / 2
  change (K : ℝ) ^ (1 - (p : ℝ)⁻¹) ≤ ((K : ℝ) / 8) ^ (1 - (s : ℝ)⁻¹)
  have hs : 2 * p ≤ s := by dsimp [s]; omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hs_bound : 2 * (p : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hK_power : (8 : ℕ) ^ (2 * p) ≤ K := by
    rw [mul_comm 2 p, pow_mul]
    exact (Nat.pow_le_pow_left hm8 2).trans hK
  have hK_one : (1 : ℝ) ≤ K := by
    exact_mod_cast (show 1 ≤ K from (Nat.one_le_pow _ _ (by decide)).trans hK_power)
  have hK_pos : (0 : ℝ) < K := by linarith
  have hpower : (8 : ℝ) ^ (2 * (p : ℝ)) ≤ (K : ℝ) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast]
    exact_mod_cast hK_power
  have htwo_pos : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have height : (8 : ℝ) ≤ (K : ℝ) ^ ((2 * (p : ℝ))⁻¹) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) _) hpower
      (inv_nonneg.mpr htwo_pos.le)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8), mul_inv_cancel₀ htwo_pos.ne', Real.rpow_one] at h
  have hexponents : (2 * (p : ℝ))⁻¹ ≤ (p : ℝ)⁻¹ - (s : ℝ)⁻¹ := by
    have hinv := (inv_le_inv₀ hs_pos htwo_pos).mpr hs_bound
    have hsplit : (p : ℝ)⁻¹ = (2 * (p : ℝ))⁻¹ + (2 * (p : ℝ))⁻¹ := by
      field_simp
      norm_num
    linarith
  have hscale : (8 : ℝ) ^ (1 - (s : ℝ)⁻¹) ≤ (K : ℝ) ^ ((p : ℝ)⁻¹ - (s : ℝ)⁻¹) :=
    calc
      (8 : ℝ) ^ (1 - (s : ℝ)⁻¹) ≤ (8 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ (inv_nonneg.mpr hs_pos.le))
      _ = 8 := Real.rpow_one _
      _ ≤ (K : ℝ) ^ ((2 * (p : ℝ))⁻¹) := height
      _ ≤ (K : ℝ) ^ ((p : ℝ)⁻¹ - (s : ℝ)⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le hK_one hexponents
  rw [Real.div_rpow hK_pos.le (by norm_num), le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
  calc
    (K : ℝ) ^ (1 - (p : ℝ)⁻¹) * (8 : ℝ) ^ (1 - (s : ℝ)⁻¹) ≤
        (K : ℝ) ^ (1 - (p : ℝ)⁻¹) * (K : ℝ) ^ ((p : ℝ)⁻¹ - (s : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg hK_pos.le _)
    _ = (K : ℝ) ^ (1 - (s : ℝ)⁻¹) := by
      rw [← Real.rpow_add hK_pos]
      congr 1
      ring

/-- No fixed finite survival parameter `p ≥ 2` permits one-dimensional sites. -/
theorem not_subspaceProperty_one (p : ℕ) (hp : 2 ≤ p) : ¬ SubspaceProperty 1 p := by
  intro h
  let m := max (4 * p) (8 ^ p)
  have hmp : 4 * p ≤ m := le_max_left _ _
  have hm8 : 8 ^ p ≤ m := le_max_right _ _
  have hm : 4 ≤ m := by omega
  obtain ⟨F, field, _, K, U, hK, hU, hrec⟩ := h m (by omega)
  let : Field F := field
  obtain ⟨i, S, hS, hfail⟩ := one_dimensional_sites hm U hU
  have hS' := (scalar_threshold_compare hp hmp hm8 hK).trans hS
  obtain ⟨x, hx, y, hy, _, hi⟩ := hrec S hS' i
  exact hfail x hx y hy hi


/-- Among the paper's admissible survival parameters, the dimension bounds
for which the subspace property holds are exactly those at least two. -/
theorem subspaceProperty_iff_two_le (d p : ℕ) (hp : 2 ≤ p) :
    SubspaceProperty d p ↔ 2 ≤ d := by
  refine ⟨?_, fun hd => subspaceProperty_of_two_le hd hp⟩
  intro h
  by_contra! hd
  apply not_subspaceProperty_one p hp
  intro m hm
  obtain ⟨F, field, fintype, K, U, hK, hdim, hrec⟩ := h m hm
  exact ⟨F, field, fintype, K, U, hK, fun x => (hdim x).trans (by omega), hrec⟩

end SubspaceClique
