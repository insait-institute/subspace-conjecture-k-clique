module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.FieldTheory.Finite.Extension

/-! # Coordinate automorphisms

The prime-degree subfields used in Lemma 3.1 of the paper. Periods of Frobenius
are taken with respect to iteration on field elements.
-/

open scoped BigOperators

public section

namespace SubspaceClique

/-- The subfields, points and automorphisms used to distinguish the coordinates. -/
structure CoordinateAutomorphisms (F : Type*) [Field F] (m R : ℕ) (q : ℕ := 2) where
  D : Fin m → Subfield F
  a : Fin m → F
  σ : Fin m → F ≃+* F
  degree : Fin m → ℕ
  degree_prime : ∀ i, (degree i).Prime
  degree_injective : Function.Injective degree
  card_subfield : ∀ i, Nat.card (D i) = q ^ degree i
  degree_ge : ∀ i, R ≤ degree i
  orbit_mem : ∀ i (n : ℕ), ((σ i) ^ n) (a i) ∈ D i
  inv_orbit_mem : ∀ i (n : ℕ), ((σ i).symm ^ n) (a i) ∈ D i
  fixes_subfield : ∀ (i j : Fin m), j ≠ i → ∀ ⦃x⦄, x ∈ D i → σ j x = x
  period : ∀ i, Function.minimalPeriod (σ i) (a i) = degree i
  inv_period : ∀ i, Function.minimalPeriod (σ i).symm (a i) = degree i

namespace CoordinateAutomorphisms

variable {F : Type*} [Field F] {m R q : ℕ} (C : CoordinateAutomorphisms F m R q)

/-- The first `R` elements in the forward orbit are pairwise distinct. -/
theorem orbit_injective (i : Fin m) :
    Function.Injective (fun t : Fin R => ((C.σ i) ^ (t : ℕ)) (C.a i)) := by
  intro s t h
  apply Fin.ext
  have hs : (s : ℕ) < Function.minimalPeriod (C.σ i) (C.a i) :=
    C.period i ▸ s.isLt.trans_le (C.degree_ge i)
  have ht : (t : ℕ) < Function.minimalPeriod (C.σ i) (C.a i) :=
    C.period i ▸ t.isLt.trans_le (C.degree_ge i)
  exact Function.iterate_injOn_Iio_minimalPeriod hs ht (by simpa only [RingAut.coe_pow] using h)

/-- The first `R` elements in the backward orbit are pairwise distinct. -/
theorem orbit_inv_injective (i : Fin m) :
    Function.Injective (fun t : Fin R => ((C.σ i).symm ^ (t : ℕ)) (C.a i)) := by
  intro s t h
  apply Fin.ext
  have hs : (s : ℕ) < Function.minimalPeriod (C.σ i).symm (C.a i) :=
    C.inv_period i ▸ s.isLt.trans_le (C.degree_ge i)
  have ht : (t : ℕ) < Function.minimalPeriod (C.σ i).symm (C.a i) :=
    C.inv_period i ▸ t.isLt.trans_le (C.degree_ge i)
  exact Function.iterate_injOn_Iio_minimalPeriod hs ht (by simpa only [RingAut.coe_pow] using h)

/-- The other coordinate automorphisms fix each point of the backward orbit. -/
theorem fixes_inv_orbit (i j : Fin m) (hji : j ≠ i) (n : ℕ) :
    C.σ j (((C.σ i).symm ^ n) (C.a i)) = ((C.σ i).symm ^ n) (C.a i) :=
  C.fixes_subfield i j hji (C.inv_orbit_mem i n)

end CoordinateAutomorphisms

private theorem symm_pow_fixed_iff {F : Type*} [Field F] (φ : F ≃+* F) (n : ℕ) (x : F) :
    (φ.symm ^ n) x = x ↔ (φ ^ n) x = x := by
  change (φ⁻¹ ^ n) x = x ↔ (φ ^ n) x = x
  rw [inv_pow, RingAut.inv_apply, RingEquiv.symm_apply_eq, eq_comm]

private noncomputable abbrev baseFrobenius (k F : Type*) [Field k] [Fintype k] [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] : F ≃+* F :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic k F).toRingEquiv

private theorem baseFrobenius_pow_apply (k F : Type*) [Field k] [Fintype k] [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] (n : ℕ) (x : F) :
    (baseFrobenius k F ^ n) x = x ^ Fintype.card k ^ n := by
  rw [RingAut.coe_pow]
  exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate k F n) x

private def fixedSubfield {F : Type*} [Field F] (φ : F ≃+* F) (n : ℕ) : Subfield F :=
  (φ ^ n).toRingHom.eqLocusField (RingHom.id F)

open Polynomial in
/-- The subfield fixed by the `ℓ`-fold base Frobenius has order `q ^ ℓ` and contains an
element moved by the base Frobenius, where `q` is the order of the base field. -/
private theorem frobenius_fixed_subfield (k F : Type*) [Field k] [Fintype k] [Field F]
    [Finite F] [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP k p] (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hd : ℓ ∣ Module.finrank k F) :
    let φ := baseFrobenius k F
    let D := fixedSubfield φ ℓ
    Nat.card D = Fintype.card k ^ ℓ ∧ ∃ a : F, a ∈ D ∧ φ a ≠ a := by
  let q := Fintype.card k
  let φ := baseFrobenius k F
  let D := fixedSubfield φ ℓ
  change Nat.card D = q ^ ℓ ∧ ∃ a : F, a ∈ D ∧ φ a ≠ a
  let : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let E := FiniteField.Extension k p ℓ
  let : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = q ^ ℓ := by
    rw [← Nat.card_eq_fintype_card]
    exact (FiniteField.natCard_extension k p ℓ).trans (by rw [Nat.card_eq_fintype_card])
  obtain ⟨f⟩ : Nonempty (E →ₐ[k] F) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rwa [FiniteField.finrank_extension k p ℓ]
  have intoD (z : E) : f z ∈ D := by
    change (φ ^ ℓ) (f z) = f z
    rw [baseFrobenius_pow_apply, ← map_pow]
    apply congrArg f
    rw [show Fintype.card k ^ ℓ = Fintype.card E from hcard.symm]
    exact FiniteField.pow_card z
  have hq : 1 < q := Fintype.one_lt_card
  have upper (n : ℕ) (hn : n ≠ 0) : Nat.card (fixedSubfield φ n) ≤ q ^ n := by
    let P : F[X] := X ^ q ^ n - X
    have hgt : 1 < q ^ n := Nat.one_lt_pow hn hq
    have hp : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hgt
    have hset : (fixedSubfield φ n : Set F) = P.rootSet F := by
      ext x
      change (φ ^ n) x = x ↔ _
      rw [baseFrobenius_pow_apply, Polynomial.mem_rootSet_of_ne hp]
      simp [P, q, sub_eq_zero]
    change Nat.card (fixedSubfield φ n : Set F) ≤ q ^ n
    rw [hset, Nat.card_coe_set_eq, ← FiniteField.X_pow_card_sub_X_natDegree_eq F hgt]
    exact P.ncard_rootSet_le F
  have hDcard : Nat.card D = q ^ ℓ := by
    apply (upper ℓ hℓ.ne_zero).antisymm
    rw [← hcard, ← Nat.card_eq_fintype_card]
    let g : E → D := fun z => ⟨f z, intoD z⟩
    exact Nat.card_le_card_of_injective g (fun _ _ h => f.injective (congrArg Subtype.val h))
  refine ⟨hDcard, ?_⟩
  by_contra! h
  let g : D → fixedSubfield φ 1 := fun z => ⟨z, by
    change (φ ^ 1) z = z
    rw [pow_one]
    exact h z z.property⟩
  have hg : Function.Injective g := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun z : fixedSubfield φ 1 => (z : F)) h
  have hle := (Nat.card_le_card_of_injective g hg).trans (upper 1 one_ne_zero)
  rw [hDcard] at hle
  exact (Nat.pow_lt_pow_right hq hℓ.one_lt).not_ge hle

private theorem exists_le_base_pow (q Q : ℕ) : ∃ c : ℕ, Q ≤ (max 2 q) ^ c :=
  ⟨Q, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (le_max_left 2 q) Q)⟩

private def exponentCeiling (q Q : ℕ) : ℕ := Nat.find (exists_le_base_pow q Q)

private theorem le_pow_exponentCeiling (q Q : ℕ) (hq : 2 ≤ q) :
    Q ≤ q ^ (exponentCeiling q Q) := by
  simpa only [exponentCeiling, max_eq_right hq] using Nat.find_spec (exists_le_base_pow q Q)

private def nextPrime (b : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes b)

private theorem nextPrime_spec (b : ℕ) : b ≤ nextPrime b ∧ (nextPrime b).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes b)

/-- The `i`th prime at least `R` and at least the least exponent `c` with `Q ≤ q ^ c`, for
`q ≥ 2`. The indexing starts at zero. -/
def coordinatePrimeOfBase (q R Q : ℕ) : ℕ → ℕ
  | 0 => nextPrime (max R (exponentCeiling q Q))
  | i + 1 => nextPrime (coordinatePrimeOfBase q R Q i + 1)

/-- The prime sequence used in the characteristic-two construction. -/
def coordinatePrime (R Q : ℕ) : ℕ → ℕ := coordinatePrimeOfBase 2 R Q

private theorem coordinatePrime_spec (q R Q i : ℕ) :
    max R (exponentCeiling q Q) ≤ coordinatePrimeOfBase q R Q i ∧
      (coordinatePrimeOfBase q R Q i).Prime := by
  induction i with
  | zero => exact nextPrime_spec _
  | succ i ih =>
    have h := nextPrime_spec (coordinatePrimeOfBase q R Q i + 1)
    exact ⟨ih.1.trans ((Nat.le_succ _).trans h.1), h.2⟩

private theorem coordinatePrime_strictMono (q R Q : ℕ) :
    StrictMono (coordinatePrimeOfBase q R Q) :=
  strictMono_nat_of_lt_succ fun i => (nextPrime_spec (coordinatePrimeOfBase q R Q i + 1)).1

/-- The computable order of the extension field for a base field of order `q`. -/
def fieldOrderOfBase (q m R Q : ℕ) : ℕ := q ^ ∏ i : Fin m, coordinatePrimeOfBase q R Q i

/-- The computable order of the field used for `m` coordinates and `R` rows in characteristic two. -/
def fieldOrder (m R Q : ℕ) : ℕ := fieldOrderOfBase 2 m R Q

theorem fieldOrder_pos (m R Q : ℕ) : 0 < fieldOrder m R Q := by
  exact Nat.pow_pos (by decide : 0 < 2)

/-- Over any finite base field, distinct prime-degree subfields give the desired automorphisms.
Every coordinate automorphism fixes the embedded base field. -/
theorem exists_coordinateAutomorphisms_over_with_fixed_base (k : Type*) [Field k] [Fintype k]
    (m R Q : ℕ) (hm : 0 < m) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F),
      Fintype.card F = fieldOrderOfBase (Fintype.card k) m R Q ∧ Q ≤ Fintype.card F ∧
        ∃ C : CoordinateAutomorphisms F m R (Fintype.card k),
          ∀ i c, C.σ i (algebraMap k F c) = algebraMap k F c := by
  classical
  let q := Fintype.card k
  have hq : 1 < q := Fintype.one_lt_card
  let ℓ : Fin m → ℕ := fun i => coordinatePrimeOfBase q R Q i
  have hℓ (i : Fin m) : (ℓ i).Prime ∧ max R (exponentCeiling q Q) ≤ ℓ i :=
    (coordinatePrime_spec q R Q i).symm
  have hℓ_inj : Function.Injective ℓ := fun _ _ h =>
    Fin.ext ((coordinatePrime_strictMono q R Q).injective h)
  let L : ℕ := ∏ i : Fin m, ℓ i
  let e (i : Fin m) : ℕ := ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, ℓ j
  have hL : 0 < L := Finset.prod_pos fun i _ => (hℓ i).1.pos
  have he (i : Fin m) : 0 < e i := Finset.prod_pos fun j _ => (hℓ j).1.pos
  have hdivide (i : Fin m) : ℓ i ∣ L := Finset.dvd_prod_of_mem ℓ (Finset.mem_univ i)
  have hcoprime (i : Fin m) : (ℓ i).Coprime (e i) := by
    apply Nat.Coprime.prod_right
    intro j hj
    exact (Nat.coprime_primes (hℓ i).1 (hℓ j).1).mpr
      (fun h => (Finset.ne_of_mem_erase hj) (hℓ_inj h).symm)
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : NeZero L := ⟨hL.ne'⟩
  let F := FiniteField.Extension k p L
  let : Fintype F := Fintype.ofFinite F
  have hcardEq : Fintype.card F = fieldOrderOfBase q m R Q := by
    rw [← Nat.card_eq_fintype_card]
    exact (FiniteField.natCard_extension k p L).trans (by
      change Nat.card k ^ L = Fintype.card k ^ L
      rw [Nat.card_eq_fintype_card])
  have hcard : Q ≤ Fintype.card F := by
    rw [hcardEq]
    let i : Fin m := ⟨0, hm⟩
    exact (le_pow_exponentCeiling q Q hq).trans (Nat.pow_le_pow_right (by omega)
      ((le_max_right R (exponentCeiling q Q)).trans ((hℓ i).2.trans (Nat.le_of_dvd hL (hdivide i)))))
  let φ : F ≃+* F := baseFrobenius k F
  let σ : Fin m → F ≃+* F := fun i => φ ^ e i
  let D : Fin m → Subfield F := fun i => fixedSubfield φ (ℓ i)
  have hD (i : Fin m) : Nat.card (D i) = q ^ ℓ i ∧ ∃ a : F, (φ ^ ℓ i) a = a ∧ φ a ≠ a :=
    frobenius_fixed_subfield k F p (ℓ i) (hℓ i).1 (by
      change ℓ i ∣ Module.finrank k (FiniteField.Extension k p L)
      rw [FiniteField.finrank_extension]
      exact hdivide i)
  choose a ha using fun i => (hD i).2
  have D_stable (i : Fin m) (g : F ≃+* F) (h : Commute (φ ^ ℓ i) g) :
      ∀ ⦃x : F⦄, x ∈ D i → g x ∈ D i := by
    intro x hx
    change (φ ^ ℓ i) x = x at hx
    change (φ ^ ℓ i) (g x) = g x
    rw [← RingAut.mul_apply, h.eq, RingAut.mul_apply, hx]
  have period (i : Fin m) : Function.minimalPeriod φ (a i) = ℓ i := by
    let : Fact (ℓ i).Prime := ⟨(hℓ i).1⟩
    apply Function.minimalPeriod_eq_prime _ (ha i).2
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← RingAut.coe_pow] using (ha i).1
  have inv_period (i : Fin m) : Function.minimalPeriod φ.symm (a i) = ℓ i := by
    let : Fact (ℓ i).Prime := ⟨(hℓ i).1⟩
    apply Function.minimalPeriod_eq_prime
    · simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← RingAut.coe_pow] using
        (symm_pow_fixed_iff φ (ℓ i) (a i)).mpr (ha i).1
    · intro h
      apply (ha i).2
      exact φ.eq_symm_apply.mp h.symm
  refine ⟨F, inferInstance, inferInstance, inferInstance, hcardEq, hcard, {
    D := D, a := a, σ := σ, degree := ℓ
    degree_prime := fun i => (hℓ i).1
    degree_injective := hℓ_inj
    card_subfield := fun i => (hD i).1
    degree_ge := fun i => (le_max_left R _).trans (hℓ i).2
    orbit_mem := ?_
    inv_orbit_mem := ?_
    fixes_subfield := ?_
    period := ?_
    inv_period := ?_ }, ?_⟩
  · intro i n
    exact D_stable i (σ i ^ n) ((Commute.pow_pow_self φ (ℓ i) (e i)).pow_right n) (ha i).1
  · intro i n
    exact D_stable i ((σ i).symm ^ n)
      ((Commute.pow_pow_self φ (ℓ i) (e i)).inv_right.pow_right n) (ha i).1
  · intro i j hji x hx
    have hdiv : ℓ i ∣ e j := Finset.dvd_prod_of_mem ℓ (by simpa using Ne.symm hji)
    change (φ ^ ℓ i) x = x at hx
    change (φ ^ e j) x = x
    obtain ⟨k, hk⟩ := hdiv
    rw [hk, pow_mul, RingAut.coe_pow]
    exact Function.IsFixedPt.iterate hx k
  · intro i
    change Function.minimalPeriod (⇑(φ ^ e i)) (a i) = ℓ i
    rw [RingAut.coe_pow, Function.minimalPeriod_iterate_eq_div_gcd (he i).ne',
      period i, (hcoprime i).gcd_eq_one, Nat.div_one]
  · intro i
    change Function.minimalPeriod (⇑((φ ^ e i)⁻¹)) (a i) = ℓ i
    have hinv : Function.minimalPeriod (⇑φ⁻¹) (a i) = ℓ i := inv_period i
    rw [← inv_pow, RingAut.coe_pow, Function.minimalPeriod_iterate_eq_div_gcd (he i).ne',
      hinv, (hcoprime i).gcd_eq_one, Nat.div_one]

  · intro i c
    change (φ ^ e i) (algebraMap k F c) = algebraMap k F c
    rw [baseFrobenius_pow_apply, ← map_pow]
    exact congrArg (algebraMap k F) (FiniteField.pow_card_pow (e i) c)

/-- The coordinate automorphism construction over any finite base field. -/
theorem exists_coordinateAutomorphisms_over (k : Type*) [Field k] [Fintype k]
    (m R Q : ℕ) (hm : 0 < m) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F),
      Fintype.card F = fieldOrderOfBase (Fintype.card k) m R Q ∧ Q ≤ Fintype.card F ∧
        Nonempty (CoordinateAutomorphisms F m R (Fintype.card k)) := by
  obtain ⟨F, field, fintype, alg, hcard, hQ, C, _⟩ :=
    exists_coordinateAutomorphisms_over_with_fixed_base k m R Q hm
  exact ⟨F, field, fintype, alg, hcard, hQ, ⟨C⟩⟩

/-- The prime characteristic specialization over `ZMod p`. -/
theorem exists_coordinateAutomorphisms_in_characteristic (p m R Q : ℕ) [Fact p.Prime]
    (hm : 0 < m) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F p),
      Fintype.card F = fieldOrderOfBase p m R Q ∧ Q ≤ Fintype.card F ∧
        Nonempty (CoordinateAutomorphisms F m R p) := by
  obtain ⟨F, field, fintype, alg, hcard, hQ, C⟩ :=
    exists_coordinateAutomorphisms_over (ZMod p) m R Q hm
  have hchar : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  rw [ZMod.card] at hcard C
  exact ⟨F, field, fintype, hchar, hcard, hQ, C⟩

/-- The characteristic-two field of Lemma 3.1 has the order specified by `fieldOrder`. -/
theorem exists_coordinateAutomorphisms_with_order (m R Q : ℕ) (hm : 0 < m) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2),
      Fintype.card F = fieldOrder m R Q ∧ Q ≤ Fintype.card F ∧
        Nonempty (CoordinateAutomorphisms F m R) :=
  exists_coordinateAutomorphisms_in_characteristic 2 m R Q hm

/-- Lemma 3.1, the existence of automorphisms that isolate individual coordinates. -/
theorem exists_coordinateAutomorphisms (m R Q : ℕ) (hm : 0 < m) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2),
      Q ≤ Fintype.card F ∧ Nonempty (CoordinateAutomorphisms F m R) := by
  obtain ⟨F, field, fintype, charP, _, hQ, C⟩ :=
    exists_coordinateAutomorphisms_with_order m R Q hm
  exact ⟨F, field, fintype, charP, hQ, C⟩

/-- Every finite field has a quadratic extension, of order the square of its own order. -/
theorem exists_quadratic_finite_extension (k : Type*) [Field k] [Fintype k] :
    ∃ (l : Type) (_ : Field l) (_ : Fintype l) (_ : Algebra k l),
      Fintype.card l = Fintype.card k ^ 2 := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let l := FiniteField.Extension k p 2
  let : Fintype l := Fintype.ofFinite l
  refine ⟨l, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact (FiniteField.natCard_extension k p 2).trans (by rw [Nat.card_eq_fintype_card])

/-- Every finite field has a finite extension containing at least three elements. -/
theorem exists_finite_extension_card_ge_three (k : Type*) [Field k] [Fintype k] :
    ∃ (l : Type) (_ : Field l) (_ : Fintype l) (_ : Algebra k l), 3 ≤ Fintype.card l := by
  obtain ⟨l, field, fintype, alg, hcard⟩ := exists_quadratic_finite_extension k
  refine ⟨l, field, fintype, alg, ?_⟩
  rw [hcard]
  exact (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left Fintype.one_lt_card 2)

end SubspaceClique
