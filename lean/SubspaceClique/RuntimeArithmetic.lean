module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Computability.Partrec
public import SubspaceClique.EffectiveSetup
public import SubspaceClique.OnlineCheck

/-! Arithmetic bounds used to separate protocol-dependent constants from input size. -/

@[expose] public section

namespace SubspaceClique

/-- Accessing a fixed setup entry is computable in the source parameter. -/
theorem protocolSetup_entry_computable (R : ℕ) (hR : 2 ≤ R) (i : ℕ) :
    Computable (fun r => ((protocolSetup R hR r)[i]?).getD 0) :=
  Computable.option_getD
    (Computable.list_getElem?.comp (protocolSetup_computable R hR) (Computable.const i))
    (Computable.const 0)

/-- The protocol tables and the arithmetic used to address them give a computable
parameter-only operand bound. -/
theorem tableOperandEnvelope_computable {α : Type*} [Primcodable α]
    {r K L A : α → ℕ} {codes : α → ProtocolCodes}
    (hr : Computable r) (hK : Computable K) (hL : Computable L) (hA : Computable A)
    (hc : Computable codes) :
    Computable (fun x =>
      let t := (r x + K x + L x + A x + 2) ^ 6
      30 + r x + K x + L x + A x + (codes x).1 + (codes x).2.1 + (codes x).2.2.1 +
        (codes x).2.2.2 + t + (A x + 2) ^ t) := by
  have add {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x + g x) := Primrec.nat_add.to_comp.comp hf hg
  have power {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x ^ g x) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp.comp hf hg
  have hidx := power (add (add (add (add hr hK) hL) hA) (Computable.const 2))
    (Computable.const 6)
  have hp := power (add hA (Computable.const 2)) hidx
  have hc' := Computable.snd.comp hc
  have hc'' := Computable.snd.comp hc'
  exact add (add (add (add (add (add (add (add (add (add (Computable.const 30) hr) hK) hL) hA)
    (Computable.fst.comp hc)) (Computable.fst.comp hc')) (Computable.fst.comp hc''))
    (Computable.snd.comp hc'')) hidx) hp

/-- The factor depending on the setup for the per-cell operand envelope. -/
def cellOperandFactor (T r K A R : ℕ) : ℕ :=
  let labelFactor := (A * r) ^ (2 * R + 1)
  let vertexFactor := K * labelFactor
  T + 4 + r + vertexFactor ^ 2 + vertexFactor + labelFactor + A * r

/-- The setup-dependent coefficient is primitive recursive for fixed `R`. -/
theorem cellOperandFactor_primrec (R : ℕ) :
    Primrec (fun a : ℕ × ℕ × ℕ × ℕ => cellOperandFactor a.1 a.2.1 a.2.2.1 a.2.2.2 R) := by
  let t (a : ℕ × ℕ × ℕ × ℕ) := a.1
  let r (a : ℕ × ℕ × ℕ × ℕ) := a.2.1
  let K (a : ℕ × ℕ × ℕ × ℕ) := a.2.2.1
  let Ar (a : ℕ × ℕ × ℕ × ℕ) := a.2.2.2 * a.2.1
  let M (a : ℕ × ℕ × ℕ × ℕ) := Ar a ^ (2 * R + 1)
  let V (a : ℕ × ℕ × ℕ × ℕ) := K a * M a
  have ht : Primrec t := Primrec.fst
  have hr : Primrec r := Primrec.fst.comp Primrec.snd
  have hK : Primrec K := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hAr : Primrec Ar :=
    Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hr
  have prPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hM : Primrec M := prPow.comp hAr (Primrec.const _)
  have hV : Primrec V := Primrec.nat_mul.comp hK hM
  have hV2 : Primrec (fun a => V a ^ 2) := prPow.comp hV (Primrec.const 2)
  have hsum : Primrec (fun a => t a + 4 + r a + V a ^ 2 + V a + M a + Ar a) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp
        (Primrec.nat_add.comp ht (Primrec.const 4)) hr) hV2) hV) hM) hAr
  exact hsum

/-- The input-dependent operands of one cell calculation grow polynomially in `n`.
Here `T` is any bound for the parameter-only table calculations. -/
theorem cellOperandEnvelope_le (T r K A R n : ℕ) (hA : 1 < A) (hn : 0 < r * n) :
    let d := onlineDigits A r n hA
    let L := A ^ (2 * R + 1)
    let N := K * L ^ d
    let len := n + 1 + n * n
    T + n + 1 + n * n + d + N * N + N + L ^ d + A ^ d + len ≤
      cellOperandFactor T r K A R * (n + 1) ^ (4 * R + 2) := by
  let d := onlineDigits A r n hA
  let e := 2 * R + 1
  let L := A ^ e
  let N := K * L ^ d
  let u := n + 1
  let P := u ^ (4 * R + 2)
  let M := (A * r) ^ e
  let V := K * M
  have hu : 0 < u := Nat.succ_pos n
  have hpow (i : ℕ) (hi : i ≤ 4 * R + 2) : u ^ i ≤ P := Nat.pow_le_pow_right hu hi
  have h1 : 1 ≤ P := by simpa using hpow 0 (by omega)
  have hU : u ≤ P := by simpa using hpow 1 (by omega)
  have hU2 : u ^ 2 ≤ P := hpow 2 (by omega)
  have hUe : u ^ e ≤ P := hpow e (by dsimp [e]; omega)
  have hNu : n ≤ u := Nat.le_succ n
  have hn2 : n * n ≤ P := (Nat.mul_le_mul hNu hNu).trans (by simpa [pow_two] using hU2)
  have hlen : n + 1 + n * n ≤ 2 * P := by
    rw [two_mul]
    exact Nat.add_le_add hU hn2
  have hd : d ≤ r * P :=
    (onlineDigits_le_mul A r n hA hn).trans (Nat.mul_le_mul_left r (hNu.trans hU))
  have hAdu : A ^ d ≤ A * r * u := by
    have hb := onlineDigits_capacity_le A r n hA hn
    exact hb.trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hNu)
  have hAd : A ^ d ≤ (A * r) * P := hAdu.trans (Nat.mul_le_mul_left _ hU)
  have hLdu : L ^ d ≤ M * u ^ e := by
    calc
      L ^ d = (A ^ d) ^ e := by simp [L, ← pow_mul, Nat.mul_comm e d]
      _ ≤ (A * r * u) ^ e := Nat.pow_le_pow_left hAdu _
      _ = M * u ^ e := mul_pow _ _ _
  have hLd : L ^ d ≤ M * P := hLdu.trans (Nat.mul_le_mul_left _ hUe)
  have hNdu : N ≤ V * u ^ e := by
    simpa [N, V, Nat.mul_assoc] using Nat.mul_le_mul_left K hLdu
  have hNd : N ≤ V * P := hNdu.trans (Nat.mul_le_mul_left _ hUe)
  have hN2 : N * N ≤ V ^ 2 * P := by
    calc
      N * N = N ^ 2 := (pow_two N).symm
      _ ≤ (V * u ^ e) ^ 2 := Nat.pow_le_pow_left hNdu 2
      _ = V ^ 2 * P := by
        rw [mul_pow, ← pow_mul, show e * 2 = 4 * R + 2 by dsimp [e]; omega]
  have hT : T ≤ T * P := by simpa using Nat.mul_le_mul_left T h1
  change T + n + 1 + n * n + d + N * N + N + L ^ d + A ^ d + (n + 1 + n * n) ≤ _
  rw [Nat.add_assoc T n 1]
  calc
    T + u + n * n + d + N * N + N + L ^ d + A ^ d + (n + 1 + n * n) ≤
        T * P + P + P + r * P + V ^ 2 * P + V * P + M * P + (A * r) * P + 2 * P := by
      gcongr
    _ = cellOperandFactor T r K A R * P := by
      unfold cellOperandFactor
      change _ = (T + 4 + r + V ^ 2 + V + M + A * r) * P
      ring

/-- A natural-coefficient polynomial is bounded using only its coefficient sum and degree. -/
theorem natPolynomial_eval_le (p : Polynomial ℕ) (B : ℕ) :
    p.eval B ≤ p.eval 1 * (B + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hid : i ≤ p.natDegree := by simpa [Nat.lt_succ_iff] using hi
  have hp := (Nat.pow_le_pow_left (Nat.le_succ B) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos B) hid)
  simpa only [one_pow, Nat.mul_one] using Nat.mul_le_mul_left (p.coeff i) hp

/-- Substituting a polynomially bounded argument gives a single monomial
majorant in the input size. -/
theorem natPolynomial_eval_le_of_le_mul_pow (p : Polynomial ℕ) {B C n e : ℕ}
    (hB : B ≤ C * (n + 1) ^ e) :
    p.eval B ≤ (p.eval 1 * (C + 1) ^ p.natDegree) *
      (n + 1) ^ (e * p.natDegree) := by
  have hone : 1 ≤ (n + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbound : B + 1 ≤ (C + 1) * (n + 1) ^ e := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add hB hone
  calc
    p.eval B ≤ p.eval 1 * (B + 1) ^ p.natDegree := natPolynomial_eval_le p B
    _ ≤ p.eval 1 * ((C + 1) * (n + 1) ^ e) ^ p.natDegree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound _)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]

/-- A polynomial for the complete packed online run, given work polynomials for
choosing the digit count and computing one adjacency cell. -/
noncomputable def packedOnlineWork (choose cell : Polynomial ℕ) : Polynomial ℕ :=
  let X := Polynomial.X
  (X + 2 * X + X + 27 + (X + 4) ^ 2 + (X + 2) ^ 2) + choose +
    (12 * X + 71 + 3 * (3 * X + 1) ^ 2 + X * (X + 9) + X * (cell + X + 7)) +
    (X + 1 + X + 1)

/-- Sum the input parsing, packed graph generation and output materialization costs. -/
theorem packedOnlineCost_le (choose cell : Polynomial ℕ)
    {B len n r N chooseCost cellCost : ℕ}
    (hlen : len ≤ B) (hn : n ≤ B) (hr : r ≤ B) (hN : N ≤ B) (hN₂ : N * N ≤ B)
    (hchoose : chooseCost ≤ choose.eval B) (hcell : cellCost ≤ cell.eval B) :
    (len + 2 * n + r + 27 + (r + 4) ^ 2 + (n + 2) ^ 2) + chooseCost +
      (12 * B + 71 + 3 * (3 * B + 1) ^ 2 + N * (N + 9) + N * N * (cellCost + B + 7)) +
      (N + 1 + N * N + 1) ≤ (packedOnlineWork choose cell).eval B := by
  simp only [packedOnlineWork, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  gcongr

/-- A parameter-only factor for inputs that use the fixed trivial output. -/
def trivialOnlineFactor (r : ℕ) : ℕ :=
  177 + 5 * r + (r + 4) ^ 2 + 2 * (r + 2) ^ 2 + 2 * (r + 3) ^ 2

theorem trivialOnlineFactor_computable : Computable trivialOnlineFactor := by
  have add {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun x => f x + g x) := Primrec.nat_add.comp hf hg
  have mul {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun x => f x * g x) := Primrec.nat_mul.comp hf hg
  have square {f : ℕ → ℕ} (hf : Primrec f) :
      Primrec (fun x => f x ^ 2) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hf (Primrec.const 2)
  refine Primrec.to_comp ?_
  exact add (add (add (add (Primrec.const 177) (mul (Primrec.const 5) Primrec.id))
    (square (add Primrec.id (Primrec.const 4))))
    (mul (Primrec.const 2) (square (add Primrec.id (Primrec.const 2)))))
    (mul (Primrec.const 2) (square (add Primrec.id (Primrec.const 3))))

/-- The trivial branch has a quadratic word-length bound, including the eight
ticks charged for its seven-bit output and its final materialization step. -/
theorem trivialOnlineCost_le {len n r : ℕ} (hn : n ≤ len) :
    (len + 2 * n + r + 27 + (r + 4) ^ 2 + (n + 2) ^ 2) +
      (125 + 4 * r + 2 * n + 2 * ((r + 2) ^ 2 + (r + 3) ^ 2 + (n + 2) ^ 2)) + 8 ≤
      trivialOnlineFactor r * (len + 1) ^ 2 := by
  let u := len + 1
  let B := u ^ 2
  have hu : 0 < u := Nat.succ_pos _
  have hB : 1 ≤ B := Nat.one_le_pow _ _ hu
  have hU : u ≤ B := by simpa only [pow_one] using Nat.pow_le_pow_right hu (show 1 ≤ 2 by decide)
  have hle : len ≤ B := (show len ≤ u from Nat.le_succ len).trans hU
  have hcomm (a : ℕ) : a ≤ a * B := by simpa using Nat.mul_le_mul_left a hB
  have hnorm : (n + 2) ^ 2 ≤ 4 * B := by
    calc
      (n + 2) ^ 2 ≤ (2 * u) ^ 2 := Nat.pow_le_pow_left (by dsimp [u]; omega) 2
      _ = 4 * B := by rw [mul_pow]; rfl
  let scalar := 5 * r + 160 + (r + 4) ^ 2 + 2 * (r + 2) ^ 2 + 2 * (r + 3) ^ 2
  calc
    _ = len + 4 * n + 3 * (n + 2) ^ 2 + scalar := by dsimp [scalar]; ring
    _ ≤ B + 4 * B + 3 * (4 * B) + scalar * B := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hle
        (Nat.mul_le_mul_left 4 (hn.trans hle))) (Nat.mul_le_mul_left 3 hnorm)) (hcomm scalar)
    _ = trivialOnlineFactor r * B := by dsimp [trivialOnlineFactor, scalar]; ring

/-- An arithmetic bound valid at every parameter at most `k`. -/
def parameterCeiling (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k + 1 => parameterCeiling f k + f (k + 1)

/-- Each term occurs in the nonnegative prefix sum. -/
theorem le_parameterCeiling (f : ℕ → ℕ) {r k : ℕ} (h : r ≤ k) :
    f r ≤ parameterCeiling f k := by
  induction k generalizing r with
  | zero =>
    obtain rfl : r = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rw [parameterCeiling]
    by_cases hr : r ≤ k
    · exact (ih hr).trans (Nat.le_add_right _ _)
    · obtain rfl : r = k + 1 := by omega
      exact Nat.le_add_left _ _

/-- A computable factor has a uniform computable majorant on each finite parameter prefix. -/
theorem parameterCeiling_computable {f : ℕ → ℕ} (hf : Computable f) :
    Computable (parameterCeiling f) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + f (p.1 + 1)) :=
    Computable₂.mk (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))
  apply (Computable.nat_rec Primrec.id.to_comp (Computable.const (f 0)) hstep).of_eq
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simpa [parameterCeiling] using congrArg (· + f (k + 1)) ih

end SubspaceClique
