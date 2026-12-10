module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Basic

/-!
# Size of the extension field

The degree of the extension in Theorem 5.1 is the least degree that allows enough distinct
site tags and vertex polynomials.
-/

public section

namespace SubspaceClique

private theorem extension_exponent_exists {q r : ℕ} (R n : ℕ) (hq : 1 < q) (hr : 0 < r) :
    ∃ w, R ≤ w ∧ n ≤ q ^ (w * r) := by
  refine ⟨max R n, le_max_left .., Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self hq)) ?_⟩
  exact Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (le_max_right R n) (Nat.le_mul_of_pos_right _ hr))

/-- The least degree with enough tags and enough vertex labels. The exponential
constraint is the cardinality of the polynomial space over the extension field. -/
def extensionExponent {q r : ℕ} (R n : ℕ) (hq : 1 < q) (hr : 0 < r) : ℕ :=
  Nat.find (extension_exponent_exists R n hq hr)

theorem extensionExponent_spec {q r : ℕ} (R n : ℕ) (hq : 1 < q) (hr : 0 < r) :
    R ≤ extensionExponent R n hq hr ∧ n ≤ q ^ (extensionExponent R n hq hr * r) :=
  Nat.find_spec (extension_exponent_exists R n hq hr)

theorem extensionExponent_min {q r : ℕ} (R n : ℕ) (hq : 1 < q) (hr : 0 < r) {w : ℕ}
    (hRw : R ≤ w) (hnw : n ≤ q ^ (w * r)) :
    extensionExponent R n hq hr ≤ w :=
  Nat.find_min' (extension_exponent_exists R n hq hr) ⟨hRw, hnw⟩

/-- Equation (5), using that the paper's maximum simplifies to its first term when
the minimum allowed extension degree is positive. -/
theorem extensionExponent_size {q r R n : ℕ} (hq : 1 < q) (hr : 0 < r)
    (hR : 0 < R) (hn : 0 < n) :
    q ^ (extensionExponent R n hq hr * r) ≤ (q ^ R) ^ r * n := by
  let w := extensionExponent R n hq hr
  obtain ⟨hRw, -⟩ := extensionExponent_spec R n hq hr
  change R ≤ w at hRw
  change q ^ (w * r) ≤ (q ^ R) ^ r * n
  rcases Nat.eq_or_lt_of_le hRw with heq | hlt
  · rw [← heq, Nat.pow_mul]
    exact Nat.le_mul_of_pos_right _ hn
  · have hbelow : q ^ ((w - 1) * r) < n := by
      exact Nat.lt_of_not_ge (fun h => by
        have hmin : w ≤ w - 1 := extensionExponent_min R n hq hr (by omega) h
        omega)
    have hpower : q ^ r ≤ (q ^ R) ^ r := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hR)
    have hsplit : w * r = r + (w - 1) * r :=
      calc
        w * r = ((w - 1) + 1) * r := congrArg (· * r) (by omega)
        _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hsplit, Nat.pow_add]
    exact Nat.mul_le_mul hpower (Nat.le_of_lt hbelow)

theorem exists_extension_exponent {q r R n : ℕ} (hq : 1 < q) (hr : 0 < r)
    (hR : 0 < R) (hn : 0 < n) :
    ∃ w, R ≤ w ∧ n ≤ q ^ (w * r) ∧ q ^ (w * r) ≤ (q ^ R) ^ r * n :=
  ⟨extensionExponent R n hq hr, (extensionExponent_spec R n hq hr).1,
    (extensionExponent_spec R n hq hr).2, extensionExponent_size hq hr hR hn⟩

end SubspaceClique
