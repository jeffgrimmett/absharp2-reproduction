import Connected.AliceBob.FibWords

/-!
# The Fibonacci recursion for words of length five to seven

For words `x`, `y` coded by natural numbers below `2 ^ k`, the checker runs the recursion
`e n = e (n - 1) + e (n - 2) + E n` in natural numbers, and it fails if a value is negative.
-/

namespace Connected.AliceBob.Fib

/-- The overlap at shift `i` for coded words. -/
def cov (k x y i : ℕ) : ℕ := bif Nat.beq (x >>> i) (y % 2 ^ (k - i)) then 1 else 0

/-- The recursion from shift `n` on, for `m` steps, with the last two values `p`, `q`. -/
def run (k x y : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m + 1, n, p, q =>
    Nat.ble (cov k x y n + cov k y x n) (p + q + cov k x x n + cov k y y n) &&
      run k x y m (n + 1) q ((p + q + cov k x x n + cov k y y n) - (cov k x y n + cov k y x n))

/-- Equality of the self-overlaps at the shifts from `n` on, for `m` steps. -/
def same (k x y : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | m + 1, n => Nat.beq (cov k x x n) (cov k y y n) && same k x y m (n + 1)

/-- One pair of words. -/
def good (k x y : ℕ) : Bool :=
  run k x y (k - 1) 1 0 1 || same k x y (k - 1) 1 || Nat.beq x 0 || Nat.beq x (2 ^ k - 1) ||
    Nat.beq y 0 || Nat.beq y (2 ^ k - 1)

/-- A test for all numbers below `n`. -/
def below : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && below n f

theorem below_spec {f : ℕ → Bool} : ∀ {n : ℕ}, below n f = true → ∀ x < n, f x = true
  | 0, _, _, hx => absurd hx (by omega)
  | n + 1, h, x, hx => by
    simp only [below, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h' | rfl
    · exact below_spec h.2 x h'
    · exact h.1

theorem good5 : below 32 (fun x => below 32 (good 5 x)) = true := by decide +kernel
theorem good6 : below 64 (fun x => below 64 (good 6 x)) = true := by decide +kernel
theorem good7 : below 128 (fun x => below 128 (good 7 x)) = true := by decide +kernel

theorem good_all {k : ℕ} (h5 : 5 ≤ k) (h8 : k ≤ 7) {x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    good k x y = true := by
  obtain rfl | rfl | rfl : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  · exact below_spec (below_spec good5 x hx) y hy
  · exact below_spec (below_spec good6 x hx) y hy
  · exact below_spec (below_spec good7 x hx) y hy

end Connected.AliceBob.Fib
