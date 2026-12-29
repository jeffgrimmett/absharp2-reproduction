import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Part 3 of AbComparison.tex. The index j = 0 denotes the constant multiplier 2.
   The initial segment and recurrence follow by equating coefficients in
   (1 - 2t + (2 - t^j)t^k) F = 1, omitting t^j in the constant case. -/
namespace AbComparisonGrowth

def ratio (j : ℕ) : ℚ := if j = 1 then 8/15 else if j = 2 then 6/11 else 5/9

theorem growth (j k : ℕ) (hj : j ≤ 2) (hk : 5 ≤ k) (f : ℕ → ℚ)
    (init : ∀ i < k, f i = 2^i)
    (recn : ∀ m, f (m+k) = 2*f (m+k-1) - 2*f m +
      (if 0 < j ∧ j ≤ m then f (m-j) else 0)) :
    ∀ n, 0 < f n ∧ f n ≤ ratio j * f (n+1) ∧ f (n+1) ≤ 2*f n := by
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hx : 1/2 ≤ ratio j ∧ ratio j ≤ 1 := by
    rcases casesJ with rfl | rfl | rfl <;> norm_num [ratio]
  have xp : 0 < ratio j := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have pos : 0 < f n := by
      by_cases hn : n = 0
      · rw [hn, init 0 (by omega)]; norm_num
      obtain ⟨p, q, -⟩ := ih (n-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at q
      exact pos_of_mul_pos_right (lt_of_lt_of_le p q) xp.le
    refine ⟨pos, ?_⟩
    by_cases small : n+1 < k
    · rw [init _ small, init n (by omega), pow_succ]
      have h : (0 : ℚ) < 2^n := by positivity
      constructor <;> nlinarith [hx.1]
    let m := n+1-k
    have mn : m + 4 ≤ n := by unfold m; omega
    have r := recn m
    rw [show m+k = n+1 by unfold m; omega, Nat.add_sub_cancel] at r
    have pm := (ih m (by omega)).1
    have mono : ∀ a b, a ≤ b → b ≤ n → f a ≤ f b := by
      intro a b hab hbn
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b _ prev =>
        obtain ⟨_,q,_⟩ := ih b (by omega)
        have pp : 0 < f (b+1) := by
          rcases Nat.eq_or_lt_of_le hbn with e | e
          · rw [e]; exact pos
          · exact (ih _ e).1
        exact (prev (by omega)).trans (q.trans (mul_le_of_le_one_left pp.le hx.2))
    have step : ∀ i, i+4 ≤ n → f i ≤ ratio j ^ 4 * f n := by
      intro i hi
      calc
        f i ≤ ratio j * f (i+1) := (ih i (by omega)).2.1
        _ ≤ ratio j * (ratio j * f (i+2)) :=
          mul_le_mul_of_nonneg_left (ih (i+1) (by omega)).2.1 xp.le
        _ ≤ ratio j * (ratio j * (ratio j * f (i+3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ih (i+2) (by omega)).2.1 xp.le) xp.le
        _ ≤ ratio j * (ratio j * (ratio j * (ratio j * f n))) := by
          have v := ((ih (i+3) (by omega)).2.1).trans
            (mul_le_mul_of_nonneg_left (mono (i+4) n hi le_rfl) xp.le)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left v xp.le) xp.le) xp.le
        _ = _ := by ring
    have b := step m mn
    constructor
    · by_cases hm : m = 0
      · have nk : n = k-1 := by unfold m at hm; omega
        have big : 16 ≤ f n := by
          rw [init n (by omega)]
          exact (show (16:ℚ) ≤ 2^4 by norm_num).trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        rw [hm, init 0 (by omega)] at r
        rcases casesJ with rfl | rfl | rfl <;> norm_num [ratio] at r ⊢ <;> linarith
      rcases casesJ with rfl | rfl | rfl
      · norm_num [ratio] at b r ⊢
        linarith
      · have d := (ih (m-1) (by omega)).2.2
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at d
        rw [ite_eq_left (by omega)] at r
        norm_num [ratio] at b ⊢
        linarith
      · by_cases h1 : m = 1
        · have nk : n = k := by unfold m at h1; omega
          have z := recn 0
          rw [Nat.zero_add, init (k-1) (by omega), init 0 (by omega)] at z
          have big : (16:ℚ) ≤ 2^(k-1) := (show (16:ℚ) ≤ 2^4 by norm_num).trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
          rw [h1, init 1 (by omega), nk] at r
          rw [nk]
          norm_num [ratio] at r z ⊢
          linarith
        have d := (ih (m-1) (by omega)).2.2
        have e := (ih (m-2) (by omega)).2.2
        rw [show m-1+1 = m by omega] at d
        rw [show m-2+1 = m-1 by omega] at e
        rw [ite_eq_left (by omega)] at r
        norm_num [ratio] at b ⊢
        linarith
    · rw [r]
      split
      · linarith [mono (m-j) m (by omega) (by omega)]
      · linarith

#print axioms growth
end AbComparisonGrowth
