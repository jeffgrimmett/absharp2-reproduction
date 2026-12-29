import Connected.AliceBob.Core
import Connected.AliceBob.ShortLoop

/-!
# Short words

For non-constant words of length at most 9, and for alternating words `A` of length at most 11, Bob
wins with probability less than one half.
-/

namespace Connected.AliceBob

open PowerSeries

theorem Short.three_le {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (hA : ¬ Constant A) : 3 ≤ A.length := by
  by_contra h3
  have h2 : A.length = 2 := by have := h.two; omega
  match A, h2 with
  | [x, y], _ =>
    obtain ⟨a, b, c⟩ := hj.self
    obtain rfl : j = 1 := by simp at b; omega
    obtain rfl : y = x := by simpa using c
    exact hA ⟨y, rfl⟩

theorem short {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (hA : ¬ Constant A) (_hB : ¬ Constant B)
    (hk : A.length ≤ 9 ∨ (A.length ≤ 11 ∧ Overlap A A 2)) (n : ℕ) :
    2 * cntB A B n < 2 ^ n := by
  have h3 := Short.three_le h hj hA
  obtain ⟨g, hg0, hcore, hZg, -⟩ := core h
  obtain ⟨a, b, c, d, t, ha, hb, hcd, hc⟩ := Short.covered_short h hj hA hk h3
  have := Short.check_sound hg0 hcore hZg ha hb hcd (by omega) hc n
  rw [coeff_mk, sub_pos] at this
  exact_mod_cast this

end Connected.AliceBob
