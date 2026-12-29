import Connected.AliceBob.Paper

namespace Connected.AliceBob

/-- Section 7.2, clearing denominators before specialising the variable. -/
theorem signedRoot {A B : List Bool} (h : Pair A B) :
    ∃ φ ψ g, GFData A B φ ψ g ∧
      2 * s * φ * ψ = s + Zp A B + Zq A B + s * (φ + ψ - 1) ∧
      s * φ * ψ * (serB A B - serA A B) =
        w A * E A B * g * (C A A - C B B) := by
  obtain ⟨φ, ψ, g, G⟩ := gfData h
  refine ⟨φ, ψ, g, G, ?_, ?_⟩
  · rw [← G.quad, ← G.zq, G.φψ]
    unfold kap
    ring
  · have hd : C A A - C B B = φ - ψ := by rw [G.φψ]; ring
    rw [hd]
    linear_combination φ * G.bob - ψ * G.alice

/-- The pair-specific threshold and its extremal case in Theorem 2.1. -/
theorem thresholdEquality {k j : ℕ} (hj : j < k) :
    k + j ≤ 2 * k - 1 ∧ (k + j = 2 * k - 1 ↔ j = k - 1) := by
  omega

/-- The comparison with the probability of a tie following Theorem 2.2. -/
theorem tieBound (A B : List Bool) (n : ℕ) :
    winB A B n < 1 / 2 ↔
      winB A B n - winA A B n < 1 - winA A B n - winB A B n := by
  constructor <;> intro h <;> linarith

theorem decimalAdvantage :
    let d := winB [false, false] [false, true] 100 - winA [false, false] [false, true] 100
    2819253915 / 100000000000 < d ∧ d < 2819253916 / 100000000000 := by
  dsimp only
  rw [delta_hundred]
  norm_num

open Example in
theorem decimalTie :
    let t := 1 - winA [false, false] [false, true] 100 - winB [false, false] [false, true] 100
    5652 / 100000 < t ∧ t < 5653 / 100000 := by
  have ha : (cntA [false, false] [false, true] 100 : ℤ) = 580127949239420834381088427404 := by
    rw [cntA_eq 99]
    decide +kernel
  have hb : (cntB [false, false] [false, true] 100 : ℤ) = 615866238418960422359689555420 := by
    rw [cntB_eq 99]
    decide +kernel
  dsimp only
  rw [winA, winB, win_of ha, win_of hb]
  norm_num

end Connected.AliceBob
