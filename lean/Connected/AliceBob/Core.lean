import Connected.AliceBob.Factor
import Connected.AliceBob.GF
import Connected.AliceBob.Returns

/-! # The generating functions and the first returns, put together -/

namespace Connected.AliceBob

open PowerSeries

variable {A B : List Bool}

theorem gfData (h : Pair A B) : ∃ φ ψ g, GFData A B φ ψ g := by
  obtain ⟨φ, ψ, g, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gf h
  exact ⟨φ, ψ, g, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem retData (h : Pair A B) : ∃ p q V, RetData A B p q V := by
  obtain ⟨p, q, V, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := returns h
  exact ⟨p, q, V, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Lemma 8.1 of the paper, in the form used for short words and for constant words. Here
`Y_n = 2^n - 2 cntB n`. -/
theorem core (h : Pair A B) : ∃ g : ℚ⟦X⟧, constantCoeff g = 1 ∧
    Zp A B * (PowerSeries.mk fun n => (2 : ℚ) ^ n - 2 * cntB A B n)
      = xi A B + w A * E A B * kap A B * g ∧
    Nonneg (Z A B * g) ∧
    g ^ 2 * (s * (s * ((1 + C A A + C B B) ^ 2 - 4 * C A B * C B A) + 4 * w A * E A B)) = 1 := by
  obtain ⟨φ, ψ, g, G⟩ := gfData h
  obtain ⟨p, q, V, R⟩ := retData h
  obtain ⟨J, -, -, -, L0, -⟩ := positive_factor h G R
  exact ⟨g, G.cg, G.zpY, L0, G.sq⟩

end Connected.AliceBob
