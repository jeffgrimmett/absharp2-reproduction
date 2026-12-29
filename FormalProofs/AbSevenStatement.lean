import AbSevenModel

/-! Section 7.2 in terms of actual probabilities and the overlap indices. -/
namespace Connected.AliceBob.Seven
open Filter Topology Asymptotics
noncomputable section

def delta (A B : List Bool) (n : ℕ) : ℝ := (winB A B n : ℝ) - winA A B n
def theta (A B : List Bool) : ℝ := (index A : ℝ) - index B
def endpointE (A B : List Bool) : ℝ :=
  1 + (index A : ℝ) + index B - atHalf A B - atHalf B A

variable {A B : List Bool}

theorem endpointFormula (A B : List Bool) :
    (uP A B).eval (1/2) = (1/2)^A.length * endpointE A B := by
  simp only [uP, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_one, cp_half]
  rfl

theorem term (A B : List Bool) (t : ℝ) (n : ℕ) :
    val t (diff A B) n = 2^n * delta A B n * t^n := by
  rw [val, diff, coeff_cnt, delta, winB, winA]
  push_cast
  field_simp

/-- All inputs are words. The series converges on the indicated interval,
and subtracting its singular term leaves a finite limit. -/
theorem signedAdvantage (h : Pair A B) (hi : index B < index A) :
    0 < endpointE A B ∧
    (∀ t : ℝ, 0 ≤ t → t < 1/2 →
      Summable (fun n : ℕ => 2^n * delta A B n * t^n)) ∧
    ∃ L : ℝ, Tendsto (fun t : ℝ => (∑' n : ℕ, 2^n * delta A B n * t^n) -
      theta A B / (2 * Real.sqrt ((1/2)^A.length * endpointE A B)) /
        Real.sqrt (1-2*t)) (𝓝[<] (1/2)) (𝓝 L) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold endpointE
    exact_mod_cast endpoint h hi
  · intro t ht ht'
    simp_rw [← term]
    exact (show HasSum _ _ from (signed_sum h hi ht ht').1).summable
  · simp_rw [← term, ← endpointFormula]
    exact atHalfLimit h hi

theorem notReverse (h : Pair A B) (hi : index B < index A) : A.reverse ≠ B := by
  intro he
  apply hi.ne'
  apply (index_eq_iff h).mpr
  intro i
  rw [← he]
  simp only [Overlap, List.length_reverse, List.drop_reverse, List.take_reverse]
  by_cases hit : i < A.length
  · rw [Nat.sub_sub_self hit.le]
    simp [eq_comm]
  · simp [hit]

/-- A restriction of the two published estimates to distinct words
of length at least two which are not reversals. This is a hypothesis. -/
def PlayerEstimates : Prop :=
  ∀ A B : List Bool, Pair A B → A.reverse ≠ B →
    let variance := 2 * ((1/2 : ℝ)^A.length * endpointE A B)
    ((fun n : ℕ => (winA A B n : ℝ) - (1/2 + (theta B A - 1) /
      (2 * Real.sqrt (2 * Real.pi * variance * n)))) =O[atTop]
      (fun n : ℕ => (1:ℝ) / n)) ∧
    ((fun n : ℕ => (winB A B n : ℝ) - (1/2 + (theta A B - 1) /
      (2 * Real.sqrt (2 * Real.pi * variance * n)))) =O[atTop]
      (fun n : ℕ => (1:ℝ) / n))

/-- Conditional only on the stated external estimates. -/
theorem coefficientReduction (externalEstimates : PlayerEstimates)
    (h : Pair A B) (hi : index B < index A) :
    (fun n : ℕ => delta A B n -
      Real.sqrt ((2:ℝ)^A.length) * theta A B /
        (2 * Real.sqrt (Real.pi * endpointE A B * n))) =O[atTop]
      (fun n : ℕ => (1:ℝ) / n) := by
  have hh := externalEstimates A B h (notReverse h hi)
  dsimp only at hh
  rw [← endpointFormula] at hh
  refine (ofPlayerEstimates A B hh.1 hh.2).congr (fun n => ?_) (fun _ => rfl)
  rw [endpointFormula, div_pow, one_pow, one_div,
    show Real.pi * (((2:ℝ)^A.length)⁻¹ * endpointE A B) * n =
      ((2:ℝ)^A.length)⁻¹ * (Real.pi * endpointE A B * n) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ ((2:ℝ)^A.length)⁻¹), Real.sqrt_inv]
  unfold theta delta
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end
end Connected.AliceBob.Seven

#print axioms Connected.AliceBob.Seven.endpointFormula
#print axioms Connected.AliceBob.Seven.term
#print axioms Connected.AliceBob.Seven.signedAdvantage
#print axioms Connected.AliceBob.Seven.notReverse
#print axioms Connected.AliceBob.Seven.coefficientReduction
