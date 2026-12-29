import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology
namespace AbLocal

noncomputable section

/-- After x = √(1−2t), U = wE, D = a−b, P = Zp, Q = Zq and K = κ. -/
def scaled (U D P Q K : ℝ → ℝ) (x : ℝ) : ℝ :=
  let r := Real.sqrt (x^2 * K x ^ 2 + 4 * P x)
  2 * U x * D x / ((x^2 + P x + Q x + x*r)*r)

/-- The remainder even has a finite limit on the punctured neighbourhood. -/
theorem remainder (U D P Q K : ℝ → ℝ)
    (hu : DifferentiableAt ℝ U 0) (hd : DifferentiableAt ℝ D 0)
    (hp : DifferentiableAt ℝ P 0) (hq : DifferentiableAt ℝ Q 0)
    (hk : DifferentiableAt ℝ K 0)
    (hu0 : 0 < U 0) (hp0 : P 0 = U 0) (hq0 : Q 0 = U 0) :
    ∃ L : ℝ, Tendsto (fun x => scaled U D P Q K x / x -
      D 0 / (2 * Real.sqrt (U 0)) / x) (𝓝[≠] 0) (𝓝 L) := by
  let R := fun x : ℝ => Real.sqrt (x^2 * K x ^ 2 + 4 * P x)
  have hr0 : R 0 = 2 * Real.sqrt (U 0) := by
    simp only [R, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, hp0]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hr : DifferentiableAt ℝ R 0 := by
    apply DifferentiableAt.sqrt
    · exact (((differentiableAt_id.pow 2).mul (hk.pow 2)).add
        (differentiableAt_const (4 : ℝ) |>.mul hp))
    · simp [hp0, hu0.ne']
  have hs : DifferentiableAt ℝ (scaled U D P Q K) 0 := by
    change DifferentiableAt ℝ ((fun x => 2 * U x * D x) /
      (fun x => (x^2 + P x + Q x + x * R x) * R x)) 0
    apply DifferentiableAt.div
    · exact ((differentiableAt_const (2 : ℝ)).mul hu).mul hd
    · exact ((((differentiableAt_id.pow 2).add hp).add hq).add
        (differentiableAt_id.mul hr)).mul hr
    · change (0^2 + P 0 + Q 0 + 0 * R 0) * R 0 ≠ 0
      rw [hr0, hp0, hq0]
      positivity
  have h0 : scaled U D P Q K 0 = D 0 / (2 * Real.sqrt (U 0)) := by
    change 2 * U 0 * D 0 / ((0^2 + P 0 + Q 0 + 0 * R 0) * R 0) = _
    rw [hr0, hp0, hq0]
    have hpos := Real.sqrt_pos.2 hu0
    field_simp
    ring
  refine ⟨_, (hasDerivAt_iff_tendsto_slope_zero.mp hs.hasDerivAt).congr ?_⟩
  intro x
  simp only [zero_add, smul_eq_mul, h0, div_eq_mul_inv]
  ring

/-- Evaluate at t = (1−x²)/2. -/
def atRoot (p : Polynomial ℝ) (x : ℝ) : ℝ := p.eval ((1 - x^2) / 2)

/-- Here u = wE, d = a−b, f = a+ab−cd, g = b+ab−cd and k = κ. -/
theorem polynomialRemainder (u d f g k : Polynomial ℝ) (h : 0 < u.eval (1/2)) :
    ∃ L : ℝ, Tendsto (fun x => scaled (atRoot u) (atRoot d)
      (fun z => z^2 * atRoot f z + atRoot u z)
      (fun z => z^2 * atRoot g z + atRoot u z) (atRoot k) x / x -
      d.eval (1/2) / (2 * Real.sqrt (u.eval (1/2))) / x) (𝓝[≠] 0) (𝓝 L) := by
  have diff (p : Polynomial ℝ) : DifferentiableAt ℝ (atRoot p) 0 := by
    have ht : DifferentiableAt ℝ (fun x : ℝ => (1 - x^2) / 2) 0 := by
      fun_prop
    exact p.differentiableAt.comp 0 ht
  have aux (p : Polynomial ℝ) :
      DifferentiableAt ℝ (fun z => z^2 * atRoot p z + atRoot u z) 0 :=
    ((differentiableAt_id.pow 2).mul (diff p)).add (diff u)
  have h0 (p : Polynomial ℝ) : atRoot p 0 = p.eval (1/2) := by simp [atRoot]
  simpa only [h0] using remainder _ _ _ _ _ (diff u) (diff d) (aux f) (aux g)
    (diff k) (by rwa [h0]) (by simp) (by simp)

end
end AbLocal

#print axioms AbLocal.remainder
#print axioms AbLocal.polynomialRemainder
