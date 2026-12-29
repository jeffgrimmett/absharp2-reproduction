import AbSevenLimit

namespace Connected.AliceBob.Seven
open Filter Topology PowerSeries Real.Wallis
noncomputable section

def model : ℝ⟦X⟧ := rescale (1/2) Average.cbS

theorem modelCoeff (n : ℕ) :
    coeff n model = (n.centralBinom : ℝ) / 2^n := by
  rw [model, coeff_rescale, Average.cbS, coeff_mk, div_pow]
  ring

theorem modelRoot : constantCoeff model = 1 ∧ model^2 * (1-2*X) = 1 := by
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply, modelCoeff]; norm_num
  have eq := congrArg (rescale (1/2 : ℝ)) Average.cbS_sq
  rw [map_mul, map_pow, map_sub, map_mul, map_one, map_ofNat, rescale_X] at eq
  have h : (4 : ℝ⟦X⟧) * PowerSeries.C (1/2 : ℝ) = 2 := by
    conv_lhs => lhs; rw [← map_ofNat (PowerSeries.C (R := ℝ)) 4]
    rw [← map_mul]; norm_num; exact map_ofNat _ _
  rw [← mul_assoc, h] at eq
  exact eq

theorem wallisProduct (n : ℕ) :
    W n * (2*(n:ℝ)+1) * ((n.centralBinom : ℝ) / 4^n)^2 = 1 := by
  induction n with
  | zero => norm_num [W]
  | succ n ih =>
    have step : ((n:ℝ)+1) * ((n+1).centralBinom : ℝ) =
        2*(2*n+1)*(n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [W_succ, Nat.cast_succ, pow_succ,
      show ((n+1).centralBinom : ℝ) = _ from (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).2
        ((mul_comm _ _).trans step)]
    apply Eq.trans _ ih
    field_simp
    ring

/-- Ratio of the model coefficient to 2^n / √(π n). -/
theorem modelLimit :
    Tendsto (fun n : ℕ => coeff n model / 2^n * Real.sqrt (Real.pi * n))
      atTop (𝓝 1) := by
  have hp := Real.pi_pos
  have lim := ((Stirling.tendsto_self_div_two_mul_self_add_one.mul_const Real.pi).div
    tendsto_W_nhds_pi_div_two (by positivity)).sqrt
  rw [show (1/2 : ℝ)*Real.pi / (Real.pi/2) = 1 by field_simp, Real.sqrt_one] at lim
  refine lim.congr fun n => ?_
  rw [modelCoeff, div_div, show (2:ℝ)^n * 2^n = 4^n by rw [← mul_pow]; norm_num]
  have hw := W_pos n
  have hc : 0 < (n.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  suffices hh : (n : ℝ) / (2*n+1) * Real.pi / W n =
      ((n.centralBinom : ℝ) / 4^n * Real.sqrt (Real.pi * n))^2 by
    rw [Pi.div_apply, hh, Real.sqrt_sq (by positivity)]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [show ((n.centralBinom : ℝ)/4^n)^2 = 1/(W n * (2*n+1)) from
    (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (wallisProduct n))]
  field_simp

open Asymptotics
/-- Subtract the two probability estimates, retaining the order of the errors.
    The two inputs correspond to the externally cited Theorem 1.1. -/
theorem ofPlayerEstimates (A B : List Bool)
    (ha : (fun n : ℕ => (winA A B n : ℝ) - (1/2 +
      ((index B : ℝ) - index A - 1) /
      (2 * Real.sqrt (2 * Real.pi * (2 * (uP A B).eval (1/2)) * n)))) =O[atTop]
      (fun n : ℕ => (1:ℝ) / n))
    (hb : (fun n : ℕ => (winB A B n : ℝ) - (1/2 +
      ((index A : ℝ) - index B - 1) /
      (2 * Real.sqrt (2 * Real.pi * (2 * (uP A B).eval (1/2)) * n)))) =O[atTop]
      (fun n : ℕ => (1:ℝ) / n)) :
    (fun n : ℕ => (winB A B n : ℝ) - winA A B n -
      ((index A : ℝ) - index B) /
      (2 * Real.sqrt (Real.pi * (uP A B).eval (1/2) * n))) =O[atTop]
      (fun n : ℕ => (1:ℝ) / n) := by
  refine (hb.sub ha).congr (fun n => ?_) (fun _ => rfl)
  rw [show 2 * Real.pi * (2 * (uP A B).eval (1/2)) * n =
    2^2 * (Real.pi * (uP A B).eval (1/2) * n) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end Connected.AliceBob.Seven
