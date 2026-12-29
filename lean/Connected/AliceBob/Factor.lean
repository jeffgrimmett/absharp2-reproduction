import Connected.AliceBob.Defs

/-!
# The algebra that joins the parts

From the generating functions (`GF`) and the first returns (`Returns`) we derive the identity
`Zp Y = ξ + w E κ g`, the positive factor `J` of the paper, and the formula for the difference of
the two counts. Everything here is about power series, with the two inputs as hypotheses.
-/

namespace Connected.AliceBob

open PowerSeries

/-- The conclusion of `gf`. -/
structure GFData (A B : List Bool) (φ ψ g : ℚ⟦X⟧) : Prop where
  cφ : constantCoeff φ = 1
  cψ : constantCoeff ψ = 1
  cg : constantCoeff g = 1
  φψ : φ = ψ + C A A - C B B
  quad : s * (ψ * (ψ - kap A B)) = Zp A B
  gρ : s * (φ + ψ - 1) * g = 1
  bob : s * ψ * serB A B = w A * E A B * g
  alice : s * φ * serA A B = w A * E A B * g

/-- The conclusion of `returns`. -/
structure RetData (A B : List Bool) (p q V : ℚ⟦X⟧) : Prop where
  p0 : Nonneg p
  q0 : Nonneg q
  V0 : Nonneg V
  cp : constantCoeff p = 0
  cq : constantCoeff q = 0
  cV : constantCoeff V = 0
  Zpp : Z A B * p = Zp A B
  Zqq : Z A B * q = Zq A B
  det : Z A B * ((1 - p) * (1 - q) - V) = s

theorem Nonneg.mul {f g : ℚ⟦X⟧} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f * g) := fun n => by
  rw [coeff_mul]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hf _) (hg _)

theorem Nonneg.add {f g : ℚ⟦X⟧} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f + g) := fun n => by
  rw [map_add]; exact add_nonneg (hf _) (hg _)

theorem Nonneg.one : Nonneg 1 := fun n => by
  rw [coeff_one]; split <;> norm_num

/-- If `f = a + u f` with `a`, `u` non-negative and `u` without constant term, then `f ≥ 0`. -/
theorem nonneg_of_eq {f a u : ℚ⟦X⟧} (ha : Nonneg a) (hu : Nonneg u) (cu : constantCoeff u = 0)
    (h : f = a + u * f) : Nonneg f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h, map_add, coeff_mul]
    refine add_nonneg (ha n) (Finset.sum_nonneg fun i hi => ?_)
    have hi' := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
    rcases Nat.eq_zero_or_pos i.1 with h0 | h0
    · rw [h0, coeff_zero_eq_constantCoeff_apply, cu, zero_mul]
    · exact mul_nonneg (hu _) (ih _ (by omega))

/-- The series `J` with `J - 1 = V J + U J (J - 1)`. -/
theorem nonneg_of_quad {J U V : ℚ⟦X⟧} (hU : Nonneg U) (hV : Nonneg V) (cU : constantCoeff U = 0)
    (cV : constantCoeff V = 0) (cJ : constantCoeff J = 1)
    (h : J = 1 + V * J + U * (J * (J - 1))) : Nonneg J := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; rw [coeff_zero_eq_constantCoeff_apply, cJ]; norm_num
    have one : ∀ m < n, 0 ≤ coeff m (J - 1) := fun m hm => by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; rw [coeff_zero_eq_constantCoeff_apply, map_sub, cJ]; simp
      · rw [map_sub, coeff_one, ite_eq_right (by omega), sub_zero]; exact ih m hm
    rw [h, map_add, map_add, coeff_mul, coeff_mul]
    refine add_nonneg (add_nonneg (Nonneg.one n) (Finset.sum_nonneg fun i hi => ?_))
      (Finset.sum_nonneg fun i hi => ?_)
    all_goals
      have hi' := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
      rcases Nat.eq_zero_or_pos i.1 with h0 | h0
    · rw [h0, coeff_zero_eq_constantCoeff_apply, cV, zero_mul]
    · exact mul_nonneg (hV _) (ih _ (by omega))
    · rw [h0, coeff_zero_eq_constantCoeff_apply, cU, zero_mul]
    · refine mul_nonneg (hU _) ?_
      rw [coeff_mul]
      refine Finset.sum_nonneg fun l hl => ?_
      have hl' := Finset.HasAntidiagonal.mem_antidiagonal.1 hl
      exact mul_nonneg (ih _ (by omega)) (one _ (by omega))

theorem ne_zero_of_const {f : ℚ⟦X⟧} (h : constantCoeff f = 1) : f ≠ 0 := by
  rintro rfl; simp at h

theorem const_s : constantCoeff s = 1 := by simp [s]

theorem constC (U V : List Bool) : constantCoeff (C U V) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, C, coeff_mk, ov, ite_eq_right]
  rintro ⟨h, -⟩; omega

theorem const_w {A : List Bool} (h : 2 ≤ A.length) : constantCoeff (w A) = 0 := by
  rw [w, map_pow, constantCoeff_X, zero_pow (by omega)]

theorem const_Z {A B : List Bool} (h : 2 ≤ A.length) : constantCoeff (Z A B) = 1 := by
  simp [Z, const_s, constC, const_w h]

theorem s_mul_two_pow : s * (PowerSeries.mk fun n => (2 : ℚ) ^ n) = 1 := by
  ext n
  rw [s, sub_mul, one_mul, mul_assoc, map_sub]
  cases n with
  | zero => simp [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl]
  | succ n =>
    rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl, coeff_C_mul, coeff_succ_X_mul]
    simp [coeff_one, pow_succ]; ring

section
variable {A B : List Bool} {φ ψ g p q V : ℚ⟦X⟧}

theorem GFData.zq (G : GFData A B φ ψ g) : s * (φ * (ψ - 1)) = Zq A B := by
  have h1 := G.quad; have h2 := G.φψ
  have : φ - 1 = ψ - kap A B := by rw [h2, kap]; ring
  have e : Zq A B = Zp A B - s * (C A A - C B B) := by simp only [Zq, Zp, xi]; ring
  rw [e, ← h1, ← this]
  have : C A A - C B B = φ - ψ := by rw [h2]; ring
  rw [this]; ring

/-- The identity (8.5) of the paper, with `Y_n = 2^n - 2 cntB n`. -/
theorem GFData.zpY (G : GFData A B φ ψ g) :
    Zp A B * (PowerSeries.mk fun n => (2 : ℚ) ^ n - 2 * cntB A B n)
      = xi A B + w A * E A B * kap A B * g := by
  have hY : (PowerSeries.mk fun n => (2 : ℚ) ^ n - 2 * cntB A B n)
      = (PowerSeries.mk fun n => (2 : ℚ) ^ n) - 2 * serB A B := by
    ext n
    rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl, map_sub, coeff_C_mul]; simp [serB]
  set T := (PowerSeries.mk fun n => (2 : ℚ) ^ n) with hT
  have sT : s * T = 1 := s_mul_two_pow
  have hs : s * ψ ≠ 0 := mul_ne_zero (ne_zero_of_const const_s) (ne_zero_of_const G.cψ)
  have q := G.quad
  have r : s * (2 * ψ - kap A B) * g = 1 := by
    rw [← G.gρ, G.φψ, kap]; ring
  have zp : Zp A B = s * xi A B + w A * E A B := rfl
  have b := G.bob
  rw [hY]
  apply mul_left_cancel₀ hs
  have e1 : s * ψ * (Zp A B * (T - 2 * serB A B)) = Zp A B * (ψ - 2 * (w A * E A B * g)) := by
    linear_combination (Zp A B * ψ) * sT - 2 * Zp A B * b
  rw [e1]
  have : s * (Zp A B * (ψ - 2 * (w A * E A B * g))) =
      s * (s * ψ * (xi A B + w A * E A B * kap A B * g)) := by
    linear_combination (s * ψ) * zp + 2 * s * (w A * E A B) * g * q
      - s * (w A * E A B) * ψ * r
  exact mul_left_cancel₀ (ne_zero_of_const const_s) this

/-- `g` is the inverse square root of `s ((s ((1 + a + b)² - 4 c d) + 4 w E)`. -/
theorem GFData.sq (G : GFData A B φ ψ g) :
    g ^ 2 * (s * (s * ((1 + C A A + C B B) ^ 2 - 4 * C A B * C B A) + 4 * w A * E A B)) = 1 := by
  have r : s * (2 * ψ - kap A B) * g = 1 := by
    rw [← G.gρ, G.φψ, kap]; ring
  have q := G.quad
  have e : s * ((1 + C A A + C B B) ^ 2 - 4 * C A B * C B A) + 4 * w A * E A B
      = s * kap A B ^ 2 + 4 * Zp A B := by simp only [Zp, xi, kap]; ring
  rw [e, ← q]
  linear_combination (s * (2 * ψ - kap A B) * g + 1) * r

/-- What the positivity of `p`, `q` and `V` gives: `J = Z / (s φ ψ)` and `Z g` are non-negative. -/
theorem positive_factor (h : Pair A B) (G : GFData A B φ ψ g) (R : RetData A B p q V) :
    ∃ J : ℚ⟦X⟧, constantCoeff J = 1 ∧ s * φ * ψ * J = Z A B ∧ Nonneg J ∧
      Nonneg (Z A B * g) ∧ (1 + p * q - V) * J = 1 + p * q * J ^ 2 ∧
      Z A B * g = J + p * q * J ^ 2 * (Z A B * g) := by
  have cs := const_s
  have cD : constantCoeff (s * φ * ψ) = 1 := by simp [cs, G.cφ, G.cψ]
  have D0 := ne_zero_of_const cD
  have cZ := const_Z (A := A) (B := B) h.two
  have Z0 := ne_zero_of_const cZ
  refine ⟨Z A B * (s * φ * ψ)⁻¹, ?_⟩
  set J := Z A B * (s * φ * ψ)⁻¹ with hJ
  have inv : s * φ * ψ * (s * φ * ψ)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cD]; norm_num)
  have DJ : s * φ * ψ * J = Z A B := by rw [hJ]; linear_combination (Z A B) * inv
  have cJ : constantCoeff J = 1 := by
    have := congrArg constantCoeff DJ
    rwa [map_mul, cD, one_mul, cZ] at this
  have e1 : φ - 1 = ψ - kap A B := by rw [G.φψ, kap]; ring
  have zp : Z A B * p = s * (ψ * (φ - 1)) := by rw [R.Zpp, ← G.quad, e1]
  have zq : Z A B * q = s * (φ * (ψ - 1)) := by rw [R.Zqq, ← G.zq]
  have pj : φ * (p * J) = φ - 1 := by
    apply mul_left_cancel₀ (mul_ne_zero Z0 (mul_ne_zero (ne_zero_of_const cs) (ne_zero_of_const G.cψ)))
    linear_combination (Z A B * p) * DJ + (Z A B) * zp
  have qj : ψ * (q * J) = ψ - 1 := by
    apply mul_left_cancel₀ (mul_ne_zero Z0 (mul_ne_zero (ne_zero_of_const cs) (ne_zero_of_const G.cφ)))
    linear_combination (Z A B * q) * DJ + (Z A B) * zq
  have hJ1 : (1 + p * q - V) * J = 1 + p * q * J ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (ne_zero_of_const G.cφ) (ne_zero_of_const G.cψ))
    apply mul_left_cancel₀ (ne_zero_of_const cs)
    linear_combination (1 + p * q - V) * DJ + R.det + zp + zq
      - s * ψ * (q * J) * pj - s * (φ - 1) * qj
  have hL : Z A B * g = J + p * q * J ^ 2 * (Z A B * g) := by
    apply mul_left_cancel₀ (mul_ne_zero (ne_zero_of_const G.cφ) (ne_zero_of_const G.cψ))
    apply mul_left_cancel₀ (ne_zero_of_const cs)
    linear_combination (-1 : ℚ⟦X⟧) * DJ + Z A B * G.gρ
      - s * (Z A B * g) * ψ * (q * J) * pj - s * (Z A B * g) * (φ - 1) * qj
  have U0 := R.p0.mul R.q0
  have cU : constantCoeff (p * q) = 0 := by simp [R.cp]
  have J0 : Nonneg J := nonneg_of_quad U0 R.V0 cU R.cV cJ (by linear_combination hJ1)
  have L0 : Nonneg (Z A B * g) :=
    nonneg_of_eq J0 (U0.mul (by rw [sq]; exact J0.mul J0)) (by simp [R.cp]) hL
  exact ⟨cJ, DJ, J0, L0, hJ1, hL⟩

/-- The factorisation (4.5) of the paper. -/
theorem GFData.diff (h : Pair A B) (G : GFData A B φ ψ g) {j : ℕ} {F J : ℚ⟦X⟧}
    (hF : C A A - C B B = X ^ j * F) (DJ : s * φ * ψ * J = Z A B) :
    serB A B - serA A B
      = X ^ (A.length + j) * (F * E A B * (Z A B)⁻¹ ^ 2 * (J * (Z A B * g))) := by
  have cZ := const_Z (A := A) (B := B) h.two
  have inv : Z A B * (Z A B)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cZ]; norm_num)
  have h0 : s * φ * ψ ≠ 0 := mul_ne_zero (mul_ne_zero (ne_zero_of_const const_s)
    (ne_zero_of_const G.cφ)) (ne_zero_of_const G.cψ)
  apply mul_left_cancel₀ h0
  have e : φ - ψ = X ^ j * F := by rw [← hF, G.φψ]; ring
  have w' : w A = X ^ A.length := rfl
  have l : s * φ * ψ * (serB A B - serA A B) = w A * E A B * g * (X ^ j * F) := by
    rw [← e]; linear_combination φ * G.bob - ψ * G.alice
  rw [l, w', pow_add]
  set Zi := (Z A B)⁻¹
  linear_combination (-(X ^ A.length * X ^ j * F * E A B * Zi ^ 2 * Z A B * g)) * DJ
    - (X ^ A.length * X ^ j * F * E A B * g * (1 + Z A B * Zi)) * inv

end
end Connected.AliceBob
