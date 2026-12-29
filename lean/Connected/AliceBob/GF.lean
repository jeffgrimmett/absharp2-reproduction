import Connected.AliceBob.GFCount

/-!
# The generating functions of the signed count

The linear relations of `GFCount` are solved for the series of all strings; the denominator factors
as `s (1 - (φ - 1)(u - 1)) (1 - (ψ - 1)(1 / u - 1))`, and partial fractions then separate the
positive scores from the negative ones.
-/

namespace Connected.AliceBob

open PowerSeries

namespace GF

open LaurentPolynomial

/-! ### Solving the linear relations -/

theorem solve {K : Type*} [CommRing K] {S SA SB s w a b c d x y : K}
    (hxy : (1 + x) * (1 + y) = 1)
    (e1 : s * S = 1 + -y * SA + -x * SB)
    (e2 : SA = w * S + -y * ((1 + a) * SA) + -x * ((0 + d) * SB))
    (e3 : SB = w * S + -y * ((0 + c) * SA) + -x * ((1 + b) * SB)) :
    ((1 - a * x) * (1 - b * y) - c * d * x * y) * (s * S - 1)
      = w * S * ((x + y) * (1 + a + b - c - d)) := by
  have hA : (1 - a * x) * (-y * SA) - d * x * (-x * SB) = x * w * S := by
    linear_combination x * e2 - SA * hxy
  have hB : (1 - b * y) * (-x * SB) - c * y * (-y * SA) = y * w * S := by
    linear_combination y * e3 - SB * hxy
  linear_combination ((1 - a * x) * (1 - b * y) - c * d * x * y) * e1
    + (1 - b * y + c * y) * hA + (1 - a * x + d * x) * hB + w * S * (c + d - a - b) * hxy

/-- Partial fractions. -/
theorem fractions {K : Type*} [CommRing K] {S s w a b c d x y f h g F G E : K}
    (hxy : (1 + x) * (1 + y) = 1)
    (H : ((1 - a * x) * (1 - b * y) - c * d * x * y) * (s * S - 1) = w * S * ((x + y) * E))
    (hfh : f = h + a - b)
    (hZ : s * ((1 + h) * f) = s * (a + a * b - c * d) + w * E)
    (hg : s * (1 + f + h) * g = 1)
    (hF : (1 - f * x) * F = 1) (hG : (1 - h * y) * G = 1) :
    s * S = 1 + w * E * g * (x * F + y * G) := by
  -- the factorisation of the denominator
  have hK : s * ((1 - a * x) * (1 - b * y) - c * d * x * y) - w * E * (x + y)
      = s * ((1 - f * x) * (1 - h * y)) := by
    subst hfh
    linear_combination (s * (a * b - c * d) - s * (h + a - b) * h) * hxy + (x + y) * hZ
  have h1 : s * ((1 - f * x) * (1 - h * y)) * (s * S - 1) = w * E * (x + y) := by
    linear_combination s * H - (s * S - 1) * hK
  have h2 : s * (s * S - 1) = w * E * (x + y) * F * G := by
    linear_combination F * G * h1 - s * (s * S - 1) * (1 - h * y) * G * hF - s * (s * S - 1) * hG
  have h3 : x * F + y * G = (x + y) * (1 + f + h) * F * G := by
    linear_combination -x * F * hG - y * G * hF - (f + h) * F * G * hxy
  linear_combination (1 + f + h) * g * h2 - (s * S - 1) * hg - w * E * g * h3

/-! ### The square root -/

theorem exists_root (κ z : ℚ⟦X⟧) (hκ : constantCoeff κ = 1) (hz : constantCoeff z = 0) :
    ∃ ψ : ℚ⟦X⟧, constantCoeff ψ = 1 ∧ ψ * (ψ - κ) = z := by
  have hκ' : κ * κ⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hκ])
  set Y : ℚ⟦X⟧ := -(z * κ⁻¹ ^ 2) with hY
  have hY0 : constantCoeff Y = 0 := by simp [hY, hz]
  have hs : HasSubst Y := HasSubst.of_constantCoeff_zero' hY0
  set c₀ : ℚ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries
  have h0 : c₀ ^ 2 * X + 1 = c₀ := by
    have := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    simpa using this
  set c : ℚ⟦X⟧ := substAlgHom hs c₀
  have h1 : c ^ 2 * Y + 1 = c := by
    have := congrArg (substAlgHom hs) h0
    rwa [map_add, map_mul, map_pow, map_one, substAlgHom_X] at this
  have hc0 : constantCoeff c = 1 := by
    rw [← h1]; simp [hY0]
  have hc : c * c⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hc0])
  refine ⟨κ * c⁻¹, by simp [hκ, hc0], ?_⟩
  have h2 : c⁻¹ = c⁻¹ ^ 2 + Y := by
    linear_combination -c⁻¹ ^ 2 * h1 + (Y * (c * c⁻¹ + 1) - c⁻¹) * hc
  have h3 : κ ^ 2 * Y = -z := by
    rw [hY]; linear_combination -z * (κ * κ⁻¹ + 1) * hκ'
  linear_combination -κ ^ 2 * h2 - h3

/-! ### The part with negative score -/

/-- The sum of the coefficients of the negative powers. -/
noncomputable def L : R →ₗ[ℚ] ℚ :=
  (Finsupp.linearCombination ℚ (fun i : ℤ => if i < 0 then (1 : ℚ) else 0)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem L_C_mul_T (r : ℚ) (i : ℤ) : L (LaurentPolynomial.C r * T i) = if i < 0 then r else 0 := by
  rw [← single_eq_C_mul_T]
  change Finsupp.linearCombination ℚ (fun i : ℤ => if i < 0 then (1 : ℚ) else 0)
    (Finsupp.single i r) = _
  simp

theorem L_T (i : ℤ) : L (T i) = if i < 0 then 1 else 0 := by
  simpa using L_C_mul_T 1 i

theorem L_C_mul (r : ℚ) (f : R) : L (LaurentPolynomial.C r * f) = r * L f := by
  rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

theorem L_toLaurent (p : Polynomial ℚ) : L (Polynomial.toLaurent p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, L_C_mul_T]
    simp

theorem L_invert (p : Polynomial ℚ) :
    L (invert (Polynomial.toLaurent p)) = p.eval 1 - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add]; ring
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, map_mul, invert_C,
      invert_T, L_C_mul_T]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [hn, hn.ne']

/-- `L` on every coefficient. -/
noncomputable def Ls (F : R⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => L (coeff n F)

theorem Ls_add (F G : R⟦X⟧) : Ls (F + G) = Ls F + Ls G := by ext; simp [Ls]

theorem Ls_up_mul (f : ℚ⟦X⟧) (F : R⟦X⟧) : Ls (up f * F) = f * Ls F := by
  ext n
  simp only [Ls, coeff_mk, coeff_mul, map_sum, coeff_map, L_C_mul]

theorem Ls_one : Ls 1 = 0 := by
  ext n
  simp only [Ls, coeff_mk, coeff_one, map_zero]
  split_ifs
  · rw [← T_zero, L_T]; simp
  · simp

theorem Ls_S (A B : List Bool) : Ls (S A B) = serB A B := by
  ext n
  simp only [Ls, S, serB, coeff_mk, map_sum, wt, L_T, cntB, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ((occ A x : ℤ) - occ B x < 0) ↔ occ A x < occ B x := by omega
  simp only [this]; split_ifs <;> simp

/-- Polynomials in the marking variable. -/
noncomputable abbrev plus : (Polynomial ℚ)⟦X⟧ →+* R⟦X⟧ := PowerSeries.map Polynomial.toLaurent

/-- Polynomials in the inverse of the marking variable. -/
noncomputable abbrev minus : (Polynomial ℚ)⟦X⟧ →+* R⟦X⟧ :=
  PowerSeries.map ((invert (R := ℚ) : R →+* R).comp Polynomial.toLaurent)

/-- Rational series as series over the polynomials. -/
noncomputable abbrev lift : ℚ⟦X⟧ →+* (Polynomial ℚ)⟦X⟧ := PowerSeries.map Polynomial.C

/-- The marking variable minus one. -/
noncomputable def xx : (Polynomial ℚ)⟦X⟧ := PowerSeries.C (Polynomial.X - 1)

theorem Ls_plus (F : (Polynomial ℚ)⟦X⟧) : Ls (plus F) = 0 := by
  ext n; simp [Ls, L_toLaurent]

theorem Ls_minus (F : (Polynomial ℚ)⟦X⟧) : Ls (minus F) =
    PowerSeries.map (Polynomial.evalRingHom 1) F - PowerSeries.map (Polynomial.evalRingHom 0) F := by
  ext n; simp [Ls, L_invert]

theorem plus_lift (f : ℚ⟦X⟧) : plus (lift f) = up f := by ext1 n; simp
theorem minus_lift (f : ℚ⟦X⟧) : minus (lift f) = up f := by ext1 n; simp
theorem plus_xx : plus xx = con (T 1 - 1) := by simp [xx]
theorem minus_xx : minus xx = con (T (-1) - 1) := by simp [xx]

theorem eval_lift (r : ℚ) (f : ℚ⟦X⟧) :
    PowerSeries.map (Polynomial.evalRingHom r) (lift f) = f := by ext1 n; simp

theorem exists_inv (f : ℚ⟦X⟧) (hf : constantCoeff f = 0) :
    ∃ F : (Polynomial ℚ)⟦X⟧, (1 - lift f * xx) * F = 1 := by
  have : IsUnit (1 - lift f * xx) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : constantCoeff (lift f) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf,
        map_zero]
    simp [this]
  exact this.exists_right_inv

theorem Ls_fraction (h : ℚ⟦X⟧) (G : (Polynomial ℚ)⟦X⟧) (hG : (1 - lift h * xx) * G = 1) :
    (1 + h) * Ls (minus (xx * G)) = 1 := by
  have e := congrArg (PowerSeries.map (Polynomial.evalRingHom 0)) hG
  have h1 : PowerSeries.map (Polynomial.evalRingHom 1) xx = 0 := by simp [xx]
  have h0 : PowerSeries.map (Polynomial.evalRingHom 0) xx = -1 := by simp [xx]
  rw [map_mul, map_sub, map_mul, map_one, eval_lift, h0] at e
  rw [Ls_minus, map_mul, map_mul, h0, h1]
  linear_combination e

/-! ### Constant terms -/

theorem cc_C (U V : List Bool) : constantCoeff (C U V) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [C, ov, Overlap]

theorem cc_w {A B : List Bool} (h : Pair A B) : constantCoeff (w A) = 0 := by
  simp [w, neA h]

theorem cc_s : constantCoeff s = 1 := by simp [s]

/-! ### Bob's series -/

theorem serB_eq {A B : List Bool} (h : Pair A B) {φ ψ g : ℚ⟦X⟧}
    (hφ : constantCoeff φ = 1) (hψ : constantCoeff ψ = 1) (hd : φ = ψ + C A A - C B B)
    (hZ : s * (ψ * (φ - 1)) = Zp A B) (hg : s * (φ + ψ - 1) * g = 1) :
    s * ψ * serB A B = w A * E A B * g := by
  obtain ⟨F, hF⟩ := exists_inv (φ - 1) (by simp [hφ])
  obtain ⟨G, hG⟩ := exists_inv (ψ - 1) (by simp [hψ])
  have hF' := congrArg plus hF
  have hG' := congrArg minus hG
  rw [map_mul, map_sub, map_mul, map_one, plus_lift, plus_xx] at hF'
  rw [map_mul, map_sub, map_mul, map_one, minus_lift, minus_xx] at hG'
  have nT (i : ℤ) : con (1 - T i) = -con (T i - 1) := by rw [← map_neg, neg_sub]
  have hs : up s = 1 - 2 * X := by
    have : up 2 = 2 := map_ofNat up 2
    simp [s, this]
  have hw : up (w A) = X ^ A.length := by simp [w]
  have e1 := drop_last h
  have e2 := append_word h A rfl
  have e3 := append_word h B h.len.symm
  rw [ite_eq_left rfl, ite_eq_right h.ne.symm] at e2
  rw [ite_eq_right h.ne, ite_eq_left rfl] at e3
  rw [nT, nT, ← hs] at e1
  rw [nT, nT, ← hw] at e2 e3
  have hxy : (1 + con (T 1 - 1)) * (1 + con (T (-1) - 1)) = 1 := by
    rw [map_sub, map_sub, map_one, add_sub_cancel, add_sub_cancel, ← map_mul, ← T_add]
    simp
  have H := solve hxy e1 e2 e3
  have hS := fractions (a := up (C A A)) (b := up (C B B)) (c := up (C A B))
    (d := up (C B A)) (E := up (E A B)) (f := up (φ - 1)) (h := up (ψ - 1)) (g := up g) hxy
    (by
      convert H using 3
      simp only [E, map_add, map_sub, map_one])
    (by rw [← map_add, ← map_sub]; congr 1; rw [hd]; ring)
    (by
      have := congrArg up hZ
      simp only [Zp, xi, map_add, map_sub, map_mul, map_one] at this ⊢
      linear_combination this)
    (by
      have := congrArg up hg
      simp only [map_add, map_sub, map_mul, map_one] at this ⊢
      linear_combination this) hF' hG'
  rw [← plus_xx, ← minus_xx, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at hS
  have hL := congrArg Ls hS
  rw [Ls_up_mul, Ls_S, Ls_add, Ls_one, Ls_up_mul, Ls_add, Ls_plus] at hL
  have hf := Ls_fraction _ G hG
  linear_combination ψ * hL + w A * E A B * g * hf

theorem serA_eq_swap (A B : List Bool) : serA A B = serB B A := rfl

theorem w_swap {A B : List Bool} (h : Pair A B) : w B = w A := by rw [w, w, h.len]

theorem E_swap (A B : List Bool) : E B A = E A B := by unfold E; ring

end GF

open GF in
/-- The generating functions of the signed count. -/
theorem gf {A B : List Bool} (h : Pair A B) : ∃ φ ψ g : ℚ⟦X⟧,
    constantCoeff φ = 1 ∧ constantCoeff ψ = 1 ∧ constantCoeff g = 1 ∧
    φ = ψ + C A A - C B B ∧
    s * (ψ * (ψ - kap A B)) = Zp A B ∧
    s * (φ + ψ - 1) * g = 1 ∧
    s * ψ * serB A B = w A * E A B * g ∧
    s * φ * serA A B = w A * E A B * g := by
  have hs : s * s⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [cc_s])
  obtain ⟨ψ, hψ, hr⟩ := exists_root (kap A B) (s⁻¹ * Zp A B) (by simp [kap, cc_C])
    (by simp [Zp, xi, cc_C, cc_w h])
  have hZ : s * (ψ * (ψ - kap A B)) = Zp A B := by
    rw [hr]; linear_combination Zp A B * hs
  set φ := ψ + C A A - C B B with hd
  have hφ : constantCoeff φ = 1 := by simp [hd, hψ, cc_C]
  have hc : constantCoeff (s * (φ + ψ - 1)) = 1 := by simp [hφ, hψ, cc_s]
  have hg : s * (φ + ψ - 1) * (s * (φ + ψ - 1))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hc])
  have hZ1 : s * (ψ * (φ - 1)) = Zp A B := by
    rw [← hZ, hd, kap]; ring
  have h' : Pair B A := ⟨h.len.symm, h.len ▸ h.two, h.ne.symm⟩
  have hZ2 : s * (φ * (ψ - 1)) = Zp B A := by
    have e : Zp B A = Zp A B - s * (C A A - C B B) := by
      simp only [Zp, xi, w_swap h, E_swap A B]; ring
    rw [e, ← hZ1, hd]; ring
  refine ⟨φ, ψ, (s * (φ + ψ - 1))⁻¹, hφ, hψ, by rw [PowerSeries.constantCoeff_inv, hc, inv_one], hd, hZ, hg,
    serB_eq h hφ hψ hd hZ1 hg, ?_⟩
  have := serB_eq h' hψ hφ (by rw [hd]; ring) hZ2 (g := (s * (φ + ψ - 1))⁻¹)
    (by rw [add_comm ψ φ]; exact hg)
  rwa [w_swap h, E_swap A B, ← serA_eq_swap] at this

end Connected.AliceBob
