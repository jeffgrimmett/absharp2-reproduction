import Connected.AliceBob.GF

/-!
# The averaging identity

Let `v_y = N_y / (s N_y + y w E)`, where `N_y = κ² + y ξ`. The mean of `y ^ r` over
`y = 4 sin² θ`, `0 ≤ θ ≤ π`, is the central binomial coefficient, and the mean of the `n`-th
coefficient of `v_y` is `2 ^ n - 2 cntB n` (`averaging_identity'`). So if every coefficient of `v_y`
is positive for each `y` in `[0, 4]`, then `2 cntB n < 2 ^ n` (`average'`).

Both take the generating functions of the paper as a hypothesis, `GFStatement`; `averaging_identity`
and `average` are the same statements with that hypothesis supplied by `gf`.
-/

namespace Connected.AliceBob

open PowerSeries

/-- The statement of the theorem `gf` for the pair `A`, `B`. -/
def GFStatement (A B : List Bool) : Prop := ∃ φ ψ g : ℚ⟦X⟧,
    constantCoeff φ = 1 ∧ constantCoeff ψ = 1 ∧ constantCoeff g = 1 ∧
    φ = ψ + C A A - C B B ∧
    s * (ψ * (ψ - kap A B)) = Zp A B ∧
    s * (φ + ψ - 1) * g = 1 ∧
    s * ψ * serB A B = w A * E A B * g ∧
    s * φ * serA A B = w A * E A B * g

namespace Average

/-! ### The central binomial series -/

/-- `∑ centralBinom r X ^ r`. -/
noncomputable def cbS : ℝ⟦X⟧ := PowerSeries.mk fun r => (r.centralBinom : ℝ)

/-- `∑ centralBinom (r + 1) X ^ r`. -/
noncomputable def cbT : ℝ⟦X⟧ := PowerSeries.mk fun r => ((r + 1).centralBinom : ℝ)

lemma cbS_eq : cbS = 1 + X * cbT := by
  ext n
  cases n with
  | zero => simp [cbS]
  | succ n => simp [cbS, cbT, coeff_succ_X_mul, coeff_one]

lemma cbS_ode : (1 - 4 * X) * derivative cbS = 2 * cbS := by
  have e4 : (4 : ℝ⟦X⟧) = PowerSeries.C (4 : ℝ) := (map_ofNat _ 4).symm
  have e2 : (2 : ℝ⟦X⟧) = PowerSeries.C (2 : ℝ) := (map_ofNat _ 2).symm
  ext n
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ)
      = 2 * (2 * n + 1) * (n.centralBinom : ℝ) := by exact_mod_cast h
  rw [e4, e2, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul]
  cases n with
  | zero =>
    simp [cbS, coeff_derivative] at h' ⊢
    exact h'
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [coeff_derivative, cbS, coeff_mk]
    push_cast at h' ⊢
    linarith

lemma cbS_sq : cbS ^ 2 * (1 - 4 * X) = 1 := by
  apply derivative.ext
  · have h4 : derivative (4 : ℝ⟦X⟧) = 0 := by
      rw [show (4 : ℝ⟦X⟧) = PowerSeries.C (4 : ℝ) from (map_ofNat _ 4).symm, derivative_C]
    have h1 : derivative (1 : ℝ⟦X⟧) = 0 := by
      rw [show (1 : ℝ⟦X⟧) = PowerSeries.C (1 : ℝ) from (map_one _).symm, derivative_C]
    have hX : derivative (X : ℝ⟦X⟧) = 1 := derivative_X
    simp only [pow_two, Derivation.leibniz, map_sub, h4, h1, hX, smul_eq_mul]
    linear_combination 2 * cbS * cbS_ode
  · simp [cbS]

/-! ### Substitution, coefficient by coefficient -/

lemma coeff_pow_eq_zero {T : ℝ⟦X⟧} (hT : constantCoeff T = 0) {q r : ℕ} (h : q < r) :
    coeff q (T ^ r) = 0 :=
  X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hT) r) q h

lemma coeff_mul_subst {T : ℝ⟦X⟧} (hT : constantCoeff T = 0) (D f : ℝ⟦X⟧) (n : ℕ) :
    coeff n (D * f.subst T) = ∑ r ∈ Finset.range (n + 1), coeff r f * coeff n (D * T ^ r) := by
  have hs : ∀ q ≤ n, coeff q (f.subst T)
      = ∑ r ∈ Finset.range (n + 1), coeff r f * coeff q (T ^ r) := by
    intro q hq
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hT),
      finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
    · simp
    · intro r hr
      by_contra hr'
      apply hr
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hr'
      simp [coeff_pow_eq_zero hT (show q < r by omega)]
  simp only [coeff_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hs p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega), Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-! ### The algebra -/

/-- With `T = -ψ (ψ - K) / K²` and `ρ = 2 ψ - K`, one has `ψ cbT(T) ρ = 2 K²`. -/
lemma cbT_subst {K ψ T : ℝ⟦X⟧} (hK : constantCoeff K = 1) (hψ : constantCoeff ψ = 1)
    (hT : T * K ^ 2 = -(ψ * (ψ - K))) : ψ * cbT.subst T * (2 * ψ - K) = 2 * K ^ 2 := by
  have hT0 : constantCoeff T = 0 := by
    have := congrArg constantCoeff hT
    simpa [hK, hψ] using this
  have hs := HasSubst.of_constantCoeff_zero' hT0
  have hK0 : K ≠ 0 := by rintro rfl; simp at hK
  have hψ0 : ψ ≠ 0 := by rintro rfl; simp at hψ
  have h1 : cbS.subst T = 1 + T * cbT.subst T := by
    have := congrArg (substAlgHom (R := ℝ) hs) cbS_eq
    rw [map_add, map_mul, map_one, substAlgHom_X, coe_substAlgHom] at this
    exact this
  have h2 : (cbS.subst T) ^ 2 * (1 - 4 * T) = 1 := by
    have := congrArg (substAlgHom (R := ℝ) hs) cbS_sq
    rw [map_mul, map_pow, map_sub, map_mul, map_one, map_ofNat, substAlgHom_X,
      coe_substAlgHom] at this
    exact this
  have hc : constantCoeff (cbS.subst T) = 1 := by rw [h1]; simp [hT0]
  generalize (cbS.subst T : ℝ⟦X⟧) = I at h1 h2 hc
  by_cases hψK : ψ = K
  · have : T = 0 := by
      have : T * K ^ 2 = 0 := by rw [hT, hψK]; ring
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hK0)
    have hJ : (cbT.subst (0 : ℝ⟦X⟧) : ℝ⟦X⟧) = 2 := by
      ext n
      have := coeff_mul_subst (T := 0) (by simp) 1 cbT n
      rw [one_mul] at this
      rw [this, Finset.sum_eq_single 0]
      · rw [show (2 : ℝ⟦X⟧) = PowerSeries.C (2 : ℝ) from (map_ofNat _ 2).symm]
        simp [cbT, coeff_one, coeff_C, Nat.centralBinom, Nat.choose]
      · intro r _ hr; simp [hr]
      · simp
    rw [this, hJ, hψK]; ring
  · have hsq : (I * (2 * ψ - K) - K) * (I * (2 * ψ - K) + K) = 0 := by
      linear_combination K ^ 2 * h2 + 4 * I ^ 2 * hT
    have hne : I * (2 * ψ - K) + K ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      rw [map_add, map_mul, map_sub, map_mul, hc, hψ, hK, map_ofNat, map_zero] at this
      norm_num at this
    have hI := (mul_eq_zero.1 hsq).resolve_right hne
    apply mul_left_cancel₀ (sub_ne_zero.2 hψK)
    rw [h1] at hI
    linear_combination (-K ^ 2) * hI + (cbT.subst T) * (2 * ψ - K) * hT

/-- The coefficients of `v_y` are polynomials in `y`; replacing `y ^ r` by the central binomial
coefficient gives the coefficients of `1 / s - 2 B`. -/
lemma expansion {S K x W ψ g G : ℝ⟦X⟧} (hS : constantCoeff S = 1) (hK : constantCoeff K = 1)
    (hψ : constantCoeff ψ = 1)
    (h1 : S * (ψ * (ψ - K)) = S * x + W) (h2 : S * (2 * ψ - K) * g = 1)
    (h3 : S * ψ * G = W * g) (n : ℕ) :
    ∃ c : ℕ → ℝ,
      (∀ (y : ℝ) (v : ℝ⟦X⟧),
        (S * K ^ 2 + PowerSeries.C y * (S * x + W)) * v = K ^ 2 + PowerSeries.C y * x →
        coeff n v = coeff n S⁻¹ - ∑ r ∈ Finset.range (n + 1), c r * y ^ (r + 1)) ∧
      coeff n S⁻¹ - ∑ r ∈ Finset.range (n + 1), c r * ((r + 1).centralBinom : ℝ)
        = coeff n (S⁻¹ - 2 * G) := by
  have hS1 : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hS])
  have hK1 : K * K⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hK])
  have hK0 : K ≠ 0 := by rintro rfl; simp at hK
  have hS0 : S ≠ 0 := by rintro rfl; simp at hS
  have hψ0 : ψ ≠ 0 := by rintro rfl; simp at hψ
  generalize S⁻¹ = S' at *
  generalize K⁻¹ = K' at *
  obtain ⟨T, hTd⟩ : ∃ T, T = -(ψ * (ψ - K)) * K' ^ 2 := ⟨_, rfl⟩
  have hK2 : K ^ 2 * K' ^ 2 = 1 := by rw [← mul_pow, hK1, one_pow]
  have hT : T * K ^ 2 = -(ψ * (ψ - K)) := by
    rw [hTd]; linear_combination (-(ψ * (ψ - K))) * hK2
  have hT0 : constantCoeff T = 0 := by simp [hTd, hK, hψ]
  -- the common factor
  obtain ⟨D, hD⟩ : ∃ D, D = W * S' ^ 2 * K' ^ 2 := ⟨_, rfl⟩
  have hD' : D * (S ^ 2 * K ^ 2) = W := by
    rw [hD]
    linear_combination W * (S' ^ 2 * S ^ 2 * hK2 + (S * S' + 1) * hS1)
  refine ⟨fun r => coeff n (D * T ^ r), fun y v hv => ?_, ?_⟩
  · have hyT : constantCoeff (PowerSeries.C y * T) = 0 := by simp [hT0]
    -- the geometric series
    obtain ⟨Q, hQd⟩ : ∃ Q : ℝ⟦X⟧, Q = PowerSeries.mk fun r => y ^ r := ⟨_, rfl⟩
    have hQ : Q * (1 - PowerSeries.C y * X) = 1 := by
      rw [hQd]; ext m
      cases m with
      | zero => simp
      | succ m =>
        rw [mul_sub, mul_one, mul_left_comm, map_sub, coeff_C_mul, coeff_succ_mul_X]
        simp [coeff_one, pow_succ, mul_comm]
    have hs := HasSubst.of_constantCoeff_zero' hT0
    have hq : Q.subst T * (1 - PowerSeries.C y * T) = 1 := by
      have := congrArg (substAlgHom (R := ℝ) hs) hQ
      have hC : substAlgHom (R := ℝ) hs (PowerSeries.C y) = PowerSeries.C y :=
        (substAlgHom (R := ℝ) hs).commutes y
      rw [map_mul, map_sub, map_mul, map_one, substAlgHom_X, hC, coe_substAlgHom] at this
      exact this
    have key : v = S' - PowerSeries.C y * (D * Q.subst T) := by
      have hu : S * K ^ 2 + PowerSeries.C y * (S * x + W)
          = S * K ^ 2 * (1 - PowerSeries.C y * T) := by
        rw [← h1]; linear_combination (S * PowerSeries.C y) * hT
      have hne : S * K ^ 2 + PowerSeries.C y * (S * x + W) ≠ 0 := by
        rw [hu]
        refine mul_ne_zero (mul_ne_zero hS0 (pow_ne_zero _ hK0)) ?_
        intro h; rw [h, mul_zero] at hq; exact zero_ne_one hq
      apply mul_left_cancel₀ hne
      rw [hv]
      apply mul_left_cancel₀ hS0
      have e : (S * K ^ 2 + PowerSeries.C y * (S * x + W)) * (D * Q.subst T) * S = W := by
        rw [hu]; linear_combination D * S ^ 2 * K ^ 2 * hq + hD'
      linear_combination PowerSeries.C y * e
        - (S * K ^ 2 + PowerSeries.C y * (S * x + W)) * hS1
    rw [key, map_sub, coeff_C_mul, coeff_mul_subst hT0, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hQd, coeff_mk]; ring
  · have hJ := cbT_subst hK hψ hT
    have e : 2 * G = D * cbT.subst T := by
      have hρ : 2 * ψ - K ≠ 0 := by
        intro h; rw [h] at h2; simp at h2
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hS0)
        (pow_ne_zero 2 hK0)) hψ0) hρ)
      linear_combination 2 * S * K ^ 2 * (2 * ψ - K) * h3 + 2 * K ^ 2 * W * h2
        - S ^ 2 * K ^ 2 * D * hJ - 2 * K ^ 2 * hD'
    rw [map_sub, e, coeff_mul_subst hT0]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [cbT, coeff_mk]; ring

/-! ### The mean -/

lemma centralBinom_prod (r : ℕ) :
    (4 : ℝ) ^ r * ∏ i ∈ Finset.range r, (2 * (i : ℝ) + 1) / (2 * i + 2) = r.centralBinom := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : ((r : ℝ) + 1) * ((r + 1).centralBinom : ℝ)
        = 2 * (2 * r + 1) * (r.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ r
    have hr : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.prod_range_succ]
    apply mul_left_cancel₀ hr
    rw [h, ← ih]
    field_simp
    ring

/-- The mean of `(4 sin² θ) ^ r` is the central binomial coefficient. -/
lemma integral_pow (r : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, (4 * Real.sin θ ^ 2) ^ r = Real.pi * r.centralBinom := by
  simp_rw [mul_pow, ← pow_mul]
  rw [intervalIntegral.integral_const_mul, integral_sin_pow_even, ← centralBinom_prod]
  ring

lemma integral_poly (c : ℕ → ℝ) (d : ℝ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, (d - ∑ r ∈ Finset.range m, c r * (4 * Real.sin θ ^ 2) ^ (r + 1))
      = Real.pi * (d - ∑ r ∈ Finset.range m, c r * ((r + 1).centralBinom : ℝ)) := by
  rw [intervalIntegral.integral_sub (by simp)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_finsetSum
      (fun r _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [intervalIntegral.integral_const, mul_sub, Finset.mul_sum]
  simp only [sub_zero, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

/-! ### Passage to `ℝ` -/

lemma y_mem (θ : ℝ) : 0 ≤ 4 * Real.sin θ ^ 2 ∧ 4 * Real.sin θ ^ 2 ≤ 4 :=
  ⟨by positivity, by nlinarith [Real.sin_sq_le_one θ]⟩

/-- The equation which defines `v_y`. -/
def IsV (A B : List Bool) (y : ℝ) (v : ℝ⟦X⟧) : Prop :=
  (((s * (kap A B) ^ 2).map (algebraMap ℚ ℝ)) + PowerSeries.C y * (Zp A B).map (algebraMap ℚ ℝ)) * v
    = ((kap A B) ^ 2).map (algebraMap ℚ ℝ) + PowerSeries.C y * (xi A B).map (algebraMap ℚ ℝ)

lemma constantCoeff_C (U V : List Bool) : constantCoeff (C U V) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, C, coeff_mk, ov, ite_eq_right]
  rintro ⟨h, -⟩
  omega

lemma constantCoeff_s : constantCoeff s = 1 := by simp [s]

lemma constantCoeff_kap (A B : List Bool) : constantCoeff (kap A B) = 1 := by
  simp [kap, constantCoeff_C]

lemma s_mul_two_pow : s * (PowerSeries.mk fun n => (2 : ℚ) ^ n) = 1 := by
  ext n
  rw [s, show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) from (map_ofNat _ 2).symm, sub_mul, one_mul,
    mul_assoc, map_sub, coeff_C_mul]
  cases n with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul]; simp [coeff_one, pow_succ, mul_comm]

/-- For each `n` the coefficient of `v_y` is an explicit polynomial in `y`, whose mean is
`2 ^ n - 2 cntB n`. -/
lemma poly {A B : List Bool} (hgf : GFStatement A B) (n : ℕ) : ∃ (c : ℕ → ℝ) (d : ℝ),
    (∀ y v, IsV A B y v →
      coeff n v = d - ∑ r ∈ Finset.range (n + 1), c r * y ^ (r + 1)) ∧
    d - ∑ r ∈ Finset.range (n + 1), c r * ((r + 1).centralBinom : ℝ)
      = 2 ^ n - 2 * cntB A B n := by
  obtain ⟨φ, ψ, g, -, hψ, -, hφ, h1, h2, h3, -⟩ := hgf
  have hρ : φ + ψ - 1 = 2 * ψ - kap A B := by rw [hφ, kap]; ring
  rw [hρ] at h2
  let m : ℚ⟦X⟧ →+* ℝ⟦X⟧ := PowerSeries.map (algebraMap ℚ ℝ)
  have hm : ∀ f, PowerSeries.map (algebraMap ℚ ℝ) f = m f := fun _ => rfl
  have hc : ∀ f, constantCoeff f = 1 → constantCoeff (m f) = 1 := by
    intro f hf
    rw [← coeff_zero_eq_constantCoeff_apply] at hf ⊢
    simp only [m, coeff_map, hf, map_one]
  have hS := hc _ constantCoeff_s
  obtain ⟨c, hv, hmean⟩ := expansion (S := m s) (K := m (kap A B)) (x := m (xi A B))
    (W := m (w A * E A B)) (ψ := m ψ) (g := m g) (G := m (serB A B)) hS
    (hc _ (constantCoeff_kap A B)) (hc _ hψ)
    (by simpa only [map_mul, map_sub, map_add, Zp] using congrArg m h1)
    (by simpa only [map_mul, map_sub, map_ofNat, map_one] using congrArg m h2)
    (by simpa only [map_mul] using congrArg m h3) n
  refine ⟨c, _, fun y v h => hv y v ?_, hmean.trans ?_⟩
  · simpa only [IsV, hm, map_mul, map_pow, Zp, map_add] using h
  · have hinv : (m s)⁻¹ = m (PowerSeries.mk fun n => (2 : ℚ) ^ n) := by
      rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [hS]), mul_comm, ← map_mul, s_mul_two_pow,
        map_one]
    rw [hinv, show (2 : ℝ⟦X⟧) = PowerSeries.C (2 : ℝ) from (map_ofNat _ 2).symm, map_sub,
      coeff_C_mul]
    simp [m, serB]

lemma constantCoeff_Zp {A B : List Bool} (hgf : GFStatement A B) :
    constantCoeff (Zp A B) = 0 := by
  obtain ⟨φ, ψ, g, -, hψ, -, -, h1, -⟩ := hgf
  rw [← h1]
  simp [hψ, constantCoeff_kap]

lemma exists_isV {A B : List Bool} (hgf : GFStatement A B) (y : ℝ) : ∃ v, IsV A B y v := by
  refine ⟨(((s * (kap A B) ^ 2).map (algebraMap ℚ ℝ))
    + PowerSeries.C y * (Zp A B).map (algebraMap ℚ ℝ))⁻¹ * (((kap A B) ^ 2).map (algebraMap ℚ ℝ)
    + PowerSeries.C y * (xi A B).map (algebraMap ℚ ℝ)), ?_⟩
  rw [IsV, ← mul_assoc, PowerSeries.mul_inv_cancel, one_mul]
  rw [← coeff_zero_eq_constantCoeff_apply, map_add, coeff_C_mul, coeff_map, coeff_map,
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_Zp hgf]
  simp [constantCoeff_s, constantCoeff_kap]

end Average

open Average

/-- **The averaging identity.** The mean over `y = 4 sin² θ` of the `n`-th coefficient of
`v_y = N_y / (s N_y + y w E)`, where `N_y = κ² + y ξ`, is `2 ^ n - 2 cntB n`. -/
theorem averaging_identity' {A B : List Bool} (hgf : GFStatement A B) (v : ℝ → ℝ⟦X⟧)
    (hv : ∀ y : ℝ, 0 ≤ y → y ≤ 4 →
      (((s * (kap A B) ^ 2).map (algebraMap ℚ ℝ)) + PowerSeries.C y * (Zp A B).map (algebraMap ℚ ℝ))
          * v y
        = ((kap A B) ^ 2).map (algebraMap ℚ ℝ) + PowerSeries.C y * (xi A B).map (algebraMap ℚ ℝ))
    (n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, coeff n (v (4 * Real.sin θ ^ 2))
      = Real.pi * (2 ^ n - 2 * cntB A B n) := by
  obtain ⟨c, d, hc, hmean⟩ := poly hgf n
  rw [← hmean, ← integral_poly]
  congr 1
  funext θ
  exact hc _ _ (hv _ (y_mem θ).1 (y_mem θ).2)

/-- `average`, with the statement of `gf` as a hypothesis. -/
theorem average' {A B : List Bool} (hgf : GFStatement A B)
    (H : ∀ y : ℝ, 0 ≤ y → y ≤ 4 → ∀ v : ℝ⟦X⟧,
      (((s * (kap A B) ^ 2).map (algebraMap ℚ ℝ)) + PowerSeries.C y * (Zp A B).map (algebraMap ℚ ℝ)) * v
        = ((kap A B) ^ 2).map (algebraMap ℚ ℝ) + PowerSeries.C y * (xi A B).map (algebraMap ℚ ℝ) →
      ∀ n, 0 < coeff n v) (n : ℕ) : 2 * cntB A B n < 2 ^ n := by
  obtain ⟨c, d, hc, hmean⟩ := poly hgf n
  have hpos : 0 < ∫ θ in (0 : ℝ)..Real.pi,
      (d - ∑ r ∈ Finset.range (n + 1), c r * (4 * Real.sin θ ^ 2) ^ (r + 1)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun θ => ?_) Real.pi_pos
    obtain ⟨v, hv⟩ := exists_isV hgf (4 * Real.sin θ ^ 2)
    rw [← hc _ v hv]
    exact H _ (y_mem θ).1 (y_mem θ).2 v hv n
  rw [integral_poly, hmean] at hpos
  have h := pos_of_mul_pos_right hpos Real.pi_pos.le
  have h' : (2 * cntB A B n : ℝ) < 2 ^ n := by linarith
  exact_mod_cast h'

/-- **The averaging identity** for a pair of words. -/
theorem averaging_identity {A B : List Bool} (h : Pair A B) (v : ℝ → ℝ⟦X⟧)
    (hv : ∀ y : ℝ, 0 ≤ y → y ≤ 4 →
      (((s * (kap A B) ^ 2).map (algebraMap ℚ ℝ)) + PowerSeries.C y * (Zp A B).map (algebraMap ℚ ℝ))
          * v y
        = ((kap A B) ^ 2).map (algebraMap ℚ ℝ) + PowerSeries.C y * (xi A B).map (algebraMap ℚ ℝ))
    (n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, coeff n (v (4 * Real.sin θ ^ 2))
      = Real.pi * (2 ^ n - 2 * cntB A B n) :=
  averaging_identity' (gf h) v hv n

/-- If every coefficient of `v_y` is positive for each `y` in `[0, 4]`, then `2 cntB n < 2 ^ n`. -/
theorem average {A B : List Bool} (h : Pair A B)
    (H : ∀ y : ℝ, 0 ≤ y → y ≤ 4 → ∀ v : ℝ⟦X⟧,
      (((s * (kap A B) ^ 2).map (algebraMap ℚ ℝ)) + PowerSeries.C y * (Zp A B).map (algebraMap ℚ ℝ)) * v
        = ((kap A B) ^ 2).map (algebraMap ℚ ℝ) + PowerSeries.C y * (xi A B).map (algebraMap ℚ ℝ) →
      ∀ n, 0 < coeff n v) (n : ℕ) : 2 * cntB A B n < 2 ^ n :=
  average' (gf h) H n

end Connected.AliceBob
