import Connected.AliceBob.Defs

/-!
# Long words: a weighted `ℓ¹` norm on power series

`P M f` is the sum of `‖f_n‖ τ ^ n` over `n < M`, where `τ = 27/50`. Truncation keeps every sum
finite. We bound the norm of the inverse of `N_y`, and we show that a small norm of `E / N_y`
forces the coefficients of `v_y` to grow.
-/

namespace Connected.AliceBob.Long

open PowerSeries Finset

/-- The truncated norm. -/
noncomputable def P (M : ℕ) (f : ℂ⟦X⟧) : ℝ := ∑ n ∈ range M, ‖coeff n f‖ * (27 / 50 : ℝ) ^ n

theorem P_nonneg (M : ℕ) (f : ℂ⟦X⟧) : 0 ≤ P M f := sum_nonneg fun _ _ => by positivity

theorem P_add (M : ℕ) (f g : ℂ⟦X⟧) : P M (f + g) ≤ P M f + P M g := by
  unfold P
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [← add_mul, map_add]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem P_neg (M : ℕ) (f : ℂ⟦X⟧) : P M (-f) = P M f := by simp [P]

theorem P_sub (M : ℕ) (f g : ℂ⟦X⟧) : P M (f - g) ≤ P M f + P M g := by
  rw [sub_eq_add_neg, ← P_neg M g]; exact P_add _ _ _

theorem P_mul (M : ℕ) (f g : ℂ⟦X⟧) : P M (f * g) ≤ P M f * P M g := by
  unfold P
  rw [sum_mul_sum, ← sum_product']
  refine le_trans ?_ (sum_fiberwise_le_sum_of_sum_fiber_nonneg (t := range M)
    (g := fun p : ℕ × ℕ => p.1 + p.2) (fun _ _ => sum_nonneg fun _ _ => by positivity))
  refine sum_le_sum fun n hn => ?_
  have hn := mem_range.1 hn
  have : (range M ×ˢ range M).filter (fun p : ℕ × ℕ => p.1 + p.2 = n) = antidiagonal n := by
    ext ⟨i, j⟩; simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal]; omega
  rw [this, coeff_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun p hp => le_of_eq ?_
  rw [← HasAntidiagonal.mem_antidiagonal.1 hp, norm_mul, pow_add]; ring

theorem P_C_mul (M : ℕ) (z : ℂ) (f : ℂ⟦X⟧) : P M (PowerSeries.C z * f) = ‖z‖ * P M f := by
  simp [P, mul_sum, mul_assoc]

theorem P_X_pow (M n : ℕ) : P M (X ^ n) ≤ (27 / 50 : ℝ) ^ n := by
  unfold P
  simp only [coeff_X_pow, apply_ite norm, norm_one, norm_zero, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq' (range M) n]
  split_ifs
  · exact le_rfl
  · positivity

theorem P_one (M : ℕ) : P M 1 ≤ 1 := by simpa using P_X_pow M 0

theorem P_inv {M : ℕ} {u f : ℂ⟦X⟧} (h : u * (1 - f) = 1) : P M u * (1 - P M f) ≤ 1 := by
  have h1 : u = 1 + u * f := by linear_combination h
  have h2 : P M u ≤ 1 + P M u * P M f := by
    conv_lhs => rw [h1]
    exact (P_add _ _ _).trans (add_le_add (P_one M) (P_mul _ _ _))
  linarith

/-- A series with coefficients of modulus at most one. -/
theorem P_tail {f : ℂ⟦X⟧} (hf : ∀ n, ‖coeff n f‖ ≤ 1) (m M : ℕ) :
    P M f ≤ (∑ n ∈ range m, ‖coeff n f‖ * (27 / 50 : ℝ) ^ n) + (27 / 50 : ℝ) ^ m * (50 / 23) := by
  have key : ∀ r, P (m + r) f ≤ (∑ n ∈ range m, ‖coeff n f‖ * (27 / 50 : ℝ) ^ n)
      + (27 / 50 : ℝ) ^ m * (50 / 23) * (1 - (27 / 50 : ℝ) ^ r) := by
    intro r
    induction r with
    | zero => simp [P]
    | succ r ih =>
      have : P (m + (r + 1)) f = P (m + r) f + ‖coeff (m + r) f‖ * (27 / 50 : ℝ) ^ (m + r) := by
        unfold P; rw [← add_assoc, sum_range_succ]
      have h2 : ‖coeff (m + r) f‖ * (27 / 50 : ℝ) ^ (m + r) ≤ 1 * (27 / 50 : ℝ) ^ (m + r) :=
        mul_le_mul_of_nonneg_right (hf _) (by positivity)
      rw [this, pow_succ]
      rw [pow_add] at h2 ⊢
      linarith
  have h1 : P M f ≤ P (m + M) f :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
  refine h1.trans ((key M).trans ?_)
  have : 0 ≤ (27 / 50 : ℝ) ^ m * (50 / 23) * (27 / 50 : ℝ) ^ M := by positivity
  linarith

/-- The case in which the first `m` coefficients vanish. -/
theorem P_order {f : ℂ⟦X⟧} (hf : ∀ n, ‖coeff n f‖ ≤ 1) {m : ℕ} (h0 : ∀ n < m, coeff n f = 0)
    (M : ℕ) : P M f ≤ (27 / 50 : ℝ) ^ m * (50 / 23) := by
  refine (P_tail hf m M).trans ?_
  rw [sum_eq_zero fun n hn => by rw [h0 n (mem_range.1 hn)]; simp]
  simp

theorem P_order' {f : ℂ⟦X⟧} (hf : ∀ n, ‖coeff n f‖ ≤ 1) {m : ℕ} (h0 : ∀ n < m, coeff n f = 0)
    (h1 : coeff (m + 1) f = 0) (M : ℕ) :
    P M f ≤ (27 / 50 : ℝ) ^ m * (1 + (27 / 50) ^ 2 * (50 / 23)) := by
  refine (P_tail hf (m + 2) M).trans ?_
  rw [sum_range_succ, sum_range_succ,
    sum_eq_zero fun n hn => by rw [h0 n (mem_range.1 hn)]; simp, h1, pow_add _ m 2]
  have := mul_le_mul_of_nonneg_right (hf m) (show (0 : ℝ) ≤ (27 / 50 : ℝ) ^ m by positivity)
  simp only [norm_zero]
  linarith

/-- The growth of the coefficients of `v`. -/
theorem growth {k : ℕ} (hk : 1 ≤ k) {N E u : ℂ⟦X⟧} {v : ℝ⟦X⟧} {y : ℝ} (hy : 0 ≤ y)
    (hu : u * N = 1)
    (h : ((1 - 2 * X) * N + PowerSeries.C (y : ℂ) * (X ^ k * E)) * v.map Complex.ofRealHom = N)
    (hP : ∀ M, y * (27 / 50 : ℝ) ^ (k - 1) * P M (E * u) ≤ 2 - 50 / 27) (n : ℕ) :
    0 < coeff n v := by
  set V := v.map Complex.ofRealHom with hV
  have h1 : V = 1 + 2 * (X * V) - PowerSeries.C (y : ℂ) * (X ^ k * (E * u * V)) := by
    linear_combination u * h + (1 - V * (1 - 2 * X)) * hu
  have hVc : ∀ i, coeff i V = ((coeff i v : ℝ) : ℂ) := fun i => by simp [hV]
  suffices H : ∀ n, 0 < coeff n v ∧ ∀ j ≤ n, 0 ≤ coeff j v ∧
      coeff j v ≤ (27 / 50 : ℝ) ^ (n - j) * coeff n v from
    (H n).1
  intro n
  induction n with
  | zero =>
    have h2 := congrArg (coeff 0) h1
    have : (coeff 0 v : ℝ) = 1 := by
      have h3 : coeff 0 (X ^ k * (E * u * V)) = 0 := by
        rw [coeff_X_pow_mul', ite_eq_right (by omega)]
      rw [hVc, map_sub, map_add, coeff_C_mul, h3] at h2
      have h4 : coeff 0 (2 * (X * V)) = 0 := by simp
      rw [h4] at h2
      simp only [coeff_zero_eq_constantCoeff, map_one, add_zero, mul_zero, sub_zero] at h2
      simpa using h2
    refine ⟨by rw [this]; norm_num, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simp [this]
  | succ n ih =>
    obtain ⟨hpos, hle⟩ := ih
    have h2 := congrArg (coeff (n + 1)) h1
    have h4 : coeff (n + 1) (2 * (X * V)) = 2 * ((coeff n v : ℝ) : ℂ) := by
      rw [show (2 : ℂ⟦X⟧) * (X * V) = X * V + X * V by ring, map_add, coeff_succ_X_mul, hVc]; ring
    rw [hVc, map_sub, map_add, coeff_C_mul, h4, coeff_X_pow_mul', coeff_one,
      ite_eq_right (by omega), zero_add] at h2
    set W : ℂ := if k ≤ n + 1 then coeff (n + 1 - k) (E * u * V) else 0 with hW
    have hWn : ‖W‖ ≤ (27 / 50 : ℝ) ^ (k - 1) * P (n + 1) (E * u) * coeff n v := by
      rw [hW]
      split_ifs with hkn
      · rw [coeff_mul]
        refine (norm_sum_le _ _).trans ?_
        rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have : ∀ i ∈ range (n + 1 - k + 1),
            ‖coeff i (E * u) * coeff (n + 1 - k - i) V‖ ≤
              ‖coeff i (E * u)‖ * (27 / 50 : ℝ) ^ i * ((27 / 50 : ℝ) ^ (k - 1) * coeff n v) := by
          intro i hi
          have hi := mem_range.1 hi
          obtain ⟨hp, hj⟩ := hle (n + 1 - k - i) (by omega)
          rw [norm_mul, hVc, Complex.norm_real, Real.norm_of_nonneg hp, mul_assoc]
          refine mul_le_mul_of_nonneg_left (hj.trans (le_of_eq ?_)) (norm_nonneg _)
          rw [show n - (n + 1 - k - i) = i + (k - 1) by omega, pow_add]; ring
        refine (sum_le_sum this).trans ?_
        rw [← sum_mul]
        have h5 : ∑ i ∈ range (n + 1 - k + 1), ‖coeff i (E * u)‖ * (27 / 50 : ℝ) ^ i
            ≤ P (n + 1) (E * u) :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
        calc _ ≤ P (n + 1) (E * u) * ((27 / 50 : ℝ) ^ (k - 1) * coeff n v) :=
              mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = _ := by ring
      · rw [norm_zero]
        have := P_nonneg (n + 1) (E * u)
        positivity
    have h6 : y * ‖W‖ ≤ (2 - 50 / 27) * coeff n v := by
      calc y * ‖W‖ ≤ y * ((27 / 50 : ℝ) ^ (k - 1) * P (n + 1) (E * u) * coeff n v) :=
            mul_le_mul_of_nonneg_left hWn hy
        _ = y * (27 / 50 : ℝ) ^ (k - 1) * P (n + 1) (E * u) * coeff n v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hP _) hpos.le
    have h7 : (coeff (n + 1) v : ℝ) = 2 * coeff n v - y * W.re := by
      have := congrArg Complex.re h2
      simpa using this
    have h8 : 50 / 27 * coeff n v ≤ coeff (n + 1) v := by
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm W)) hy
      linarith
    refine ⟨by linarith, fun j hj => ?_⟩
    rcases Nat.lt_or_ge n j with hjn | hjn
    · obtain rfl : j = n + 1 := by omega
      simp only [Nat.sub_self, pow_zero, one_mul, le_refl, and_true]
      linarith
    · refine ⟨(hle j hjn).1, (hle j hjn).2.trans ?_⟩
      rw [Nat.sub_add_comm hjn, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith

/-- The factorisation of `N_y` bounds its inverse. -/
theorem inv_bound {a b c d u : ℂ⟦X⟧} {y p q : ℝ} (hy : 0 ≤ y) (hy4 : y ≤ 4) {M : ℕ}
    (ha0 : constantCoeff a = 0) (hb0 : constantCoeff b = 0)
    (hp : P M a + P M b ≤ p) (hp1 : p < 1) (hq : P M (c * d) ≤ q)
    (hu : u * ((1 - a + b) ^ 2 + PowerSeries.C (y : ℂ) * (a + a * b - c * d)) = 1) :
    P M u * ((1 - p) ^ 2 - 4 * q) ≤ 1 := by
  obtain ⟨z, z', hz, hz', hs, hm⟩ : ∃ z z' : ℂ, ‖z‖ = 1 ∧ ‖z'‖ = 1 ∧ z + z' = 2 - y ∧ z * z' = 1 := by
    set r := Real.sqrt (1 - (1 - y / 2) ^ 2)
    have hr : r ^ 2 = 1 - (1 - y / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
    have hrC : (r : ℂ) ^ 2 = 1 - (1 - y / 2) ^ 2 := by exact_mod_cast hr
    have hn : ∀ e : ℝ, e ^ 2 = r ^ 2 → ‖(((1 - y / 2 : ℝ) : ℂ) + (e : ℂ) * Complex.I)‖ = 1 := by
      intro e he
      rw [Complex.norm_add_mul_I, he, hr]; simp
    refine ⟨_, _, hn r rfl, hn (-r) (by ring), ?_, ?_⟩
    · push_cast; ring
    · push_cast; linear_combination -(r : ℂ) ^ 2 * Complex.I_sq + hrC
  have hP0 := P_nonneg M u
  have fac : ∀ z : ℂ, ‖z‖ = 1 → ∃ w : ℂ⟦X⟧, w * (1 + b - a * PowerSeries.C z) = 1 ∧
      P M w * (1 - p) ≤ 1 := by
    intro z hz
    have hc : constantCoeff (1 + b - a * PowerSeries.C z) ≠ 0 := by simp [ha0, hb0]
    refine ⟨(1 + b - a * PowerSeries.C z)⁻¹, PowerSeries.inv_mul_cancel _ hc, ?_⟩
    have h1 : (1 + b - a * PowerSeries.C z)⁻¹ * (1 - (PowerSeries.C z * a - b)) = 1 := by
      linear_combination PowerSeries.inv_mul_cancel _ hc
    refine le_trans ?_ (P_inv (M := M) h1)
    refine mul_le_mul_of_nonneg_left ?_ (P_nonneg _ _)
    have := P_sub M (PowerSeries.C z * a) b
    rw [P_C_mul, hz] at this
    linarith
  obtain ⟨w, hw, hwP⟩ := fac z hz
  obtain ⟨w', hw', hwP'⟩ := fac z' hz'
  have hs' : PowerSeries.C z + PowerSeries.C z' = (2 : ℂ⟦X⟧) - PowerSeries.C (y : ℂ) := by
    rw [← map_add, hs, map_sub, map_ofNat]
  have hm' : PowerSeries.C z * PowerSeries.C z' = (1 : ℂ⟦X⟧) := by rw [← map_mul, hm, map_one]
  have hN : u * ((1 + b - a * PowerSeries.C z) * (1 + b - a * PowerSeries.C z')
      - PowerSeries.C (y : ℂ) * (c * d)) = 1 := by
    linear_combination hu + u * a ^ 2 * hm' - u * a * (1 + b) * hs'
  have hue : u = w * w' * (1 + PowerSeries.C (y : ℂ) * (c * d * u)) := by
    linear_combination w * w' * hN - u * w' * (1 + b - a * PowerSeries.C z') * hw - u * hw'
  have hq0 : 0 ≤ q := (P_nonneg _ _).trans hq
  have h1 : P M u ≤ P M w * P M w' * (1 + 4 * (q * P M u)) := by
    conv_lhs => rw [hue]
    refine (P_mul _ _ _).trans (mul_le_mul (P_mul _ _ _) ?_ (P_nonneg _ _)
      (mul_nonneg (P_nonneg _ _) (P_nonneg _ _)))
    refine (P_add _ _ _).trans (add_le_add (P_one M) ?_)
    rw [P_C_mul, Complex.norm_real, Real.norm_of_nonneg hy]
    exact mul_le_mul hy4 ((P_mul _ _ _).trans (mul_le_mul_of_nonneg_right hq hP0))
      (P_nonneg _ _) (by norm_num)
  have h2 : P M w * P M w' * (1 - p) ^ 2 ≤ 1 := by
    have := mul_le_mul hwP hwP' (mul_nonneg (P_nonneg _ _) (by linarith)) zero_le_one
    rw [mul_one] at this
    calc _ = P M w * (1 - p) * (P M w' * (1 - p)) := by ring
      _ ≤ 1 := this
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (1 - p))
  have h4 : P M w * P M w' * (1 + 4 * (q * P M u)) * (1 - p) ^ 2 ≤ 1 * (1 + 4 * (q * P M u)) := by
    calc _ = P M w * P M w' * (1 - p) ^ 2 * (1 + 4 * (q * P M u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith

end Connected.AliceBob.Long
