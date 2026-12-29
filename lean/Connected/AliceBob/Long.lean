import Connected.AliceBob.Average
import Connected.AliceBob.LongNorm
import Connected.AliceBob.LongWords

/-!
# Long words

We show that `4 τ ^ (k - 1) ‖E / N_y‖ ≤ 2 - 1 / τ` with `τ = 27/50`, by cases according to the sum
of the least cross-overlaps, and deduce `long'`.
-/

namespace Connected.AliceBob.Long

open PowerSeries Finset

open Classical in
/-- The series of the indicator function of `p`. -/
noncomputable def I (p : ℕ → Prop) : ℂ⟦X⟧ := PowerSeries.mk fun n => if p n then 1 else 0

theorem coeff_I (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    coeff n (I p) = if p n then 1 else 0 := by
  rw [I, coeff_mk]; congr

theorem I_le (p : ℕ → Prop) (n : ℕ) : ‖coeff n (I p)‖ ≤ 1 := by
  classical rw [coeff_I]; split_ifs <;> simp

theorem I_zero {p : ℕ → Prop} {n : ℕ} (h : ¬ p n) : coeff n (I p) = 0 := by
  classical rw [coeff_I, ite_eq_right h]

theorem P_diff {p q : ℕ → Prop} {m : ℕ} (h : ∀ x < m, p x ↔ q x) (M : ℕ) :
    P M (I p - I q) ≤ (27 / 50 : ℝ) ^ m * (50 / 23) := by
  classical
  refine P_order (fun n => ?_) (fun n hn => ?_) M
  · rw [map_sub, coeff_I, coeff_I]; split_ifs <;> simp
  · rw [map_sub, coeff_I, coeff_I, sub_eq_zero]; simp only [h n hn]

/-- `N_y`. -/
noncomputable def NN (a b c d : ℂ⟦X⟧) (y : ℝ) : ℂ⟦X⟧ :=
  (1 - a + b) ^ 2 + PowerSeries.C (y : ℂ) * (a + a * b - c * d)

/-- What has to be shown for each pair of words. -/
def Good (k : ℕ) (a b c d : ℂ⟦X⟧) : Prop := ∀ y : ℝ, 0 ≤ y → y ≤ 4 → ∀ u, u * NN a b c d y = 1 →
  ∀ M, 27 * (27 / 50 : ℝ) ^ (k - 1) * P M ((1 + a + b - c - d) * u) ≤ 1

theorem P_E {M : ℕ} {a b c d u : ℂ⟦X⟧} {p r : ℝ} (hp : P M a + P M b ≤ p)
    (hr : P M c + P M d ≤ r) : P M ((1 + a + b - c - d) * u) ≤ (1 + p + r) * P M u := by
  refine (P_mul _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (P_nonneg _ _))
  have h1 := P_sub M (1 + a + b - c) d
  have h2 := P_sub M (1 + a + b) c
  have h3 := P_add M (1 + a) b
  have h4 := P_add M 1 a
  have h5 := P_one M
  linarith

theorem good_of_bounds {k : ℕ} {a b c d : ℂ⟦X⟧} (p q r : ℝ)
    (ha0 : constantCoeff a = 0) (hb0 : constantCoeff b = 0)
    (hp : ∀ M, P M a + P M b ≤ p) (hq : ∀ M, P M c * P M d ≤ q) (hr : ∀ M, P M c + P M d ≤ r)
    (hp1 : p < 1) (K : 27 * (27 / 50 : ℝ) ^ (k - 1) * (1 + p + r) ≤ (1 - p) ^ 2 - 4 * q) :
    Good k a b c d := by
  intro y hy hy4 u hu M
  have h1 := inv_bound hy hy4 ha0 hb0 (hp M) hp1 ((P_mul M c d).trans (hq M)) hu
  have h2 := P_E (u := u) (hp M) (hr M)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 27 * (27 / 50 : ℝ) ^ (k - 1) by positivity)
  have h4 := mul_le_mul_of_nonneg_right K (P_nonneg M u)
  linarith

/-- The case in which the main terms cancel. -/
theorem good_of_cancel {k i h : ℕ} {G e1 e2 e3 e4 : ℂ⟦X⟧} (e T H : ℝ)
    (hG : G * (1 - X ^ (i + h)) = 1) (h1 : ∀ M, P M e1 ≤ e) (h2 : ∀ M, P M e2 ≤ e)
    (h3 : ∀ M, P M e3 ≤ e) (h4 : ∀ M, P M e4 ≤ e)
    (hH : (27 / 50 : ℝ) ^ i + (27 / 50 : ℝ) ^ h ≤ H) (hT : (27 / 50 : ℝ) ^ (i + h) ≤ T) (hT1 : T < 1)
    (K : 27 * (27 / 50 : ℝ) ^ (k - 1) * (1 + (2 * (T * (1 / (1 - T))) + 2 * e)
        + (H * (1 / (1 - T)) + 2 * e))
      ≤ 1 - (4 * e + 4 * e ^ 2 + 4 * (e * (1 / (1 - T)) + e * (T * (1 / (1 - T))) + 2 * e ^ 2
        + e * (H * (1 / (1 - T)))))) :
    Good k (G - 1 + e1) (G - 1 + e2) (X ^ i * G + e3) (X ^ h * G + e4) := by
  intro y hy hy4 u hu M
  set g : ℝ := 1 / (1 - T) with hg
  have hg0 : 0 ≤ g := by rw [hg]; exact div_nonneg zero_le_one (by linarith)
  have p1 := h1 M; have p2 := h2 M; have p3 := h3 M; have p4 := h4 M
  have n1 := P_nonneg M e1; have n2 := P_nonneg M e2
  have n3 := P_nonneg M e3; have n4 := P_nonneg M e4
  have he : 0 ≤ e := n1.trans p1
  have hPG : P M G ≤ g := by
    have := P_inv (M := M) hG
    rw [hg, le_div_iff₀ (by linarith)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (P_nonneg _ _)) this
    linarith [P_X_pow M (i + h)]
  have nG := P_nonneg M G
  have hX : ∀ m, P M (X ^ m * G) ≤ (27 / 50 : ℝ) ^ m * g := fun m =>
    (P_mul _ _ _).trans (mul_le_mul (P_X_pow M m) hPG nG (by positivity))
  have hG1 : G - 1 = X ^ (i + h) * G := by linear_combination hG
  have hGm : P M (G - 1) ≤ T * g := by
    rw [hG1]; exact (hX _).trans (mul_le_mul_of_nonneg_right hT hg0)
  have hsum : P M (X ^ i * G) + P M (X ^ h * G) ≤ H * g := by
    have := mul_le_mul_of_nonneg_right hH hg0
    linarith [hX i, hX h]
  have nGm := P_nonneg M (G - 1)
  have nGi := P_nonneg M (X ^ i * G)
  have nGh := P_nonneg M (X ^ h * G)
  -- the numerator
  have hE := P_E (M := M) (a := G - 1 + e1) (b := G - 1 + e2) (c := X ^ i * G + e3)
    (d := X ^ h * G + e4) (u := u) (p := 2 * (T * g) + 2 * e) (r := H * g + 2 * e)
    (by linarith [P_add M (G - 1) e1, P_add M (G - 1) e2])
    (by linarith [P_add M (X ^ i * G) e3, P_add M (X ^ h * G) e4])
  -- the denominator
  set xi' : ℂ⟦X⟧ := e1 * G + e2 * (G - 1) + e1 * e2 - e3 * (X ^ h * G) - e4 * (X ^ i * G) - e3 * e4
    with hxi
  have hxiP : P M xi' ≤ e * g + e * (T * g) + 2 * e ^ 2 + e * (H * g) := by
    have q1 := (P_mul M e1 G).trans (mul_le_mul p1 hPG nG he)
    have q2 := (P_mul M e2 (G - 1)).trans (mul_le_mul p2 hGm nGm he)
    have q3 := (P_mul M e1 e2).trans (mul_le_mul p1 p2 n2 he)
    have q4 := (P_mul M e3 (X ^ h * G)).trans (mul_le_mul_of_nonneg_right p3 nGh)
    have q5 := (P_mul M e4 (X ^ i * G)).trans (mul_le_mul_of_nonneg_right p4 nGi)
    have q6 := (P_mul M e3 e4).trans (mul_le_mul p3 p4 n4 he)
    have q7 := mul_le_mul_of_nonneg_left hsum he
    have r1 := P_sub M (e1 * G + e2 * (G - 1) + e1 * e2 - e3 * (X ^ h * G) - e4 * (X ^ i * G)) (e3 * e4)
    have r2 := P_sub M (e1 * G + e2 * (G - 1) + e1 * e2 - e3 * (X ^ h * G)) (e4 * (X ^ i * G))
    have r3 := P_sub M (e1 * G + e2 * (G - 1) + e1 * e2) (e3 * (X ^ h * G))
    have r4 := P_add M (e1 * G + e2 * (G - 1)) (e1 * e2)
    have r5 := P_add M (e1 * G) (e2 * (G - 1))
    rw [hxi]
    linarith
  have hD : P M (e1 - e2) ≤ 2 * e := by linarith [P_sub M e1 e2]
  have hD2 : P M ((e1 - e2) * (e1 - e2)) ≤ 4 * e ^ 2 := by
    refine (P_mul _ _ _).trans ?_
    have := mul_le_mul hD hD (P_nonneg _ _) (by linarith)
    linarith
  set F : ℂ⟦X⟧ := (e1 - e2) + (e1 - e2) - (e1 - e2) * (e1 - e2) - PowerSeries.C (y : ℂ) * xi' with hF
  have hu' : u * (1 - F) = 1 := by
    have hu2 := hu
    rw [NN] at hu2
    rw [hF, hxi]
    linear_combination hu2 - u * PowerSeries.C (y : ℂ) * G * hG
  have hFP : P M F ≤ 4 * e + 4 * e ^ 2 + 4 * (e * g + e * (T * g) + 2 * e ^ 2 + e * (H * g)) := by
    have r1 := P_sub M ((e1 - e2) + (e1 - e2) - (e1 - e2) * (e1 - e2)) (PowerSeries.C (y : ℂ) * xi')
    have r2 := P_sub M ((e1 - e2) + (e1 - e2)) ((e1 - e2) * (e1 - e2))
    have r3 := P_add M (e1 - e2) (e1 - e2)
    rw [P_C_mul, Complex.norm_real, Real.norm_of_nonneg hy] at r1
    have r4 := mul_le_mul hy4 hxiP (P_nonneg _ _) (by norm_num)
    rw [hF]
    linarith
  have hinv := P_inv (M := M) hu'
  have nu := P_nonneg M u
  have s1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ 27 * (27 / 50 : ℝ) ^ (k - 1) by positivity)
  have s2 := mul_le_mul_of_nonneg_right K nu
  have s3 := mul_le_mul_of_nonneg_left hFP nu
  linarith

theorem G_spec {n : ℕ} (hn : 0 < n) : I (fun x => n ∣ x) * (1 - X ^ n) = 1 := by
  classical
  ext x
  rw [mul_sub, mul_one, mul_comm, map_sub, coeff_X_pow_mul', coeff_I, coeff_I, coeff_one]
  by_cases h : n ≤ x
  · have : x ≠ 0 := by omega
    have e : n ∣ x - n ↔ n ∣ x := Nat.dvd_sub_iff_left h (dvd_refl n)
    simp only [h, this, e, ite_true, ite_false, sub_self]
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [hn.ne']
    · have : ¬ n ∣ x := fun e => h (Nat.le_of_dvd hx e)
      simp [h, this, hx.ne']

theorem G_sub_one {n : ℕ} : I (fun x => n ∣ x) - 1 = I (fun x => x ≠ 0 ∧ n ∣ x) := by
  classical
  ext x
  rw [map_sub, coeff_I, coeff_I, coeff_one]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · simp [hx.ne']

theorem X_mul_G {n i : ℕ} : X ^ i * I (fun x => n ∣ x) = I (fun x => i ≤ x ∧ n ∣ x - i) := by
  classical
  ext x
  rw [coeff_X_pow_mul', coeff_I, coeff_I]
  by_cases h : i ≤ x <;> simp [h]

variable {k : ℕ} {f g : ℕ → Bool}

theorem O0 : ¬ O k f g 0 := fun h => absurd h.1 (by omega)

theorem const0 : constantCoeff (I (O k f g)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact I_zero O0

theorem tail8 (p : ℕ → Prop) (h0 : ¬ p 0) (h1 : ¬ p 1) (h2 : ¬ p 2) (M : ℕ) :
    P M (I p) ≤ ‖coeff 3 (I p)‖ * (27 / 50) ^ 3 + ‖coeff 4 (I p)‖ * (27 / 50) ^ 4
      + ‖coeff 5 (I p)‖ * (27 / 50) ^ 5 + ‖coeff 6 (I p)‖ * (27 / 50) ^ 6
      + ‖coeff 7 (I p)‖ * (27 / 50) ^ 7 + (27 / 50) ^ 8 * (50 / 23) := by
  have := P_tail (I_le p) 8 M
  simp only [sum_range_succ, range_zero, sum_empty, I_zero h0, I_zero h1, I_zero h2, norm_zero,
    zero_mul, zero_add] at this
  exact this

theorem self4 (hk : 10 ≤ k) (h1 : ¬ O k f f 1) (h2 : ¬ O k f f 2) (h3 : ¬ O k f f 3) (M : ℕ) :
    P M (I (O k f f)) ≤ (27 / 50) ^ 4 + (27 / 50) ^ 7 * (50 / 23) := by
  have t := tail8 (O k f f) O0 h1 h2 M
  have l4 := I_le (O k f f) 4
  have l5 := I_le (O k f f) 5
  have l6 := I_le (O k f f) 6
  have l7 := I_le (O k f f) 7
  rw [I_zero h3] at t
  by_cases h4 : O k f f 4
  · rw [I_zero (no45 h1 (by omega) h4), I_zero (no46 h2 hk h4)] at t
    norm_num at t ⊢
    linarith
  · rw [I_zero h4] at t
    norm_num at t ⊢
    linarith

theorem self3 (hk : 10 ≤ k) (h1 : ¬ O k f f 1) (h2 : ¬ O k f f 2) (M : ℕ) :
    P M (I (O k f f)) ≤ (27 / 50) ^ 3 + (27 / 50) ^ 6 + (27 / 50) ^ 8 * (50 / 23) := by
  by_cases h3 : O k f f 3
  · have t := tail8 (O k f f) O0 h1 h2 M
    have l3 := I_le (O k f f) 3
    have l6 := I_le (O k f f) 6
    obtain ⟨h4, h5, h7, -⟩ := no3 h1 h2 hk h3
    rw [I_zero h4, I_zero h5, I_zero h7] at t
    norm_num at t ⊢
    linarith
  · refine (self4 hk h1 h2 h3 M).trans ?_
    norm_num

theorem selfAlt (hk : 12 ≤ k) (h1 : ¬ O k f f 1) (h2 : O k f f 2) (M : ℕ) :
    P M (I (O k f f)) ≤ (27 / 50) ^ 2 + (27 / 50) ^ 4 + (27 / 50) ^ 6 + (27 / 50) ^ 8
      + (27 / 50) ^ 10 * (50 / 23) := by
  have t := P_tail (I_le (O k f f)) 10 M
  simp only [sum_range_succ, range_zero, sum_empty, I_zero (O0 (k := k) (f := f) (g := f)),
    I_zero h1, I_zero (alt_odd h1 h2 (m := 1) (by omega)), I_zero (alt_odd h1 h2 (m := 2) (by omega)),
    I_zero (alt_odd h1 h2 (m := 3) (by omega)), I_zero (alt_odd h1 h2 (m := 4) (by omega)),
    norm_zero, zero_mul, zero_add, add_zero] at t
  have l2 := I_le (O k f f) 2
  have l4 := I_le (O k f f) 4
  have l6 := I_le (O k f f) 6
  have l8 := I_le (O k f f) 8
  norm_num at t ⊢
  linarith

theorem exists_least (p : ℕ → Prop) : (∀ i, ¬ p i) ∨ ∃ i, p i ∧ ∀ j < i, ¬ p j := by
  classical
  by_cases h : ∃ i, p i
  · exact Or.inr ⟨Nat.find h, Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
  · exact Or.inl (not_exists.1 h)

theorem P_none {p : ℕ → Prop} (h : ∀ i, ¬ p i) (M : ℕ) : P M (I p) = 0 := by
  simp [P, I_zero (h _)]

theorem pw {m n : ℕ} (h : m ≤ n) : (27 / 50 : ℝ) ^ n ≤ (27 / 50 : ℝ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem P_first {p : ℕ → Prop} {i : ℕ} (h : ∀ j < i, ¬ p j) (M : ℕ) :
    P M (I p) ≤ (27 / 50 : ℝ) ^ i * (50 / 23) := P_order (I_le p) (fun j hj => I_zero (h j hj)) M

theorem P_first' {p : ℕ → Prop} {i : ℕ} (h : ∀ j < i, ¬ p j) (h1 : ¬ p (i + 1)) (M : ℕ) :
    P M (I p) ≤ (27 / 50 : ℝ) ^ i * (1 + (27 / 50) ^ 2 * (50 / 23)) :=
  P_order' (I_le p) (fun j hj => I_zero (h j hj)) (I_zero h1) M

/-- Cross-overlaps that are missing or whose least shifts have a large sum. -/
theorem cross_big {p q : ℕ → Prop} (p0 : ¬ p 0) (q0 : ¬ q 0) {m : ℕ} (hm : 9 ≤ m)
    (h : ∀ i j, p i → q j → m ≤ i + j) (M : ℕ) :
    P M (I p) * P M (I q) ≤ (27 / 50) ^ m * (50 / 23) ^ 2 ∧
    P M (I p) + P M (I q) ≤ (50 / 23) * (27 / 50 + (27 / 50) ^ 5) := by
  have np := P_nonneg M (I p)
  have nq := P_nonneg M (I q)
  have one : ∀ {r : ℕ → Prop}, ¬ r 0 → P M (I r) ≤ 27 / 50 * (50 / 23) := fun {r} h0 => by
    have := P_first (p := r) (i := 1) (fun j hj => by obtain rfl : j = 0 := by omega
                                                      exact h0) M
    simpa using this
  rcases exists_least p with hp | ⟨i, hi, mi⟩
  · rw [P_none hp]
    refine ⟨by rw [zero_mul]; positivity, ?_⟩
    have := one q0
    norm_num at this ⊢; linarith
  rcases exists_least q with hq | ⟨j, hj, mj⟩
  · rw [P_none hq]
    refine ⟨by rw [mul_zero]; positivity, ?_⟩
    have := one p0
    norm_num at this ⊢; linarith
  have hs := h i j hi hj
  have b1 := P_first mi M
  have b2 := P_first mj M
  constructor
  · refine (mul_le_mul b1 b2 nq (by positivity)).trans ?_
    have := pw hs
    rw [pow_add] at this
    linarith
  · have b3 := one p0
    have b4 := one q0
    rcases (show 5 ≤ i ∨ 5 ≤ j by omega) with h' | h'
    · have := pw h'; linarith
    · have := pw h'; linarith

/-- The four overlap series of a pair of words. -/
def GoodW (k : ℕ) (f g : ℕ → Bool) : Prop :=
  Good k (I (O k f f)) (I (O k g g)) (I (O k f g)) (I (O k g f))

theorem good_alt (hk : 12 ≤ k) (hf : ¬ O k f f 1) (hg : ¬ O k g g 1) (h2 : O k f f 2)
    (hg2 : ¬ O k g g 2) : GoodW k f g := by
  have cb := cross_big (O0 (k := k) (f := f) (g := g)) (O0 (k := k) (f := g) (g := f))
    (m := 11) (by norm_num) (fun i j hi hj => by have := alt_other h2 hg2 hi hj; omega)
  refine good_of_bounds _ _ _ const0 const0
    (fun M => add_le_add (selfAlt hk hf h2 M) (self3 (by omega) hg hg2 M))
    (fun M => (cb M).1) (fun M => (cb M).2) (by norm_num) ?_
  have := pw (show 11 ≤ k - 1 by omega)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num))
    (by norm_num)).trans ?_
  norm_num

theorem good_big (hk : 10 ≤ k) (hf : ¬ O k f f 1) (hg : ¬ O k g g 1) (hf2 : ¬ O k f f 2)
    (hg2 : ¬ O k g g 2) (h : ∀ i j, O k f g i → O k g f j → 9 ≤ i + j) : GoodW k f g := by
  have cb := cross_big (O0 (k := k) (f := f) (g := g)) (O0 (k := k) (f := g) (g := f))
    (m := 9) (by norm_num) h
  refine good_of_bounds _ _ _ const0 const0
    (fun M => add_le_add (self3 hk hf hf2 M) (self3 hk hg hg2 M))
    (fun M => (cb M).1) (fun M => (cb M).2) (by norm_num) ?_
  have := pw (show 9 ≤ k - 1 by omega)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num))
    (by norm_num)).trans ?_
  norm_num

theorem good_mid (hk : 10 ≤ k) (hf : ¬ Cst k f) (hg : ¬ Cst k g) (hf2 : ¬ O k f f 2)
    (hg2 : ¬ O k g g 2) (hne : ∃ x, x < k ∧ f x ≠ g x) {i h : ℕ}
    (hi : O k f g i) (hh : O k g f h) (mi : ∀ j < i, ¬ O k f g j) (mh : ∀ j < h, ¬ O k g f j)
    (h6 : 6 ≤ i + h) (h8 : i + h ≤ 8) : GoodW k f g := by
  have hf1 : ¬ O k f f 1 := fun e => hf e.cst
  have hg1 : ¬ O k g g 1 := fun e => hg e.cst
  have hi1 := hi.1
  have hh1 := hh.1
  have hne' : ∃ x, x < k ∧ g x ≠ f x := by
    obtain ⟨x, hx, e⟩ := hne; exact ⟨x, hx, e.symm⟩
  have three : ∀ {f g : ℕ → Bool} {i h : ℕ}, ¬ O k f f 1 → ¬ O k f f 2 →
      (∃ x, x < k ∧ f x ≠ g x) → O k f g i → O k g f h → (∀ j < i, ¬ O k f g j) →
      (∀ j < h, ¬ O k g f j) → 6 ≤ i + h → i + h ≤ 8 → ¬ O k f f 3 := by
    intro f g i h h1 h2 hne hi hh mi mh h6 h8 h3
    have hn := hi.comp hh (by omega)
    obtain ⟨-, -, h7, h8'⟩ := no3 h1 h2 hk h3
    rcases (show i + h = 6 ∨ i + h = 7 ∨ i + h = 8 by omega) with e | e | e
    · exact no36 hne (by omega) hi hh e mi mh h3
    · exact h7 (e ▸ hn)
    · exact h8' (e ▸ hn)
  have hf3 := three hf1 hf2 hne hi hh mi mh h6 h8
  have hg3 := three hg1 hg2 hne' hh hi mh mi (by omega) (by omega)
  have cross : ∀ M, P M (I (O k f g)) * P M (I (O k g f)) ≤
        (27 / 50) ^ 6 * ((1 + (27 / 50) ^ 2 * (50 / 23)) * (50 / 23)) ∧
      P M (I (O k f g)) + P M (I (O k g f)) ≤
        27 / 50 * (1 + (27 / 50) ^ 2 * (50 / 23)) + (27 / 50) ^ 5 * (50 / 23) := by
    intro M
    have b1 := P_first mi M
    have b2 := P_first mh M
    have n1 := P_nonneg M (I (O k f g))
    have n2 := P_nonneg M (I (O k g f))
    have hs := pw h6
    rw [pow_add] at hs
    constructor
    · have hs' := mul_le_mul_of_nonneg_right hs
        (show (0 : ℝ) ≤ (1 + (27 / 50) ^ 2 * (50 / 23)) * (50 / 23) by norm_num)
      by_cases hc : O k f g (i + 1)
      · have hc' : ¬ O k g f (h + 1) := fun e => by
          have := not_both hf hi hc hh e; omega
        refine (mul_le_mul b1 (P_first' mh hc' M) n2 (by positivity)).trans ?_
        linarith
      · refine (mul_le_mul (P_first' mi hc M) b2 n2 (by positivity)).trans ?_
        linarith
    · by_cases e1 : i = 1
      · subst e1
        have := P_first' mi (fun e => by have := not_one hf hi e hh; omega) M
        have := pw (show 5 ≤ h by omega)
        linarith
      by_cases e2 : h = 1
      · subst e2
        have := P_first' mh (fun e => by have := not_one hg hh e hi; omega) M
        have := pw (show 5 ≤ i by omega)
        linarith
      rcases (show 3 ≤ i ∨ 3 ≤ h by omega) with h' | h'
      · have := pw h'
        have := pw (show 2 ≤ h by omega)
        norm_num at *; linarith
      · have := pw h'
        have := pw (show 2 ≤ i by omega)
        norm_num at *; linarith
  refine good_of_bounds _ _ _ const0 const0
    (fun M => add_le_add (self4 hk hf1 hf2 hf3 M) (self4 hk hg1 hg2 hg3 M))
    (fun M => (cross M).1) (fun M => (cross M).2) (by norm_num) ?_
  have := pw (show 9 ≤ k - 1 by omega)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num))
    (by norm_num)).trans ?_
  norm_num

theorem good_periodic (hk : 10 ≤ k) (hne : ∃ x, x < k ∧ f x ≠ g x) {i h : ℕ}
    (hi : O k f g i) (hh : O k g f h) (mi : ∀ j < i, ¬ O k f g j) (mh : ∀ j < h, ¬ O k g f j)
    (h3 : 3 ≤ i + h) (h2 : 2 * (i + h) ≤ k) : GoodW k f g := by
  have hi1 := hi.1
  have hh1 := hh.1
  have per := fun {x : ℕ} => periodic hne hi hh h2 mi mh (x := x)
  set G := I (fun x => i + h ∣ x)
  have ea : I (O k f f) = G - 1 + (I (O k f f) - I (fun x => x ≠ 0 ∧ i + h ∣ x)) := by
    rw [← G_sub_one]; ring
  have eb : I (O k g g) = G - 1 + (I (O k g g) - I (fun x => x ≠ 0 ∧ i + h ∣ x)) := by
    rw [← G_sub_one]; ring
  have ec : I (O k f g) = X ^ i * G + (I (O k f g) - I (fun x => i ≤ x ∧ i + h ∣ x - i)) := by
    rw [← X_mul_G]; ring
  have ed : I (O k g f) = X ^ h * G + (I (O k g f) - I (fun x => h ≤ x ∧ i + h ∣ x - h)) := by
    rw [← X_mul_G]; ring
  have t : ∀ m, m + (i + h) ≤ k + 1 → ∀ x < m, (O k f f x ↔ x ≠ 0 ∧ i + h ∣ x) ∧
      (O k g g x ↔ x ≠ 0 ∧ i + h ∣ x) ∧ (O k f g x ↔ i ≤ x ∧ i + h ∣ x - i) ∧
      (O k g f x ↔ h ≤ x ∧ i + h ∣ x - h) := by
    intro m hm x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · refine ⟨iff_of_false O0 (by simp), iff_of_false O0 (by simp), iff_of_false O0 (by omega),
        iff_of_false O0 (by omega)⟩
    · obtain ⟨p1, p2, p3, p4⟩ := per hx0 (by omega)
      exact ⟨by rw [p1]; simp [hx0.ne'], by rw [p2]; simp [hx0.ne'], p3, p4⟩
  have k9 := pw (show 9 ≤ k - 1 by omega)
  unfold GoodW
  rw [ea, eb, ec, ed]
  rcases Nat.eq_or_lt_of_le h3 with h3 | h4
  · have t8 := t 8 (by omega)
    refine good_of_cancel ((27 / 50) ^ 8 * (50 / 23)) ((27 / 50) ^ 3) (27 / 50 + (27 / 50) ^ 2)
      (G_spec (by omega)) (P_diff fun x hx => (t8 x hx).1) (P_diff fun x hx => (t8 x hx).2.1)
      (P_diff fun x hx => (t8 x hx).2.2.1) (P_diff fun x hx => (t8 x hx).2.2.2) ?_ (pw (by omega))
      (by norm_num) ?_
    · rcases (show i = 1 ∧ h = 2 ∨ i = 2 ∧ h = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k9 (by norm_num))
        (by norm_num)).trans ?_
      norm_num
  · have t6 := t 6 (by omega)
    refine good_of_cancel ((27 / 50) ^ 6 * (50 / 23)) ((27 / 50) ^ 4) (27 / 50 + (27 / 50) ^ 3)
      (G_spec (by omega)) (P_diff fun x hx => (t6 x hx).1) (P_diff fun x hx => (t6 x hx).2.1)
      (P_diff fun x hx => (t6 x hx).2.2.1) (P_diff fun x hx => (t6 x hx).2.2.2) ?_ (pw (by omega))
      (by norm_num) ?_
    · by_cases e1 : i = 1
      · subst e1
        have := pw (show 3 ≤ h by omega)
        rw [pow_one]; linarith
      by_cases e2 : h = 1
      · subst e2
        have := pw (show 3 ≤ i by omega)
        rw [pow_one]; linarith
      have := pw (show 2 ≤ i by omega)
      have := pw (show 2 ≤ h by omega)
      norm_num at *; linarith
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k9 (by norm_num))
        (by norm_num)).trans ?_
      norm_num

/-- All cases together. -/
theorem good (hk : 10 ≤ k) (halt : O k f f 2 → 12 ≤ k) (hf : ¬ Cst k f) (hg : ¬ Cst k g)
    (hne : ∃ x, x < k ∧ f x ≠ g x) (hfg : O k g g 2 → O k f f 2) (hfg' : O k f f 2 → ¬ O k g g 2) :
    GoodW k f g := by
  have hf1 : ¬ O k f f 1 := fun e => hf e.cst
  have hg1 : ¬ O k g g 1 := fun e => hg e.cst
  by_cases hf2 : O k f f 2
  · exact good_alt (halt hf2) hf1 hg1 hf2 (hfg' hf2)
  have hg2 : ¬ O k g g 2 := fun e => hf2 (hfg e)
  rcases exists_least (O k f g) with hc | ⟨i, hi, mi⟩
  · exact good_big hk hf1 hg1 hf2 hg2 fun i _ hi _ => absurd hi (hc i)
  rcases exists_least (O k g f) with hc | ⟨h, hh, mh⟩
  · exact good_big hk hf1 hg1 hf2 hg2 fun _ j _ hj => absurd hj (hc j)
  have hi1 := hi.1
  have hh1 := hh.1
  by_cases h9 : 9 ≤ i + h ∧ k < 2 * (i + h)
  · refine good_big hk hf1 hg1 hf2 hg2 fun i' j' hi' hj' => ?_
    have : i ≤ i' := by by_contra e; exact mi i' (by omega) hi'
    have : h ≤ j' := by by_contra e; exact mh j' (by omega) hj'
    omega
  by_cases h2 : 2 * (i + h) ≤ k
  · refine good_periodic hk hne hi hh mi mh ?_ h2
    by_contra e
    have hn := hi.comp hh (by omega)
    rw [show i + h = 2 by omega] at hn
    exact hf2 hn
  · exact good_mid hk hf hg hf2 hg2 hne hi hh mi mh (by omega) (by omega)

theorem map_ov {U V : List Bool} (h : U.length = V.length) :
    (Connected.AliceBob.C U V).map (algebraMap ℚ ℂ) =
      I (O U.length (fun x => U.getD x false) (fun x => V.getD x false)) := by
  classical
  ext n
  rw [coeff_I, coeff_map, Connected.AliceBob.C, coeff_mk, ov]
  simp only [overlap_iff h]
  split_ifs <;> simp

end Long

open PowerSeries Long in
/-- Bob wins with probability less than one half: long words, given the averaging identity. -/
theorem long' (average : ∀ {A B : List Bool}, Pair A B →
      (∀ y : ℝ, 0 ≤ y → y ≤ 4 → ∀ v : ℝ⟦X⟧,
        (((s * (kap A B) ^ 2).map (algebraMap ℚ ℝ))
            + PowerSeries.C y * (Zp A B).map (algebraMap ℚ ℝ)) * v
          = ((kap A B) ^ 2).map (algebraMap ℚ ℝ)
            + PowerSeries.C y * (xi A B).map (algebraMap ℚ ℝ) →
        ∀ n, 0 < coeff n v) → ∀ n : ℕ, 2 * cntB A B n < 2 ^ n)
    {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (hA : ¬ Constant A) (hB : ¬ Constant B)
    (hk : 10 ≤ A.length) (halt : Overlap A A 2 → 12 ≤ A.length) (n : ℕ) :
    2 * cntB A B n < 2 ^ n := by
  refine average h (fun y hy hy4 v hv => ?_) n
  have hl := h.len
  set k := A.length with hkdef
  set f : ℕ → Bool := fun x => A.getD x false with hf
  set g : ℕ → Bool := fun x => B.getD x false with hg
  have oaa : ∀ i, Overlap A A i ↔ O k f f i := overlap_iff rfl
  have obb : ∀ i, Overlap B B i ↔ O k g g i := fun i => by rw [overlap_iff rfl, ← hl]
  have cA : ¬ Cst k f := fun e => hA (constant_of_cst e)
  have cB : ¬ Cst k g := fun e => hB (constant_of_cst (by rwa [← hl]))
  have ne : ∃ x, x < k ∧ f x ≠ g x := by
    by_contra hc
    push Not at hc
    refine h.ne (List.ext_getElem hl fun x h1 h2 => ?_)
    have := hc x h1
    simp only [hf, hg] at this
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  -- the first shift
  have a1 : ¬ Overlap A A 1 := fun e => cA ((oaa 1).1 e).cst
  have b1 : ¬ Overlap B B 1 := fun e => cB ((obb 1).1 e).cst
  have j2 : 2 ≤ j := by
    have := hj.self.1
    rcases Nat.lt_or_ge 1 j with h' | h'
    · exact h'
    · exact absurd (show j = 1 by omega ▸ hj.self) a1
  have hBA : Overlap B B 2 → Overlap A A 2 := by
    intro e
    rcases Nat.eq_or_lt_of_le j2 with h' | h'
    · exact absurd (h' ▸ e) hj.other
    · exact (hj.before 2 h').2 e
  have hAB : Overlap A A 2 → ¬ Overlap B B 2 := by
    intro e e'
    exact hj.other ((obb j).2 (alt_same cA ((oaa 2).1 e) ((obb 2).1 e') ((oaa j).1 hj.self)))
  have G : GoodW k f g := good hk (fun e => halt ((oaa 2).2 e)) cA cB ne
    (fun e => (oaa 2).1 (hBA ((obb 2).2 e))) (fun e e' => hAB ((oaa 2).2 e) ((obb 2).2 e'))
  have ma := map_ov (U := A) (V := A) rfl
  have mb := map_ov (U := B) (V := B) rfl
  have mc := map_ov (U := A) (V := B) hl
  have md := map_ov (U := B) (V := A) hl.symm
  rw [← hl] at mb md
  have hv' := congrArg (PowerSeries.map Complex.ofRealHom) hv
  have mm : ∀ z : ℚ⟦X⟧, (z.map (algebraMap ℚ ℝ)).map Complex.ofRealHom = z.map (algebraMap ℚ ℂ) := by
    intro z; ext n; simp
  simp only [map_add, map_mul, mm, PowerSeries.map_C] at hv'
  simp only [Zp, xi, kap, E, w, s, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X,
    ma, mb, mc, md, map_ofNat] at hv'
  set a := I (O k f f)
  set b := I (O k g g)
  set c := I (O k f g)
  set d := I (O k g f)
  have hu : (NN a b c d y)⁻¹ * NN a b c d y = 1 := by
    refine PowerSeries.inv_mul_cancel _ ?_
    simp [NN, a, b, c, d, const0]
  refine growth (k := k) (N := NN a b c d y) (E := 1 + a + b - c - d) (by omega) hy hu ?_ ?_
  · rw [NN]
    linear_combination hv'
  · intro M
    have h1 := G y hy hy4 _ hu M
    have h2 : 0 ≤ (27 / 50 : ℝ) ^ (k - 1) * P M ((1 + a + b - c - d) * (NN a b c d y)⁻¹) :=
      mul_nonneg (by positivity) (P_nonneg _ _)
    have h3 := mul_le_mul_of_nonneg_right hy4 h2
    linarith

/-- Theorem 2.2 for long non-constant words. -/
theorem long {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (hA : ¬ Constant A) (hB : ¬ Constant B)
    (hk : 10 ≤ A.length) (halt : Overlap A A 2 → 12 ≤ A.length) (n : ℕ) :
    2 * cntB A B n < 2 ^ n :=
  long' average h hj hA hB hk halt n

end Connected.AliceBob
