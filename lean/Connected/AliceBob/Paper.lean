import Connected.AliceBob.Main
import Connected.AliceBob.Formula
import Connected.AliceBob.Example
import Connected.AliceBob.Long

/-!
# The numbered statements of the paper

The original numbering below refers to `alice-and-bob/AbSharp1.tex`.
In `AbSharp2.tex`, main covers Lemma 2.1 and Theorem 2.2, half_a and half_b
cover Theorem 2.3, the remarks are 2.4 and 2.5, exact is Proposition 2.6,
and fibonacci is Lemma 5.1. The square root, constant words, averaging and
growth results are Lemmas 7.1–7.4. The supplementary Section 7.2 proofs
are in `FormalProofs/AbSeven*.lean`. The series are those of `Defs`.
-/

namespace Connected.AliceBob.Paper

open PowerSeries

variable {A B : List Bool}

/-- Theorem 2.1. The number `j` is unique, being the first shift at which the overlaps differ. -/
theorem main (h : Pair A B) :
    ((∀ i, Overlap A A i ↔ Overlap B B i) → ∀ n, winB A B n - winA A B n = 0) ∧
    (index A = index B ↔ ∀ i, Overlap A A i ↔ Overlap B B i) ∧
    (index B < index A → ∃ j, FirstShift A B j ∧
      (∀ n < A.length + j, winB A B n - winA A B n = 0) ∧
      winB A B (A.length + j) - winA A B (A.length + j) = 1 / 2 ^ (A.length + j) ∧
      ∀ n ≥ A.length + j, 1 / 2 ^ n ≤ winB A B n - winA A B n) ∧
    ∀ k ≥ 2, ∀ N, (∀ A B : List Bool, A.length = k → B.length = k → index B < index A →
      ∀ n ≥ N, winA A B n < winB A B n) ↔ 2 * k - 1 ≤ N :=
  ⟨fun H n => by rw [fair h H n, sub_self], index_eq_iff h,
    fun hi => (exists_first h hi).imp fun _ hj => ⟨hj, winner h hj⟩,
    fun _ hk N => least_threshold hk N⟩

/-- Theorem 2.2(a). -/
theorem half_a (h : Pair A B) (H : ∀ i, Overlap A A i ↔ Overlap B B i) (n : ℕ) :
    winA A B n = winB A B n ∧ winB A B n < 1 / 2 := half_fair h H n

/-- Theorem 2.2(b). -/
theorem half_b (h : Pair A B) (hi : index B < index A) : ∃ j, FirstShift A B j ∧
    (∀ n < A.length + j, winA A B n = winB A B n ∧ winB A B n < 1 / 2) ∧
    ∀ n ≥ A.length + j, winA A B n < winB A B n ∧ winB A B n < 1 / 2 :=
  (exists_first h hi).imp fun _ hj => ⟨hj, half h hj⟩

/-- Proposition 2.5. -/
theorem exact (h : Pair A B) (hi : index B < index A) : ∃ j, FirstShift A B j ∧
    ∃ F : ℚ⟦X⟧, C A A - C B B = X ^ j * F ∧ ∀ m,
      2 ^ (A.length + j + m) * (winB A B (A.length + j + m) - winA A B (A.length + j + m))
        = coeff m (F * E A B * (Z A B)⁻¹ ^ 2 * ∑ r ∈ Finset.range (m / 2 + 1),
          (((2 * r + 1).choose r : ℕ) : ℚ⟦X⟧) * (serU A B ^ r * (serH A B)⁻¹ ^ (2 * r + 2))) := by
  obtain ⟨j, hj⟩ := exists_first h hi
  obtain ⟨F, hF, -⟩ := exists_F hj
  exact ⟨j, hj, F, hF, finite_formula h F hF⟩

/-- Lemma 6.1. -/
theorem fibonacci (h : Pair A B) (hi : index B < index A) (hA : ¬ Constant A) (hB : ¬ Constant B)
    (hk : 5 ≤ A.length) (n : ℕ) : 0 ≤ coeff n (E A B * (1 - X - X ^ 2 : ℚ⟦X⟧)⁻¹) := by
  obtain ⟨j, hj⟩ := exists_first h hi
  exact fib h hj hA hB hk n

/-- `ρ` is the series with constant term one that satisfies the first display of Section 8. -/
def IsRho (A B : List Bool) (ρ : ℚ⟦X⟧) : Prop := constantCoeff ρ = 1 ∧
  s * ρ ^ 2 = s * ((1 + C A A + C B B) ^ 2 - 4 * C A B * C B A) + 4 * w A * E A B

/-- The series of `Y_n = 2^n (1 - 2 W_B(n))`. -/
noncomputable def serY (A B : List Bool) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => 2 ^ n * (1 - 2 * winB A B n)

theorem serY_eq : serY A B = PowerSeries.mk fun n => (2 : ℚ) ^ n - 2 * cntB A B n := by
  ext n
  simp only [serY, coeff_mk, winB]; field_simp

theorem rho_unique {ρ σ : ℚ⟦X⟧} (h1 : IsRho A B ρ) (h2 : IsRho A B σ) : ρ = σ := by
  have e : s * (ρ ^ 2) = s * σ ^ 2 := h1.2.trans h2.2.symm
  have e := mul_left_cancel₀ (ne_zero_of_const const_s) e
  have : (ρ - σ) * (ρ + σ) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · have := congrArg constantCoeff h
    rw [map_add, h1.1, h2.1] at this
    norm_num at this

/-- Lemma 8.1. -/
theorem root (h : Pair A B) : ∃ ρ, IsRho A B ρ ∧ (∀ σ, IsRho A B σ → σ = ρ) ∧
    Nonneg (Z A B * (s * ρ)⁻¹) ∧
    serY A B = s⁻¹ * (1 - 4 * w A * E A B * (s * ρ * (ρ + kap A B))⁻¹) ∧
    Zp A B * serY A B = xi A B + w A * E A B * kap A B * (s * ρ)⁻¹ := by
  obtain ⟨φ, ψ, g, G⟩ := gfData h
  obtain ⟨p, q, V, R⟩ := retData h
  obtain ⟨J, -, -, -, L0, -⟩ := positive_factor h G R
  have cs := const_s
  have ck : constantCoeff (kap A B) = 1 := by simp [kap, constC]
  set ρ := 2 * ψ - kap A B with hρ
  have cρ : constantCoeff ρ = 1 := by
    rw [hρ, map_sub, map_mul, G.cψ, ck, map_ofNat]; norm_num
  have rg : s * ρ * g = 1 := by rw [← G.gρ, G.φψ, hρ, kap]; ring
  have csρ : constantCoeff (s * ρ) = 1 := by simp [cs, cρ]
  have gi : (s * ρ)⁻¹ = g := by
    have := PowerSeries.mul_inv_cancel (s * ρ) (by rw [csρ]; norm_num)
    linear_combination g * this - (s * ρ)⁻¹ * rg
  have isρ : IsRho A B ρ := by
    refine ⟨cρ, ?_⟩
    have q := G.quad
    have e : s * ((1 + C A A + C B B) ^ 2 - 4 * C A B * C B A) + 4 * w A * E A B
        = s * kap A B ^ 2 + 4 * Zp A B := by simp only [Zp, xi, kap]; ring
    rw [e, ← q, hρ]; ring
  refine ⟨ρ, isρ, fun σ hσ => rho_unique hσ isρ, by rw [gi]; exact L0, ?_,
    by rw [gi, serY_eq]; exact G.zpY⟩
  have si : s * s⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cs]; norm_num)
  have cd : constantCoeff (s * ρ * (ρ + kap A B)) = 2 := by
    rw [map_mul, csρ, map_add, cρ, ck]; norm_num
  have di := PowerSeries.mul_inv_cancel (s * ρ * (ρ + kap A B)) (by rw [cd]; norm_num)
  have hY : serY A B = (PowerSeries.mk fun n => (2 : ℚ) ^ n) - 2 * serB A B := by
    rw [serY_eq]; ext n
    rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl, map_sub, coeff_C_mul]; simp [serB]
  have sT := s_mul_two_pow
  have two : ρ + kap A B = 2 * ψ := by rw [hρ]; ring
  rw [two] at di ⊢
  set D := (s * ρ * (2 * ψ))⁻¹
  have ψ0 : s * ψ ≠ 0 := mul_ne_zero (ne_zero_of_const cs) (ne_zero_of_const G.cψ)
  have key : 2 * (s * serB A B) = 4 * w A * E A B * D := by
    apply mul_left_cancel₀ (ne_zero_of_const G.cψ)
    linear_combination 2 * G.bob - 2 * w A * E A B * g * di + 4 * w A * E A B * D * ψ * rg
  rw [hY]
  apply mul_left_cancel₀ (ne_zero_of_const cs)
  linear_combination sT - key - (1 - 4 * w A * E A B * D) * si

/-- Lemma 8.2, both parts. -/
theorem constant_ab (h : Pair A B) (hi : index B < index A) (hA : Constant A) :
    (Nonneg (xi A B) ∧ Nonneg (E A B) ∧ ∀ ρ, IsRho A B ρ → Nonneg (kap A B * (s * ρ)⁻¹)) ∧
    ∃ P : ℚ⟦X⟧, Zp A B * P = X ∧ Pos P := by
  obtain ⟨j, hj⟩ := exists_first h hi
  have h2 := h.two
  have hB := h.len.symm
  have hc := not_constant_right h hj
  have hne : ∀ b, B ≠ List.replicate A.length b := fun b hb =>
    hc ⟨b, by rw [← h.len]; exact hb⟩
  obtain ⟨β, hβ⟩ := hA
  obtain ⟨k, hk⟩ : ∃ k, A.length = k + 1 := ⟨A.length - 1, by omega⟩
  rw [hk] at hβ hB hne h2
  clear hk hj h hi
  subst hβ
  refine ⟨⟨?_, Const.nn_E hB, fun ρ hρ => ?_⟩, ?_⟩
  · have := Const.nn_add (Const.nn_C (List.replicate (k + 1) β) (List.replicate (k + 1) β))
      (Const.nn_ab_sub_cd (β := β) hB)
    rwa [xi, add_sub_assoc]
  · have cρ : constantCoeff (s * ρ) = 1 := by simp [const_s, hρ.1]
    have i := PowerSeries.mul_inv_cancel (s * ρ) (by rw [cρ]; norm_num)
    refine Const.nn_kap_g (Nat.succ_pos k) hB hne ?_ ?_
    · have := congrArg constantCoeff i
      rwa [map_mul, cρ, one_mul, map_one] at this
    · rw [← hρ.2]; linear_combination (s * ρ * (s * ρ)⁻¹ + 1) * i
  · have hZ := Const.Zp_eq (β := β) hB hne
    have hpos := Const.pos_inv_det (k + 1)
      {List.replicate (k + 1) β, (!β) :: List.replicate k β, B} (!β) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, (hne _).symm⟩
        · rw [List.replicate_succ, List.replicate_succ]; cases β <;> simp
        · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
          simp only [List.replicate_succ]; cases β <;> simp)
    have h0 := Trace.constantCoeff_det_pen
      (Trace.G (k + 1) {List.replicate (k + 1) β, (!β) :: List.replicate k β, B})
    have hinv := PowerSeries.mul_inv_cancel _ (show constantCoeff (Trace.pen (Trace.G (k + 1)
      {List.replicate (k + 1) β, (!β) :: List.replicate k β, B})).det ≠ 0 by
        rw [h0]; exact one_ne_zero)
    exact ⟨_, by rw [← hZ, mul_assoc, hinv, mul_one], hpos⟩

/-- Lemma 8.2(a). -/
theorem constant_a (h : Pair A B) (hi : index B < index A) (hA : Constant A) :
    Nonneg (xi A B) ∧ Nonneg (E A B) ∧ ∀ ρ, IsRho A B ρ → Nonneg (kap A B * (s * ρ)⁻¹) :=
  (constant_ab h hi hA).1

/-- Lemma 8.2(b): `P` is the series `t / (Zp)`. -/
theorem constant_b (h : Pair A B) (hi : index B < index A) (hA : Constant A) :
    ∃ P : ℚ⟦X⟧, Zp A B * P = X ∧ Pos P := (constant_ab h hi hA).2

/-- `v` is the series `N_y / (s N_y + y w E)`, where `N_y = κ² + y ξ`. -/
def IsV (A B : List Bool) (y : ℝ) (v : ℝ⟦X⟧) : Prop :=
  ((s * (kap A B) ^ 2).map (algebraMap ℚ ℝ) + PowerSeries.C y * (Zp A B).map (algebraMap ℚ ℝ)) * v
    = ((kap A B) ^ 2).map (algebraMap ℚ ℝ) + PowerSeries.C y * (xi A B).map (algebraMap ℚ ℝ)

/-- Lemma 8.3, the average. -/
theorem average_a (h : Pair A B) (v : ℝ → ℝ⟦X⟧) (hv : ∀ y, 0 ≤ y → y ≤ 4 → IsV A B y (v y)) (n : ℕ) :
    (2 : ℝ) ^ n * (1 - 2 * (winB A B n : ℝ))
      = 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, coeff n (v (4 * Real.sin θ ^ 2)) := by
  rw [averaging_identity h v hv n, winB]
  have := Real.pi_ne_zero
  push_cast
  field_simp

/-- Lemma 8.3, the consequence. -/
theorem average_b (h : Pair A B)
    (H : ∀ y, 0 ≤ y → y ≤ 4 → ∀ v, IsV A B y v → ∀ n, 0 < coeff n v) (n : ℕ) :
    winB A B n < 1 / 2 :=
  winB_lt_half (average h H n)

/-- The series `N_y`. -/
noncomputable def serN (A B : List Bool) (y : ℝ) : ℝ⟦X⟧ :=
  ((kap A B) ^ 2).map (algebraMap ℚ ℝ) + PowerSeries.C y * (xi A B).map (algebraMap ℚ ℝ)

theorem growth_aux {k : ℕ} (hk : 1 ≤ k) {N E' v : ℝ⟦X⟧} {y : ℝ} (hy : 0 ≤ y)
    (cN : constantCoeff N = 1)
    (e : ((1 - 2 * X) * N + PowerSeries.C y * (X ^ k * E')) * v = N)
    (H : ∀ M, y * (27 / 50 : ℝ) ^ (k - 1) * ∑ n ∈ Finset.range M,
      |coeff n (E' * N⁻¹)| * (27 / 50) ^ n ≤ 2 - 50 / 27) (n : ℕ) : 0 < coeff n v := by
  have iN := PowerSeries.inv_mul_cancel N (by rw [cN]; norm_num)
  refine Long.growth (k := k) (N := N.map Complex.ofRealHom) (E := E'.map Complex.ofRealHom)
    (u := N⁻¹.map Complex.ofRealHom) hk hy (by rw [← map_mul, iN, map_one]) ?_ (fun M => ?_) n
  · have := congrArg (PowerSeries.map Complex.ofRealHom) e
    simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_C] at this
    exact this
  · have e : Long.P M (E'.map Complex.ofRealHom * N⁻¹.map Complex.ofRealHom) =
        ∑ n ∈ Finset.range M, |coeff n (E' * N⁻¹)| * (27 / 50) ^ n := by
      rw [← map_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
    rw [e]; exact H M

theorem const_map {f : ℚ⟦X⟧} {r : ℚ} (h : constantCoeff f = r) :
    constantCoeff (f.map (algebraMap ℚ ℝ)) = r := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    coeff_zero_eq_constantCoeff_apply, h]; rfl

/-- Lemma 8.4. The bound on the norm is stated for its partial sums. -/
theorem growth (h : Pair A B) {y : ℝ} (hy : 0 ≤ y) {v : ℝ⟦X⟧} (hv : IsV A B y v)
    (H : ∀ M, y * (27 / 50 : ℝ) ^ (A.length - 1) * ∑ n ∈ Finset.range M,
      |coeff n ((E A B).map (algebraMap ℚ ℝ) * (serN A B y)⁻¹)| * (27 / 50) ^ n ≤ 2 - 50 / 27)
    (n : ℕ) : 0 < coeff n v := by
  have h2 := h.two
  have cN : constantCoeff (serN A B y) = 1 := by
    rw [serN, map_add, map_mul, const_map (r := 1) (by simp [kap, constC]),
      const_map (r := 0) (by simp [xi, constC])]
    simp
  refine growth_aux (by omega) hy cN ?_ H n
  have hv' := hv
  simp only [IsV, Zp, w, s, map_add, map_mul, map_sub, map_one, map_ofNat, map_pow,
    PowerSeries.map_X] at hv'
  simp only [serN, map_pow]
  linear_combination hv'

/-- Remark 2.3. -/
theorem remark_three : winA [false, false] [false, true] 3 = 1 / 4 ∧
    winB [false, false] [false, true] 3 = 3 / 8 ∧
    (((strings 3).filter fun x => occ [false, false] x = occ [false, true] x).card : ℚ) / 2 ^ 3 = 3 / 8 :=
  AliceBob.remark_three

/-- Remark 2.4. -/
theorem remark_mono : winB [false, true, false] [false, true, true] 7 = 51 / 128 ∧
    winB [false, true, false] [false, true, true] 8 = 50 / 128 := AliceBob.remark_mono

end Connected.AliceBob.Paper

/-- info: 'Connected.AliceBob.Paper.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Connected.AliceBob.Paper.main

/-- info: 'Connected.AliceBob.Paper.half_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Connected.AliceBob.Paper.half_a

/-- info: 'Connected.AliceBob.Paper.half_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Connected.AliceBob.Paper.half_b
