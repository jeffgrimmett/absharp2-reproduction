import Connected.AliceBob.LogsSmall
import Connected.AliceBob.Trace
import Connected.AliceBob.Fib

/-!
# Alice and Bob: the positive factor `F E / Z^2`

Sections 5 and 7 of the paper. The three cases are a constant word, words of length at most four,
and longer words, for which the logarithms of `P Q` and `Z^2` are compared degree by degree.
-/

namespace Connected.AliceBob

open PowerSeries

namespace Logs

/-- The series `∑ T_m t^m`. -/
noncomputable def serT (A B : List Bool) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (circ A B m : ℚ)

theorem coeff_serT (A B : List Bool) (m : ℕ) :
    coeff m (serT A B) = if m = 0 then 0 else (circ A B m : ℚ) := coeff_mk _ _

theorem ov_zero (U V : List Bool) : ov U V 0 = 0 := by simp [ov, Overlap]

theorem ov_big {U V : List Bool} {i : ℕ} (h : U.length ≤ i) : ov U V i = 0 := by
  unfold ov; exact ite_eq_right fun h1 => by have := h1.2.1; omega

theorem const_C (U V : List Bool) : constantCoeff (C U V) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, C, coeff_mk, ov_zero]

theorem const_E (A B : List Bool) : constantCoeff (E A B) = 1 := by simp [E, const_C]

theorem const_Z {A : List Bool} (B : List Bool) (h : 2 ≤ A.length) :
    constantCoeff (Z A B) = 1 := by
  simp [Z, s, w, const_C, const_E, show A.length ≠ 0 by omega]

/-- The logarithmic derivative of `Z⁻¹`. -/
theorem dinv {A B : List Bool} (h : 2 ≤ A.length)
    (tr : X * derivative (Z A B) = - (Z A B * serT A B)) :
    X * derivative (Z A B)⁻¹ = (Z A B)⁻¹ * serT A B := by
  have h1 : Z A B * (Z A B)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [const_Z B h]; simp)
  rw [derivative_inv']
  linear_combination (-(Z A B)⁻¹ ^ 2) * tr + (Z A B)⁻¹ * serT A B * h1

theorem inv_pos {A B : List Bool} (h : 2 ≤ A.length)
    (tr : X * derivative (Z A B) = - (Z A B * serT A B)) (h1 : 1 ≤ circ A B 1) :
    Pos (Z A B)⁻¹ := by
  refine log_pos (by simp [const_Z B h]) (dinv h tr) (fun n => ?_) ?_
  · rw [coeff_serT]; split_ifs <;> positivity
  · rw [coeff_serT, ite_eq_right (by norm_num)]; exact_mod_cast h1

/-- `(1 - t)^2 / Z^2` is strictly positive when each circle has at least two strings. -/
theorem sq_pos {A B : List Bool} (h : 2 ≤ A.length)
    (tr : X * derivative (Z A B) = - (Z A B * serT A B)) (h1 : ∀ m, 1 ≤ m → 2 ≤ circ A B m)
    {G : ℚ⟦X⟧} (hG : (1 - X) * G = 1) (hG1 : ∀ n, coeff n G = 1) :
    Pos ((1 - X) ^ 2 * (Z A B)⁻¹ ^ 2) := by
  refine log_pos (L := 2 * serT A B - 2 * (X * G)) (by simp [const_Z B h]) ?_ (fun n => ?_) ?_
  · have h2 := dinv h tr
    have h3 : derivative (1 - X : ℚ⟦X⟧) = -1 := by simp
    simp only [Derivation.leibniz, Derivation.leibniz_pow, h3, smul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination (2 * (1 - X) ^ 2 * (Z A B)⁻¹) * h2 + 2 * X * (1 - X) * (Z A B)⁻¹ ^ 2 * hG
  · have e : (2 : ℚ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    rw [e, map_sub, coeff_C_mul, coeff_C_mul, coeff_serT]
    rcases n with _ | n
    · simp
    · have : (2 : ℚ) ≤ circ A B (n + 1) := by exact_mod_cast h1 (n + 1) (by omega)
      rw [coeff_succ_X_mul, hG1, ite_eq_right (by omega)]
      linarith
  · have e : (2 : ℚ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    have : (2 : ℚ) ≤ circ A B 1 := by exact_mod_cast h1 1 le_rfl
    have h3 : coeff 1 (X * G) = 1 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, hG1]
    rw [e, map_sub, coeff_C_mul, coeff_C_mul, coeff_serT, h3, ite_eq_right (by norm_num)]
    linarith

theorem coeff_F {A B : List Bool} {j : ℕ} {F : ℚ⟦X⟧} (hF : C A A - C B B = X ^ j * F) (n : ℕ) :
    coeff n F = ov A A (j + n) - ov B B (j + n) := by
  have := congrArg (coeff (n + j)) hF
  rw [coeff_X_pow_mul, map_sub, C, C, coeff_mk, coeff_mk] at this
  rw [← this, add_comm]

theorem const_F {A B : List Bool} {j : ℕ} (hj : FirstShift A B j) {F : ℚ⟦X⟧}
    (hF : C A A - C B B = X ^ j * F) : constantCoeff F = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_F hF]
  simp [ov, hj.self, hj.other]

theorem coeff_E (A B : List Bool) (n : ℕ) : coeff n (E A B) =
    (if n = 0 then 1 else 0) + ov A A n + ov B B n - ov A B n - ov B A n := by
  simp [E, C, coeff_one]

/-- Non-negative partial sums. -/
theorem partial_nonneg {f G : ℚ⟦X⟧} (hG1 : ∀ n, coeff n G = 1) {k : ℕ} (hk : 1 ≤ k)
    (h0 : ∀ n, k ≤ n → coeff n f = 0)
    (h : ∀ n < k, 0 ≤ ∑ i ∈ Finset.range (n + 1), coeff i f) : Nonneg (f * G) := by
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j G)]
  simp only [hG1, mul_one]
  rcases Nat.lt_or_ge n k with h1 | h1
  · exact h n h1
  · have h2 := h (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h2
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : k ≤ n + 1))]
    · exact h2
    · intro i _ hi
      exact h0 i (by simpa using hi)

/-- One word constant. -/
theorem case_const {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (tr : X * derivative (Z A B) = - (Z A B * serT A B))
    {F : ℚ⟦X⟧} (hF : C A A - C B B = X ^ j * F) (hc : Constant A ∨ Constant B) :
    Pos (F * E A B * (Z A B)⁻¹ ^ 2) := by
  have hl := h.len
  have rep : ∀ (U : List Bool) (b : Bool), U = List.replicate U.length b →
      ∀ r < U.length, lt U r = b := by
    intro U b hU r hr
    rw [hU, lt]; simp [List.getD, hr]
  have self : ∀ U : List Bool, Constant U → ∀ i, 1 ≤ i → i < U.length → Overlap U U i := by
    rintro U ⟨b, hU⟩ i h1 h2
    refine (overlap_iff rfl).2 ⟨h1, h2, fun r hr => ?_⟩
    rw [rep U b hU _ hr, rep U b hU r (by omega)]
  have hB : ¬ Constant B := fun hB =>
    hj.other (self B hB j hj.self.1 (by rw [← hl]; exact hj.self.2.1))
  have hA : Constant A := hc.resolve_right hB
  have ovn : ∀ U V : List Bool, ∀ i, 0 ≤ ov U V i := fun U V i => by
    unfold ov; split_ifs <;> norm_num
  have ovl : ∀ U V : List Bool, ∀ i, ov U V i ≤ 1 := fun U V i => by
    unfold ov; split_ifs <;> norm_num
  have hF0 : Nonneg F := by
    intro n
    rw [coeff_F hF]
    by_cases h1 : j + n < A.length
    · rw [ov, ite_eq_left (self A hA _ (by have := hj.self.1; omega) h1)]
      linarith [ovl B B (j + n)]
    · rw [ov_big (by omega), ov_big (by omega)]; norm_num
  have hE0 : Nonneg (E A B) := by
    intro n
    rw [coeff_E]
    by_cases h1 : 1 ≤ n ∧ n < A.length
    · rw [ite_eq_right (by omega), show ov A A n = 1 from ite_eq_left (self A hA n h1.1 h1.2)]
      by_cases h2 : Overlap A B n ∧ Overlap B A n
      · obtain ⟨b, hb⟩ := hA
        have h3 := ((overlap_iff hl).1 h2.1).2.2
        have h4 := ((overlap_iff hl.symm).1 h2.2).2.2
        have h5 : Overlap B B n := (overlap_iff rfl).2 ⟨h1.1, by omega, fun r hr => by
          rw [h4 r hr, ← h3 r (by omega), rep A b hb _ (by omega), rep A b hb _ (by omega)]⟩
        rw [show ov B B n = 1 from ite_eq_left h5]
        linarith [ovl A B n, ovl B A n]
      · have h3 : ov A B n + ov B A n ≤ 1 := by
          unfold ov; split_ifs <;> first | tauto | norm_num
        linarith [ovn B B n]
    · rcases Nat.eq_zero_or_pos n with h2 | h2
      · subst h2; simp [ov_zero]
      · rw [ov_big (by omega), ov_big (by omega), ov_big (by omega), ov_big (by omega),
          ite_eq_right (by omega)]
        norm_num
  have h1 : 1 ≤ circ A B 1 := by
    obtain ⟨b, hb⟩ := hA
    refine circ_pos hl le_rfl (!b) (fun h2 => ?_) (fun h2 => hB ⟨_, h2⟩)
    have h3 := rep A _ hb 0 (by have := h.two; omega)
    rw [rep A _ h2 0 (by have := h.two; omega)] at h3
    cases b <;> simp at h3
  have hZ := inv_pos h.two tr h1
  refine pos_mul (nonneg_mul hF0 hE0) (by simp [const_F hj hF, const_E]) ?_
  rw [pow_two]
  exact pos_mul (Pos.nonneg hZ) (by simp [const_Z B h.two]) hZ

/-- Neither word constant, and length at most four. -/
theorem case_small {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (tr : X * derivative (Z A B) = - (Z A B * serT A B))
    {F : ℚ⟦X⟧} (hF : C A A - C B B = X ^ j * F) (hA : ¬ Constant A) (hB : ¬ Constant B)
    (hk : A.length ≤ 4) : Pos (F * E A B * (Z A B)⁻¹ ^ 2) := by
  have hl := h.len
  have h2 := h.two
  have hT := fun m hm => circ_two hl (m := m) hm hA hB
  obtain ⟨G, hGd⟩ : ∃ G : ℚ⟦X⟧, G = PowerSeries.mk fun _ => 1 := ⟨_, rfl⟩
  have hG1 : ∀ n, coeff n G = 1 := fun n => by rw [hGd, coeff_mk]
  have hG0 : constantCoeff G = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, hG1]
  have hG : (1 - X) * G = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, hG1, coeff_one]
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, hG1]; simp
  rcases small_cases h hj hA hB hk with hg | hg
  · have hE : Nonneg (E A B * G) := by
      refine partial_nonneg hG1 (k := A.length) (by omega) (fun n hn => ?_) (fun n hn => ?_)
      · rw [coeff_E, ov_big (by omega), ov_big (by omega), ov_big (by omega), ov_big (by omega),
          ite_eq_right (by omega)]
        norm_num
      · have := hg.1 n hn
        have h3 : ∑ i ∈ Finset.range (n + 1), coeff i (E A B) =
            ((∑ i ∈ Finset.range (n + 1), Ez A B i : ℤ) : ℚ) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_E, ov_eq, ov_eq, ov_eq, ov_eq, Ez]; push_cast; rfl
        rw [h3]; exact_mod_cast this
    have hF' : Nonneg (F * G) := by
      refine partial_nonneg hG1 (k := A.length) (by omega) (fun n hn => ?_) (fun n hn => ?_)
      · rw [coeff_F hF, ov_big (by omega), ov_big (by omega)]; norm_num
      · have := hg.2 n hn
        have h3 : ∑ i ∈ Finset.range (n + 1), coeff i F =
            ((∑ i ∈ Finset.range (n + 1), (oz A A (j + i) - oz B B (j + i)) : ℤ) : ℚ) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_F hF, ov_eq, ov_eq]; push_cast; rfl
        rw [h3]; exact_mod_cast this
    have e : F * E A B * (Z A B)⁻¹ ^ 2 =
        (F * G) * (E A B * G) * ((1 - X) ^ 2 * (Z A B)⁻¹ ^ 2) := by
      linear_combination (-(F * E A B * (Z A B)⁻¹ ^ 2) * ((1 - X) * G + 1)) * hG
    rw [e]
    exact pos_mul (nonneg_mul hF' hE) (by simp [const_F hj hF, const_E, hG0])
      (sq_pos h2 tr hT hG hG1)
  · obtain ⟨hk4, rfl, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hcd⟩ := hg
    have hC : ∀ U V : List Bool, U.length = 4 → ∀ p q r : ℤ, Is U V p q r →
        C U V = PowerSeries.C (p : ℚ) * X + PowerSeries.C (q : ℚ) * X ^ 2 +
          PowerSeries.C (r : ℚ) * X ^ 3 := by
      rintro U V hU p q r ⟨rfl, rfl, rfl⟩
      ext n
      rw [C, coeff_mk]
      simp only [map_add, coeff_C_mul, coeff_X_pow, coeff_X, ← ov_eq]
      rcases Nat.lt_or_ge n 4 with h1 | h1
      · interval_cases n <;> simp [ov_zero]
      · rw [ov_big (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        ring
    have hB4 : B.length = 4 := by omega
    have eA := hC A A hk4 _ _ _ ⟨a1, a2, a3⟩
    have eB := hC B B hB4 _ _ _ ⟨b1, b2, b3⟩
    have hF1 : F = 1 := by
      ext n
      rw [coeff_F hF, coeff_one]
      rcases n with _ | n
      · simp [ov, hj.self, hj.other]
      · rw [ov_big (by omega), ov_big (by omega)]; simp
    have hEZ : E A B = 1 - 2 * X ^ 2 ∧ Z A B = (1 - X) * (1 - (X + X ^ 2 + X ^ 4)) := by
      rcases hcd with ⟨c, d⟩ | ⟨c, d⟩ <;>
      · have eC := hC A B hk4 _ _ _ c
        have eD := hC B A hB4 _ _ _ d
        have e : E A B = 1 - 2 * X ^ 2 := by
          rw [E, eA, eB, eC, eD]; simp; ring
        refine ⟨e, ?_⟩
        rw [Z, e, eA, eB, eC, eD, s, w, hk4]; simp; ring
    obtain ⟨hE, hZ⟩ := hEZ
    have hZp := inv_pos h2 tr (by have := hT 1 le_rfl; omega)
    have hZi : Z A B * (Z A B)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [const_Z B h2]; simp)
    obtain ⟨R, hR⟩ : ∃ R : ℚ⟦X⟧, (1 - (X + X ^ 2 + X ^ 4)) * R = 1 :=
      ⟨_, PowerSeries.mul_inv_cancel _ (by simp)⟩
    have hXn : ∀ m : ℕ, Nonneg (X ^ m : ℚ⟦X⟧) := fun m n => by
      rw [coeff_X_pow]; split_ifs <;> norm_num
    have hRn : Nonneg R := by
      refine inv_nonneg (fun n => ?_) (by simp) hR
      have h1 := hXn 1 n
      rw [pow_one] at h1
      rw [map_add, map_add]
      exact add_nonneg (add_nonneg h1 (hXn 2 n)) (hXn 4 n)
    have e : E A B * (Z A B)⁻¹ = G + X ^ 1 * R + X ^ 4 * (Z A B)⁻¹ := by
      have h3 : Z A B * (E A B * (Z A B)⁻¹) =
          Z A B * (G + X ^ 1 * R + X ^ 4 * (Z A B)⁻¹) := by
        have h4 : Z A B * G = 1 - (X + X ^ 2 + X ^ 4) := by
          rw [hZ]; linear_combination (1 - (X + X ^ 2 + X ^ 4)) * hG
        have h5 : Z A B * R = 1 - X := by
          rw [hZ]; linear_combination (1 - X) * hR
        rw [hE]
        linear_combination (1 - 2 * X ^ 2 - X ^ 4) * hZi - h4 - X * h5
      exact mul_left_cancel₀ (fun h0 => by rw [h0] at hZi; simp at hZi) h3
    have hn : Nonneg (E A B * (Z A B)⁻¹) := by
      rw [e]
      intro n
      rw [map_add, map_add]
      exact add_nonneg (add_nonneg (by rw [hG1]; norm_num) (nonneg_mul (hXn 1) hRn n))
        (nonneg_mul (hXn 4) (Pos.nonneg hZp) n)
    rw [hF1, one_mul, pow_two, ← mul_assoc]
    exact pos_mul hn (by simp [const_E, const_Z B h2]) hZp

/-- Neither word constant, and length at least five. -/
theorem case_long {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (tr : X * derivative (Z A B) = - (Z A B * serT A B))
    (fib : Nonneg (E A B * (1 - X - X ^ 2 : ℚ⟦X⟧)⁻¹))
    {F : ℚ⟦X⟧} (hF : C A A - C B B = X ^ j * F) (hA : ¬ Constant A) (hB : ¬ Constant B)
    (hk : 5 ≤ A.length) : Pos (F * E A B * (Z A B)⁻¹ ^ 2) := by
  have h2 := h.two
  obtain ⟨σ, hσ⟩ : ∃ σ : ℚ⟦X⟧, σ = PowerSeries.mk (uS A B j) := ⟨_, rfl⟩
  have cσ : ∀ n, coeff n σ = uS A B j n := fun n => by rw [hσ, coeff_mk]
  have hσn : Nonneg σ := fun n => by rw [cσ]; exact uS_nonneg _ _ _ _
  have hσ0 : constantCoeff σ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, cσ]; simp [uS]
  obtain ⟨R, hR⟩ : ∃ R : ℚ⟦X⟧, (1 - σ) * R = 1 :=
    ⟨_, PowerSeries.mul_inv_cancel _ (by simp [hσ0])⟩
  have hRn := inv_nonneg hσn hσ0 hR
  have hR0 : constantCoeff R = 1 := by
    have := congrArg constantCoeff hR
    simpa [hσ0] using this
  -- `F / P ≥ 0`
  have hFR : Nonneg (F * R) := by
    have e : F * R = 1 + (F - (1 - σ)) * R := by linear_combination hR
    have h3 : Nonneg (F - (1 - σ)) := by
      intro n
      rw [map_sub, map_sub, cσ, coeff_F hF, coeff_one]
      rcases n with _ | n
      · simp [ov, hj.self, hj.other, uS]
      · unfold uS ov
        by_cases h4 : Overlap A A (j + (n + 1)) <;> by_cases h5 : Overlap B B (j + (n + 1)) <;>
          simp [h4, h5]
    intro n
    rw [e, map_add]
    exact add_nonneg (by rw [coeff_one]; split_ifs <;> norm_num) (nonneg_mul h3 hRn n)
  -- the parts one and two
  obtain ⟨τ, hτ⟩ : ∃ τ : ℚ⟦X⟧, τ = X + X ^ 2 := ⟨_, rfl⟩
  have hτ0 : constantCoeff τ = 0 := by simp [hτ]
  have cτ : (fun n => coeff n τ) = uQ := by
    funext n
    rw [hτ, map_add, coeff_X, coeff_X_pow, uQ]
    by_cases h3 : n = 1
    · simp [h3]
    · by_cases h4 : n = 2 <;> simp [h3, h4]
  have eQ : (1 - X - X ^ 2 : ℚ⟦X⟧) = 1 - τ := by rw [hτ]; ring
  rw [eQ] at fib
  set Q' := (1 - τ)⁻¹ with hQ'
  have hQ : (1 - τ) * Q' = 1 := PowerSeries.mul_inv_cancel _ (by simp [hτ0])
  have hQ0 : constantCoeff Q' = 1 := by
    have := congrArg constantCoeff hQ
    simpa [hτ0] using this
  have r1 := rec_of_series (σ := σ) (L := X * derivative σ * R) hσ0
    (by linear_combination (X * derivative σ) * hR)
  have r2 := rec_of_series (σ := τ) (L := X * derivative τ * Q') hτ0
    (by linear_combination (X * derivative τ) * hQ)
  rw [cτ] at r2
  rw [show (fun n => coeff n σ) = uS A B j from funext cσ] at r1
  have e2 : (2 : ℚ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  have cL : ∀ n, coeff n (2 * serT A B - X * derivative σ * R - X * derivative τ * Q') =
      2 * (if n = 0 then 0 else (circ A B n : ℚ)) - coeff n (X * derivative σ * R)
        - coeff n (X * derivative τ * Q') := fun n => by
    rw [map_sub, map_sub, e2, coeff_C_mul, coeff_serT]
  have key : Pos ((1 - σ) * (1 - τ) * (Z A B)⁻¹ ^ 2) := by
    refine log_pos (L := 2 * serT A B - X * derivative σ * R - X * derivative τ * Q')
      (by simp [const_Z B h2, hσ0, hτ0]) ?_ (fun n => ?_) ?_
    · have h3 := dinv h2 tr
      have h4 : derivative (1 - σ) = - derivative σ := by simp
      have h5 : derivative (1 - τ) = - derivative τ := by simp
      simp only [Derivation.leibniz, Derivation.leibniz_pow, h4, h5, smul_eq_mul, nsmul_eq_mul]
      push_cast
      linear_combination (2 * (1 - σ) * (1 - τ) * (Z A B)⁻¹) * h3 +
        (1 - τ) * (Z A B)⁻¹ ^ 2 * (X * derivative σ) * hR +
        (1 - σ) * (Z A B)⁻¹ ^ 2 * (X * derivative τ) * hQ
    · rw [cL]
      rcases Nat.eq_zero_or_pos n with h3 | h3
      · subst h3; simp
      · have := goal h hj hA hB hk r1 r2 h3
        rw [ite_eq_right (by omega)]
        linarith
    · rw [cL, ite_eq_right (by norm_num)]
      have h3 := (luc_small r2).1
      have h4 := r1.small.1
      have h5 := uS_le A B j 1
      have h6 : (2 : ℚ) ≤ circ A B 1 := by exact_mod_cast circ_two h.len le_rfl hA hB
      rw [h3, h4]
      linarith
  have e : F * E A B * (Z A B)⁻¹ ^ 2 =
      (F * R) * (E A B * Q') * ((1 - σ) * (1 - τ) * (Z A B)⁻¹ ^ 2) := by
    linear_combination (-(F * E A B * (Z A B)⁻¹ ^ 2)) * hR -
      (F * E A B * (Z A B)⁻¹ ^ 2 * ((1 - σ) * R)) * hQ
  rw [e]
  exact pos_mul (nonneg_mul hFR fib) (by simp [const_F hj hF, const_E, hR0, hQ0]) key

end Logs

/-- `F E / Z^2` is strictly positive in every degree, given the formula for the logarithmic
derivative of `Z` (`trace_log`) and the Fibonacci bound (`fib`) for the pair. -/
theorem factor_pos' {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (trace : X * (PowerSeries.derivative (Z A B)) =
      - (Z A B * PowerSeries.mk fun m => if m = 0 then 0 else (circ A B m : ℚ)))
    (fib : ¬ Constant A → ¬ Constant B → 5 ≤ A.length →
      Nonneg (E A B * (1 - X - X ^ 2 : ℚ⟦X⟧)⁻¹))
    (F : ℚ⟦X⟧) (hF : C A A - C B B = X ^ j * F) :
    Pos (F * E A B * (Z A B)⁻¹ ^ 2) := by
  by_cases hA : Constant A
  · exact Logs.case_const h hj trace hF (.inl hA)
  by_cases hB : Constant B
  · exact Logs.case_const h hj trace hF (.inr hB)
  rcases Nat.lt_or_ge A.length 5 with hk | hk
  · exact Logs.case_small h hj trace hF hA hB (by omega)
  · exact Logs.case_long h hj trace (fib hA hB hk) hF hA hB hk

/-- `F E / Z^2` is strictly positive in every degree. -/
theorem factor_pos {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (F : ℚ⟦X⟧) (hF : C A A - C B B = X ^ j * F) :
    Pos (F * E A B * (Z A B)⁻¹ ^ 2) :=
  factor_pos' h hj (trace_log h) (fun hA hB hk => fib h hj hA hB hk) F hF

end Connected.AliceBob
