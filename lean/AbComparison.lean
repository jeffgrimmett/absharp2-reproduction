import Connected.AliceBob.Core
import Connected.AliceBob.Logs

/- The multiplier in AbComparison.tex. This file does not import the short-word
   tables, or the proof of the half bound. The three sign tests are hypotheses. -/
namespace Connected.AliceBob.Comparison
open PowerSeries
variable {A B : List Bool}

noncomputable def L (A B : List Bool) := kap A B + 2 * xi A B
noncomputable def Y (A B : List Bool) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (2 : ℚ) ^ n - 2 * cntB A B n

theorem identity (h : Pair A B) (ha : ¬ Constant A) (hb : ¬ Constant B) :
    ∃ g D : ℚ⟦X⟧, Nonneg g ∧ Nonneg D ∧
      Y A B = g * (L A B - 2 * xi A B * D) ∧
      ∀ l : ℚ⟦X⟧, (s + l * w A) * Y A B =
        1 + w A * g * ((l * L A B - 2 * E A B) + 2 * D * (E A B - l * xi A B)) := by
  obtain ⟨φ, ψ, g, G⟩ := gfData h
  obtain ⟨p, q, V, R⟩ := retData h
  obtain ⟨J, -, dj, hj, hz, -⟩ := positive_factor h G R
  have inv := Logs.inv_pos h.two (trace_log h) (by
    have := Logs.circ_two h.len (m := 1) le_rfl ha hb
    omega)
  have hi : Nonneg (Z A B)⁻¹ := fun n => (inv n).le
  have hg := hz.mul hi
  rw [mul_comm (Z A B) g, mul_assoc, PowerSeries.mul_inv_cancel _ (by
    rw [const_Z h.two]; norm_num), mul_one] at hg
  let D := q * J
  have qj : ψ * D = ψ - 1 := by
    unfold D
    have zq : Z A B * q = s * (φ * (ψ - 1)) := by rw [R.Zqq, ← G.zq]
    apply mul_left_cancel₀ (mul_ne_zero (ne_zero_of_const (const_Z (B := B) h.two))
      (mul_ne_zero (ne_zero_of_const const_s) (ne_zero_of_const G.cφ)))
    linear_combination (Z A B * q) * dj + (Z A B) * zq
  have r : s * (2 * ψ - kap A B) * g = 1 := by rw [← G.gρ, G.φψ, kap]; ring
  have u := G.quad
  unfold Zp at u
  have sy : s * ψ * Y A B = ψ - 2 * (w A * E A B * g) := by
    have eq : Y A B = (PowerSeries.mk fun n => (2 : ℚ) ^ n) - 2 * serB A B := by
      ext n
      rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl, map_sub, coeff_C_mul]
      simp [Y, serB]
    rw [eq]
    linear_combination ψ * s_mul_two_pow - 2 * G.bob
  have y : Y A B = g * (L A B - 2 * xi A B * D) := by
    apply mul_left_cancel₀ (mul_ne_zero (ne_zero_of_const const_s) (ne_zero_of_const G.cψ))
    unfold L
    linear_combination sy - ψ * r + 2 * g * u + 2 * s * g * xi A B * qj
  refine ⟨g, D, hg, R.q0.mul hj, y, fun l => ?_⟩
  have v : s * Y A B = 1 - 2 * w A * E A B * g * (1 - D) := by
    apply mul_left_cancel₀ (ne_zero_of_const G.cψ)
    linear_combination sy - 2 * w A * E A B * g * qj
  linear_combination v + l * w A * y

theorem reduction (h : Pair A B) (ha : ¬ Constant A) (hb : ¬ Constant B)
    (l F : ℚ⟦X⟧) (hf : F * (s + l * w A) = 1)
    (pf : Pos F) (hr : Nonneg (F * (l * L A B - 2 * E A B)))
    (hs : Nonneg (F * (E A B - l * xi A B))) (n : ℕ) : winB A B n < 1 / 2 := by
  obtain ⟨g, D, hg, hd, -, eq⟩ := identity h ha hb
  have hw : Nonneg (w A) := fun m => by rw [w, coeff_X_pow]; split_ifs <;> norm_num
  have u := hd.mul hs
  have v := (hw.mul hg).mul (hr.add (u.add u))
  have ey : Y A B = F + w A * g * (F * (l * L A B - 2 * E A B) +
      (D * (F * (E A B - l * xi A B)) + D * (F * (E A B - l * xi A B)))) := by
    linear_combination F * eq l - Y A B * hf
  have pos : 0 < coeff n (Y A B) := by
    rw [ey, map_add]
    exact add_pos_of_pos_of_nonneg (pf n) (v n)
  rw [Y, coeff_mk, sub_pos] at pos
  rw [winB, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

#print axioms identity
#print axioms reduction
end Connected.AliceBob.Comparison
