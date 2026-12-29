import Connected.AliceBob.Core

/-!
# Proposition 2.5: the finite formula

With `x = U J²` and `z = U / H²` we have `x = z (1 + x)²`, and the partial sums of
`∑ r, binom(2r+1, r) z^r` differ from `(1 + x)² / (1 - x)` by a multiple of `z ^ M`, which is
found explicitly.
-/

namespace Connected.AliceBob

open PowerSeries

namespace Formula

/-- The remainder `∑ i, binom(2m+1, m+1+i) x^i`. -/
noncomputable def rem (m : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i ((2 * m + 1).choose (m + 1 + i) : ℚ)

theorem coeff_rem (m i : ℕ) : (rem m).coeff i = (2 * m + 1).choose (m + 1 + i) := by
  rw [rem, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    rw [Finset.mem_range] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem choose_two (n r : ℕ) :
    (n + 2).choose (r + 2) = n.choose r + 2 * n.choose (r + 1) + n.choose (r + 2) := by
  rw [Nat.choose_succ_succ (n + 1) (r + 1), Nat.choose_succ_succ n r,
    Nat.choose_succ_succ n (r + 1)]
  ring

theorem rem_step (m : ℕ) : rem m * (1 + Polynomial.X) ^ 2
    = Polynomial.X * rem (m + 1) + Polynomial.C ((2 * m + 1).choose m : ℚ) * (1 - Polynomial.X) := by
  have e : rem m * (1 + Polynomial.X) ^ 2 =
      rem m + 2 * (Polynomial.X * rem m) + Polynomial.X * (Polynomial.X * rem m) := by ring
  have sy : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) :=
    (Nat.choose_symm_half m).symm
  rw [e]
  ext i
  rcases i with _ | _ | i
  · simp [Polynomial.mul_coeff_zero, coeff_rem, sy]
  · rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_sub, coeff_rem, zero_add, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
      Polynomial.coeff_one, Polynomial.coeff_X_one]
    have := choose_two (2 * m + 1) m
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, show m + 1 + 1 + 0 = m + 2 by ring, this, ← sy]
    push_cast; norm_num; ring_nf
  · rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_sub, coeff_rem, Polynomial.coeff_one, Polynomial.coeff_X]
    have := choose_two (2 * m + 1) (m + 1 + i)
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring,
      show m + 1 + 1 + (i + 1) = m + 1 + i + 2 by ring, this,
      show m + 1 + (i + 1 + 1) = m + 1 + i + 2 by ring,
      show m + 1 + (i + 1) = m + 1 + i + 1 by ring]
    push_cast; simp; ring

theorem partial_sum {x z : ℚ⟦X⟧} (hx : x = z * (1 + x) ^ 2) (M : ℕ) :
    (1 - x) * ∑ r ∈ Finset.range M, (((2 * r + 1).choose r : ℕ) : ℚ⟦X⟧) * z ^ r
      = (1 + x) ^ 2 * (1 - z ^ M * Polynomial.aeval x (rem M)) := by
  induction M with
  | zero =>
    have : rem 0 = 1 := by simp [rem]
    simp [this]
  | succ M ih =>
    have st := congrArg (Polynomial.aeval x) (rem_step M)
    simp only [map_mul, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
      map_natCast] at st
    rw [Finset.sum_range_succ, mul_add, ih]
    linear_combination (-(z ^ M)) * st - z ^ M * Polynomial.aeval x (rem (M + 1)) * hx

end Formula

variable {A B : List Bool}

/-- The series `p` of the paper. -/
noncomputable def serp (A B : List Bool) : ℚ⟦X⟧ := Zp A B * (Z A B)⁻¹
/-- The series `q` of the paper. -/
noncomputable def serq (A B : List Bool) : ℚ⟦X⟧ := Zq A B * (Z A B)⁻¹
/-- The series `U = p q` of the paper. -/
noncomputable def serU (A B : List Bool) : ℚ⟦X⟧ := serp A B * serq A B
/-- The series `H = s / Z + p + q` of the paper. -/
noncomputable def serH (A B : List Bool) : ℚ⟦X⟧ := s * (Z A B)⁻¹ + serp A B + serq A B

/-- Proposition 2.5. -/
theorem finite_formula (h : Pair A B) {j : ℕ} (F : ℚ⟦X⟧) (hF : C A A - C B B = X ^ j * F) (m : ℕ) :
    2 ^ (A.length + j + m) * (winB A B (A.length + j + m) - winA A B (A.length + j + m))
      = coeff m (F * E A B * (Z A B)⁻¹ ^ 2 * ∑ r ∈ Finset.range (m / 2 + 1),
          (((2 * r + 1).choose r : ℕ) : ℚ⟦X⟧) * (serU A B ^ r * (serH A B)⁻¹ ^ (2 * r + 2))) := by
  obtain ⟨φ, ψ, g, G⟩ := gfData h
  obtain ⟨p, q, V, R⟩ := retData h
  obtain ⟨J, cJ, DJ, -, -, e1, e2⟩ := positive_factor h G R
  have cZ := const_Z (A := A) (B := B) h.two
  have Zi : Z A B * (Z A B)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cZ]; norm_num)
  have hp : serp A B = p := by rw [serp, ← R.Zpp]; linear_combination p * Zi
  have hq : serq A B = q := by rw [serq, ← R.Zqq]; linear_combination q * Zi
  have hs : s * (Z A B)⁻¹ = (1 - p) * (1 - q) - V := by
    rw [← R.det]; linear_combination ((1 - p) * (1 - q) - V) * Zi
  have hH : serH A B = 1 + p * q - V := by rw [serH, hs, hp, hq]; ring
  have hU : serU A B = p * q := by rw [serU, hp, hq]
  have cH : constantCoeff (serH A B) = 1 := by rw [hH]; simp [R.cp, R.cV]
  have Hi : serH A B * (serH A B)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cH]; norm_num)
  set I := (serH A B)⁻¹ with hI
  rw [← hH, ← hU] at e1
  rw [← hU] at e2
  set U := serU A B with hUd
  set x := U * J ^ 2 with hx
  have Je : J = (1 + x) * I := by linear_combination I * e1 - J * Hi
  have xz : x = U * I ^ 2 * (1 + x) ^ 2 := by
    calc x = U * J ^ 2 := rfl
      _ = U * ((1 + x) * I) ^ 2 := by rw [← Je]
      _ = _ := by ring
  have S := Formula.partial_sum xz (m / 2 + 1)
  have reg : ∑ r ∈ Finset.range (m / 2 + 1),
      (((2 * r + 1).choose r : ℕ) : ℚ⟦X⟧) * (U ^ r * I ^ (2 * r + 2))
      = I ^ 2 * ∑ r ∈ Finset.range (m / 2 + 1),
        (((2 * r + 1).choose r : ℕ) : ℚ⟦X⟧) * (U * I ^ 2) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, ← pow_mul]; ring
  rw [reg]
  set T := ∑ r ∈ Finset.range (m / 2 + 1),
        (((2 * r + 1).choose r : ℕ) : ℚ⟦X⟧) * (U * I ^ 2) ^ r with hT
  have dU : X ^ 2 ∣ U := by
    rw [hU, sq]
    exact mul_dvd_mul (X_dvd_iff.2 R.cp) (X_dvd_iff.2 R.cq)
  have cx : constantCoeff (1 - x) = 1 := by rw [hx, hU]; simp [R.cp]
  have x1 : (1 - x) * (1 - x)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cx]; norm_num)
  set K := J * (Z A B * g) with hK
  have Kx : (1 - x) * K = J ^ 2 := by rw [hK]; linear_combination J * e2
  have dvd : X ^ (m + 1) ∣ K - I ^ 2 * T := by
    have e : K - I ^ 2 * T = (1 - x)⁻¹ * ((1 + x) ^ 2 * I ^ 2 *
        ((U * I ^ 2) ^ (m / 2 + 1) * Polynomial.aeval x (Formula.rem (m / 2 + 1)))) := by
      have J2 : J ^ 2 = (1 + x) ^ 2 * I ^ 2 := by rw [← mul_pow, ← Je]
      linear_combination (-(K - I ^ 2 * T)) * x1 + (1 - x)⁻¹ * Kx + (1 - x)⁻¹ * J2
        - (1 - x)⁻¹ * I ^ 2 * S
    rw [e]
    refine Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right ?_ _) _) _
    calc (X : ℚ⟦X⟧) ^ (m + 1) ∣ X ^ (2 * (m / 2 + 1)) := pow_dvd_pow _ (by omega)
      _ = (X ^ 2) ^ (m / 2 + 1) := by rw [pow_mul]
      _ ∣ _ := pow_dvd_pow_of_dvd (dU.mul_right _) _
  have D := G.diff h hF DJ
  have lhs : 2 ^ (A.length + j + m) * (winB A B (A.length + j + m) - winA A B (A.length + j + m))
      = coeff (A.length + j + m) (serB A B - serA A B) := by
    rw [winA, winB]; simp only [serA, serB, map_sub, coeff_mk]; field_simp
  rw [lhs, D, add_comm (A.length + j) m, coeff_X_pow_mul, ← sub_eq_zero, ← map_sub, ← mul_sub]
  exact X_pow_dvd_iff.1 (dvd.mul_left _) m (by omega)

end Connected.AliceBob
