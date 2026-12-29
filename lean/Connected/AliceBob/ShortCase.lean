import Connected.AliceBob.ShortPoly

/-!
# Short words, part 2: the check of one case

Everything depends on the four overlap polynomials only. If `Zp = t^i q`, `ξ = t^i x` and `m` is an
auxiliary polynomial, and if the series `U = E κ m / Z`, `1 / (q m)` and
`(x m + t^(k-i) u) / (q m)` have non-negative coefficients, those of the last one positive, where `u`
is the beginning of `U`, then all coefficients of `Y` are positive.
-/

namespace Connected.AliceBob.Short

open PowerSeries

noncomputable section

theorem nonneg_mul {f g : ℚ⟦X⟧} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f * g) := fun n => by
  rw [coeff_mul]; exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

theorem coeff_le_mul {f h : ℚ⟦X⟧} (hf : Nonneg f) (hh : Nonneg h) (h0 : constantCoeff h = 1)
    (n : ℕ) : coeff n f ≤ coeff n (f * h) := by
  rw [coeff_mul]
  have := Finset.single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 h)
    (s := Finset.HasAntidiagonal.antidiagonal n) (fun p _ => mul_nonneg (hf _) (hh _))
    (show (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)
  simpa [h0] using this

theorem main_abs {Y g Zp' xi' W Z' q x m U I y u : ℚ⟦X⟧} {k i e : ℕ}
    (hcore : Zp' * Y = xi' + X ^ k * W * g) (hZg : Nonneg (Z' * g))
    (hZ0 : constantCoeff Z' = 1) (hg0 : constantCoeff g = 1) (hk : k = i + e)
    (hZp : Zp' = X ^ i * q) (hxi : xi' = X ^ i * x)
    (hU : Z' * U = W * m) (hUn : Nonneg U) (hu : ∀ n, coeff n u ≤ coeff n U)
    (hI : q * m * I = 1) (hIn : Nonneg I)
    (hy : q * m * y = x * m + X ^ e * u) (hyp : Pos y) : Pos Y := by
  have hqY : q * Y = x + X ^ e * W * g := by
    have : (X : ℚ⟦X⟧) ^ i * (q * Y) = X ^ i * (x + X ^ e * W * g) := by
      rw [← mul_assoc, ← hZp, hcore, hxi, hk, pow_add]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this
  have hYe : Y = y + X ^ e * (I * (U * (Z' * g) - u)) := by
    have h1 : Y = I * (m * (q * Y)) := by
      calc Y = (q * m * I) * Y := by rw [hI, one_mul]
        _ = _ := by ring
    have h2 : y = I * (x * m + X ^ e * u) := by
      calc y = (q * m * I) * y := by rw [hI, one_mul]
        _ = I * (q * m * y) := by ring
        _ = _ := by rw [hy]
    rw [h1, h2, hqY]
    have : U * (Z' * g) = W * m * g := by rw [← hU]; ring
    rw [this]; ring
  have hn : Nonneg (U * (Z' * g) - u) := fun n => by
    rw [map_sub, sub_nonneg]
    exact (hu n).trans (coeff_le_mul hUn hZg (by simp [hZ0, hg0]) n)
  have hX : Nonneg ((X : ℚ⟦X⟧) ^ e) := fun n => by rw [coeff_X_pow]; split <;> norm_num
  intro n
  rw [hYe, map_add]
  exact add_pos_of_pos_of_nonneg (hyp n) (nonneg_mul hX (nonneg_mul hIn hn) n)

/-! ### Division by a polynomial, with one recurrence for several numerators -/

/-- Pass on the tail of `D = 1 + ...` and the lengths of `R` and `S = D * R`, if the recurrence `S`
keeps the ratio. -/
def prep (D : List ℤ) (p l M : ℕ) (k : List ℤ → ℕ → ℕ → Bool) : Bool :=
  match D with
  | Int.ofNat 1 :: d =>
    forceL (mkR d p M) fun R => forceL (mulL (Int.ofNat 1 :: d) R) fun S =>
      Nat.ble 1 R.length && closing l S &&
        force R.length fun lR => force S.length fun lS => k d lR lS
  | _ => false

theorem prep_sound {D : List ℤ} {p l M : ℕ} {k : List ℤ → ℕ → ℕ → Bool}
    (h : prep D p l M k = true) : constantCoeff (P D) = 1 ∧ ∃ d lR lS, k d lR lS = true ∧
      ∀ (num : List ℤ) (N : ℕ) (k' : List ℕ → Bool), cert d num lR lS l N k' = true →
        ∃ f, P D * f = P num ∧ Nonneg f ∧
          ∃ s, Hist f N s ∧ k' s = true ∧ (allPos s = true → Pos f) := by
  unfold prep at h
  split at h
  · next d =>
    simp only [forceL_eq, force_eq, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have c1 : constantCoeff (P (Int.ofNat 1 :: d)) = 1 := by simp [P_cons]
    refine ⟨c1, d, _, _, h3, fun num N k' hc => ?_⟩
    have hf : P (Int.ofNat 1 :: d) * ((P (Int.ofNat 1 :: d))⁻¹ * P num) = P num := by
      rw [← mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [c1]; exact one_ne_zero), one_mul]
    exact ⟨_, hf, cert_sound (d := d) hf
      (List.length_pos_iff.1 (Nat.le_of_ble_eq_true h1)) (P_mulL _ _) h2 k' hc⟩
  · exact absurd h (by simp)

/-- The first `L` coefficients from the list that ends with the first. -/
def low (L : ℕ) (s : List ℕ) : List ℤ := (s.reverse.take L).map Int.ofNat

theorem low_le {f : ℚ⟦X⟧} (hf : Nonneg f) {N : ℕ} {s : List ℕ} (hs : Hist f N s) (L n : ℕ) :
    coeff n (P (low L s)) ≤ coeff n f := by
  rw [coeff_P]
  by_cases h : n < L ∧ n < N
  · have h1 : n < s.reverse.length := by simpa [hs.1] using h.2
    have e : (low L s).getD n 0 = (s.getD (N - 1 - n) 0 : ℕ) := by
      have h2 : N - 1 - n < s.length := by rw [hs.1]; omega
      have h3 : n < (low L s).length := by simp [low, hs.1, h.1, h.2]
      rw [List.getD_eq_getElem _ _ h3, List.getD_eq_getElem _ _ h2]
      simp [low, hs.1]
    have := hs.2 (N - 1 - n) (by omega)
    rw [show N - 1 - (N - 1 - n) = n by omega] at this
    rw [e, ← this, ent]; simp
  · rw [List.getD_eq_default]
    · simpa using hf n
    · simp only [low, List.length_map, List.length_take, List.length_reverse, hs.1]; omega

/-- Divide `Zp` and `ξ` by the power of `t` contained in `Zp`. -/
def strip : List ℤ → List ℤ → ℕ → (List ℤ → List ℤ → ℕ → Bool) → Bool
  | Int.ofNat 0 :: z, Int.ofNat 0 :: x, e + 1, k => strip z x e k
  | Int.ofNat 0 :: z, [], e + 1, k => strip z [] e k
  | z, x, e, k => k z x e

theorem strip_sound (z x : List ℤ) (e : ℕ) (k : List ℤ → List ℤ → ℕ → Bool)
    (h : strip z x e k = true) : ∃ q x' i e', P z = X ^ i * P q ∧ P x = X ^ i * P x' ∧ e = i + e' ∧
      k q x' e' = true := by
  induction z, x, e, k using strip.induct with
  | case1 z x e k ih =>
    obtain ⟨q, x', i, e', h1, h2, h3, h4⟩ := ih h
    refine ⟨q, x', i + 1, e', ?_, ?_, by omega, h4⟩
    · change P (0 :: z) = _; rw [P_zero_cons, h1, pow_succ]; ring
    · change P (0 :: x) = _; rw [P_zero_cons, h2, pow_succ]; ring
  | case2 z e k ih =>
    obtain ⟨q, x', i, e', h1, h2, h3, h4⟩ := ih h
    refine ⟨q, x', i + 1, e', ?_, ?_, by omega, h4⟩
    · change P (0 :: z) = _; rw [P_zero_cons, h1, pow_succ]; ring
    · rw [P_nil] at h2 ⊢; rw [pow_succ, mul_right_comm, ← h2, zero_mul]
  | case3 z x e k h1 h2 =>
    rw [strip] at h
    · exact ⟨z, x, 0, e, by simp, by simp, by simp, h⟩
    · exact h1
    · exact h2

/-! ### The check -/

/-- The auxiliary polynomials `m`. -/
def ms : List (List ℤ) :=
  [[1], [1, 0, -1, -1], [1, -1, -1], [1, -1, -1, 1, -2], [1, 0, -2, -2], [1, -2, 1, 0, -2],
    [1, -1, 0, -2, -2], [1, -1, -1, -1], [1, 0, -1, -2], [1, -1, -1, 0, -2],
    [1, 0, -2, -2, -2], [1, -1, -1, -1, -1], [1, 0, -2, -1], [1, -1, 0, -1]]

/-- The `i`-th digit in base 1000. -/
def dig (t i : ℕ) : ℕ := t / 1000 ^ i % 1000

/-- The check of the series `1 / (q m)` and `(x m + t^e u) / (q m)`. -/
def check2 (q x m : List ℤ) (e t : ℕ) (u : List ℤ) : Bool :=
  forceL (trim (mulL q m)) fun D =>
  forceL (trim (addL (mulL x m) (shiftL e u))) fun num =>
  prep D (dig t 6) (dig t 7) (dig t 8) fun d lR lS =>
    cert d [1] lR lS (dig t 7) (dig t 9) (fun _ => true) &&
      cert d num lR lS (dig t 7) (dig t 9) allPos

/-- The check of the series `U = W m / Z`; for one pair of words the fraction is given in lowest
terms. -/
def check1 (Z' W q x : List ℤ) (e t : ℕ) : Bool :=
  forceL (ms.getD (dig t 0) []) fun m =>
  forceL (trim (mulL W m)) fun num =>
  match dig t 10 with
  | 0 => prep Z' (dig t 2) (dig t 3) (dig t 4) fun d lR lS =>
      cert d num lR lS (dig t 3) (dig t 5) fun s => check2 q x m e t (low (dig t 1) s)
  | _ => (trim (addL (mulL [1, -1, 0, -1] num) (negL (mulL [1, 0, 0, 0, -1] Z')))).isEmpty &&
    prep [1, -1, 0, -1] (dig t 2) (dig t 3) (dig t 4) fun d lR lS =>
      cert d [1, 0, 0, 0, -1] lR lS (dig t 3) (dig t 5) fun s =>
        check2 q x m e t (low (dig t 1) s)

/-- The check for given overlap polynomials and certificate `t`. -/
def check (k : ℕ) (a b c d : List ℤ) (t : ℕ) : Bool :=
  forceL (addL a (addL (mulL a b) (negL (mulL c d)))) fun xi' =>
  forceL (addL [1] (addL a (addL b (negL (addL c d))))) fun E' =>
  forceL (trim (mulL E' (addL [1] (addL b (negL a))))) fun W =>
  forceL (trim (addL (mulL [1, -2] (addL [1] (addL b xi'))) (shiftL k (addL [1] E')))) fun Z' =>
  forceL (trim (addL (mulL [1, -2] xi') (shiftL k E'))) fun Zp' =>
  strip Zp' (trim xi') k fun q x e => check1 Z' W q x e t

theorem check2_sound {q x m u : List ℤ} {e t : ℕ} (h : check2 q x m e t u = true) :
    ∃ I y, P q * P m * I = 1 ∧ Nonneg I ∧ P q * P m * y = P x * P m + X ^ e * P u ∧ Pos y := by
  simp only [check2, forceL_eq] at h
  obtain ⟨-, d, lR, lS, h1, h2⟩ := prep_sound h
  rw [Bool.and_eq_true] at h1
  obtain ⟨I, hI, hIn, -⟩ := h2 _ _ _ h1.1
  obtain ⟨y, hy, -, s, -, hs, hyp⟩ := h2 _ _ _ h1.2
  rw [P_trim, P_mulL] at hI hy
  rw [P_one] at hI
  rw [P_trim, P_addL, P_mulL, P_shiftL] at hy
  exact ⟨I, y, hI, hIn, hy, hyp hs⟩

theorem check1_sound {Z' W q x : List ℤ} {e t : ℕ} (h : check1 Z' W q x e t = true) :
    ∃ m U u I y : ℚ⟦X⟧, P Z' * U = P W * m ∧ Nonneg U ∧ (∀ n, coeff n u ≤ coeff n U) ∧
      P q * m * I = 1 ∧ Nonneg I ∧ P q * m * y = P x * m + X ^ e * u ∧ Pos y := by
  simp only [check1, forceL_eq] at h
  set m := ms.getD (dig t 0) []
  split at h
  · obtain ⟨-, d, lR, lS, h1, h2⟩ := prep_sound h
    obtain ⟨U, hU, hUn, s, hs, h3, -⟩ := h2 _ _ _ h1
    obtain ⟨I, y, a1, a2, a3, a4⟩ := check2_sound h3
    rw [P_trim, P_mulL] at hU
    exact ⟨P m, U, _, I, y, hU, hUn, low_le hUn hs _, a1, a2, a3, a4⟩
  · rw [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨h0, h⟩ := h
    obtain ⟨hc, d, lR, lS, h1, h2⟩ := prep_sound h
    obtain ⟨U, hU, hUn, s, hs, h3, -⟩ := h2 _ _ _ h1
    obtain ⟨I, y, a1, a2, a3, a4⟩ := check2_sound h3
    have h0 := congrArg P h0
    rw [P_trim, P_addL, P_negL, P_mulL, P_mulL, P_trim, P_mulL, P_nil, ← hU] at h0
    refine ⟨P m, U, _, I, y, ?_, hUn, low_le hUn hs _, a1, a2, a3, a4⟩
    have hne : P [1, -1, 0, -1] ≠ 0 := fun h => by rw [h] at hc; simp at hc
    refine mul_left_cancel₀ hne ?_
    linear_combination -h0

theorem check_sound {A B : List Bool} {a b c d : List ℤ} {t : ℕ} {Y g : ℚ⟦X⟧}
    (hg0 : constantCoeff g = 1)
    (hcore : Zp A B * Y = xi A B + w A * E A B * kap A B * g) (hZg : Nonneg (Z A B * g))
    (ha : C A A = P a) (hb : C B B = P b)
    (hcd : (C A B = P c ∧ C B A = P d) ∨ (C A B = P d ∧ C B A = P c))
    (hk : 0 < A.length) (h : check A.length a b c d t = true) : Pos Y := by
  simp only [check, forceL_eq] at h
  obtain ⟨q, x, i, e, h1, h2, h3, h4⟩ := strip_sound _ _ _ _ h
  obtain ⟨m, U, u, I, y, b1, b2, b3, b4, b5, b6, b7⟩ := check1_sound h4
  have p2 : P [1, -2] = s := by
    have : PowerSeries.C (2 : ℚ) = 2 := map_ofNat _ 2
    simp [P_cons, s, this]; ring
  have hmul : C A B * C B A = P c * P d := by
    rcases hcd with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · rw [h, h']; ring
  have hadd : C A B + C B A = P c + P d := by
    rcases hcd with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · rw [h, h']; ring
  simp only [P_trim, P_addL, P_mulL, P_negL, P_shiftL, P_one, p2] at h1 h2 b1
  have hxi : xi A B = P a + (P a * P b + -(P c * P d)) := by
    rw [xi, hmul, ha, hb]; ring
  have hE : E A B = 1 + (P a + (P b + -(P c + P d))) := by
    rw [E, ← hadd, ha, hb]; ring
  have hkap : kap A B = 1 + (P b + -P a) := by rw [kap, ha, hb]; ring
  rw [← hE] at h1 b1
  rw [← hxi] at h1 h2 b1
  rw [← hkap] at b1
  have hZ : Z A B = s * (1 + (P b + xi A B)) + X ^ A.length * (1 + E A B) := by
    rw [Z, w, xi, ha, hb]; ring
  rw [← hZ] at b1
  have c0 : ∀ U V, constantCoeff (C U V) = 0 := by
    intro U V
    rw [← coeff_zero_eq_constantCoeff_apply, C, coeff_mk, ov]; simp [Overlap]
  have hZ0 : constantCoeff (Z A B) = 1 := by
    simp [Z, w, s, c0, hk.ne']
  refine main_abs (W := E A B * kap A B) (k := A.length) (i := i) (e := e)
    (by rw [hcore, w]; ring) hZg hZ0 hg0 h3 ?_ h2 b1 b2 b3 b4 b5 b6 b7
  rw [Zp, w, h1]

end

end Connected.AliceBob.Short
