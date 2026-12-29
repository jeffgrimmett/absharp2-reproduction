import Connected.AliceBob.Defs

/-!
# Circular strings

For a finite set `D` of words of length `k`, let `G D` be the adjacency matrix on binary words of
length `k` for a shift followed by the appending of a letter, where steps into `D` are forbidden. We
show that the logarithmic derivative of `det (1 - t G D)` counts circular strings that avoid `D`
(`logDeriv_det`), and that the determinant is `s` times a small determinant of return series
(`det_deleted`). For `D = {A, B}` this gives `Z`.
-/

namespace Connected.AliceBob

open PowerSeries Matrix

namespace Trace

/-! ### Jacobi's formula and the logarithmic derivative of `det (1 - t A)` -/

section Jacobi
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma derivation_prod {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [DecidableEq ι]
    (d : Derivation R S S) (T : Finset ι) (f : ι → S) :
    d (∏ i ∈ T, f i) = ∑ i ∈ T, ∏ l ∈ T, if l = i then d (f l) else f l := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, Finset.prod_insert ha,
      ite_eq_left rfl]
    have h1 : ∏ l ∈ T, (if l = a then d (f l) else f l) = ∏ l ∈ T, f l :=
      Finset.prod_congr rfl fun l hl => ite_eq_right (fun h => ha (by rw [← h]; exact hl))
    have h2 : ∑ i ∈ T, ∏ l ∈ insert a T, (if l = i then d (f l) else f l)
        = ∑ i ∈ T, f a * ∏ l ∈ T, (if l = i then d (f l) else f l) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.prod_insert ha, ite_eq_right fun h => ha (by rw [h]; exact hi)]
    rw [h1, h2, ← Finset.mul_sum, smul_eq_mul, smul_eq_mul]
    ring

/-- Jacobi's formula for a derivation. -/
lemma derivation_det {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (d : Derivation R S S) (M : Matrix n n S) :
    d M.det = (M.adjugate * M.map d).trace := by
  have h : ∀ i, (M.adjugate * M.map d) i i = (M.updateCol i fun l => d (M l i)).det := by
    intro i
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [Matrix.trace, Matrix.diag, h, det_apply]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum]
  have : d (∏ i, M (σ i) i) = ∑ i, ∏ l, (M.updateCol i fun l => d (M l i)) (σ l) l := by
    rw [derivation_prod]
    refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun l _ => ?_
    rw [updateCol_apply]
    split_ifs with h
    · rw [h]
    · rfl
  rw [← this, Units.smul_def, Units.smul_def, map_zsmul]

/-- `1 - t A`. -/
noncomputable def pen (A : Matrix n n ℚ) : Matrix n n ℚ⟦X⟧ :=
  1 - (X : ℚ⟦X⟧) • A.map PowerSeries.C

/-- The sum of `t ^ m A ^ m`. -/
noncomputable def geo (A : Matrix n n ℚ) : Matrix n n ℚ⟦X⟧ :=
  fun i j => PowerSeries.mk fun m => (A ^ m) i j

lemma geo_mul (A : Matrix n n ℚ) : geo A * ((X : ℚ⟦X⟧) • A.map PowerSeries.C) = geo A - 1 := by
  ext i j m
  simp only [Matrix.mul_apply, geo, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, Matrix.sub_apply,
    map_sub, coeff_mk]
  cases m with
  | zero =>
    have : ∀ l, coeff 0 (PowerSeries.mk (fun m => (A ^ m) i l) * (X * PowerSeries.C (A l j)))
        = 0 := by intro l; simp
    simp only [this, Finset.sum_const_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m =>
    have h1 : coeff (m + 1) ((1 : Matrix n n ℚ⟦X⟧) i j) = 0 := by
      rw [Matrix.one_apply]; split_ifs <;> simp [coeff_one]
    rw [h1, sub_zero, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show PowerSeries.mk (fun m => (A ^ m) i l) * (X * PowerSeries.C (A l j))
      = (PowerSeries.mk (fun m => (A ^ m) i l) * PowerSeries.C (A l j)) * X by ring,
      coeff_succ_mul_X, coeff_mul_C, coeff_mk]

lemma geo_mul_pen (A : Matrix n n ℚ) : geo A * pen A = 1 := by
  rw [pen, mul_sub, geo_mul, mul_one, sub_sub_cancel]

lemma pen_mul_geo (A : Matrix n n ℚ) : pen A * geo A = 1 :=
  mul_eq_one_comm.mp (geo_mul_pen A)

lemma constantCoeff_det_pen (A : Matrix n n ℚ) : constantCoeff (pen A).det = 1 := by
  rw [RingHom.map_det]
  have : (constantCoeff (R := ℚ)).mapMatrix (pen A) = 1 := by
    ext i j
    simp only [pen, RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero, Matrix.one_apply]
    split_ifs <;> simp
  rw [this, det_one]

/-- The logarithmic derivative of `det (1 - t A)`. -/
lemma logDeriv_det_pen (A : Matrix n n ℚ) :
    X * PowerSeries.derivative (pen A).det =
      - ((pen A).det * PowerSeries.mk fun m => if m = 0 then 0 else (A ^ m).trace) := by
  have hadj : (pen A).adjugate = (pen A).det • geo A := by
    calc (pen A).adjugate = (pen A).adjugate * (pen A * geo A) := by rw [pen_mul_geo, mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, smul_mul, one_mul]
  have hd : (pen A).map (PowerSeries.derivative (R := ℚ)) = - A.map PowerSeries.C := by
    ext1 i j
    simp only [pen, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
      Derivation.leibniz, derivative_C, derivative_X, Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> simp
  have ht : (geo A - 1).trace = PowerSeries.mk fun m => if m = 0 then 0 else (A ^ m).trace := by
    ext m
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, map_sum, map_sub, geo, coeff_mk,
      Matrix.one_apply_eq, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  rw [derivation_det, hadj, hd, ← ht, ← geo_mul]
  simp only [smul_mul, mul_neg, trace_smul, trace_neg, Matrix.mul_smul, smul_eq_mul]
  ring

end Jacobi

/-! ### The equation `t f' = L f` -/

section ODE

lemma coeff_X_mul_derivative (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * PowerSeries.derivative f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- The equation in coefficients. -/
lemma ode_coeff {f L : ℚ⟦X⟧} (h : X * PowerSeries.derivative f = L * f)
    (hL : constantCoeff L = 0) (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f
      = ∑ i ∈ Finset.range (n + 1), coeff (i + 1) L * coeff (n - i) f := by
  rw [← coeff_X_mul_derivative, h, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i L * coeff j f,
    Finset.sum_range_succ', coeff_zero_eq_constantCoeff_apply, hL, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.succ_sub_succ]

lemma ode_unique {f g L : ℚ⟦X⟧} (hf : X * PowerSeries.derivative f = L * f)
    (hg : X * PowerSeries.derivative g = L * g) (hL : constantCoeff L = 0)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa using h0
    | succ n =>
      have h1 := ode_coeff hf hL n
      have h2 := ode_coeff hg hL n
      have h3 : ∑ i ∈ Finset.range (n + 1), coeff (i + 1) L * coeff (n - i) f
          = ∑ i ∈ Finset.range (n + 1), coeff (i + 1) L * coeff (n - i) g :=
        Finset.sum_congr rfl fun i _ => by rw [ih (n - i) (by omega)]
      rw [h3, ← h2] at h1
      exact mul_left_cancel₀ (by positivity) h1

end ODE

end Trace

/-- The exponential of a series with non-negative coefficients is non-negative. -/
theorem exp_nonneg {f L : ℚ⟦X⟧} (h : X * PowerSeries.derivative f = L * f)
    (hL0 : constantCoeff L = 0) (hL : Nonneg L) (h0 : constantCoeff f = 1) : Nonneg f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [h0]
    | succ n =>
      have h1 := Trace.ode_coeff h hL0 n
      have h2 : 0 ≤ ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f := by
        rw [h1]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hL _) (ih _ (by omega))
      exact nonneg_of_mul_nonneg_right h2 (by positivity)

/-- If moreover the linear coefficient is positive, then the exponential is strictly positive in
every degree. -/
theorem exp_pos {f L : ℚ⟦X⟧} (h : X * PowerSeries.derivative f = L * f)
    (hL0 : constantCoeff L = 0) (hL : Nonneg L) (hL1 : 0 < coeff 1 L)
    (h0 : constantCoeff f = 1) : Pos f := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h1 := Trace.ode_coeff h hL0 n
    have h2 : 0 < ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f := by
      rw [h1]
      refine Finset.sum_pos' (fun i _ => mul_nonneg (hL _) (exp_nonneg h hL0 hL h0 _))
        ⟨0, by simp, ?_⟩
      simpa using mul_pos hL1 ih
    exact pos_of_mul_pos_right h2 (by positivity)

/-- The logarithmic derivative of an inverse. -/
theorem ode_inv {f L : ℚ⟦X⟧} (h : X * PowerSeries.derivative f = -(f * L))
    (h0 : constantCoeff f = 1) : X * PowerSeries.derivative f⁻¹ = L * f⁻¹ := by
  have hf : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f (by rw [h0]; exact one_ne_zero)
  rw [derivative_inv']
  linear_combination (-(f⁻¹) ^ 2) * h + L * f⁻¹ * hf

namespace Trace

/-! ### Strings -/

lemma mem_strings {n : ℕ} {x : List Bool} : x ∈ strings n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [strings]
  | succ n ih =>
    simp only [strings, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [hy]
    · intro hx
      have hne : x ≠ [] := by rintro rfl; simp at hx
      have h := List.dropLast_append_getLast hne
      cases hb : x.getLast hne
      · exact Or.inl ⟨x.dropLast, by simp [hx], by rw [← hb, h]⟩
      · exact Or.inr ⟨x.dropLast, by simp [hx], by rw [← hb, h]⟩

lemma sum_strings_succ (n : ℕ) (f : List Bool → ℚ) :
    ∑ x ∈ strings (n + 1), f x = ∑ x ∈ strings n, ∑ b : Bool, f (x ++ [b]) := by
  rw [strings, Finset.sum_union, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_bool, add_comm]
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨y, _, rfl⟩ := hx
    obtain ⟨z, _, hz⟩ := hy
    have := List.append_inj_right' hz rfl
    simp at this

lemma card_strings (n : ℕ) : (strings n).card = 2 ^ n := by
  have h : ((strings n).card : ℚ) = 2 ^ n := by
    rw [Finset.cast_card]
    induction n with
    | zero => simp [strings]
    | succ n ih =>
      rw [sum_strings_succ]
      simp only [Fintype.sum_bool, Finset.sum_add_distrib, ih]
      ring
  exact_mod_cast h

/-! ### The matrix -/

/-- The words of length `k`. -/
abbrev St (k : ℕ) := {l : List Bool // l.length = k}

instance (k : ℕ) : Fintype (St k) := inferInstanceAs (Fintype (List.Vector Bool k))

variable {k : ℕ}

/-- A shift, followed by the appending of `b`. -/
def step (U : St k) (b : Bool) : St k := ⟨(U.1 ++ [b]).drop 1, by simp [U.2]⟩

/-- The adjacency matrix, where steps into `D` are forbidden. -/
def G (k : ℕ) (D : Finset (List Bool)) : Matrix (St k) (St k) ℚ :=
  fun U V => ∑ b : Bool, if V = step U b ∧ V.1 ∉ D then 1 else 0

lemma G_pow (D : Finset (List Bool)) (m : ℕ) (U V : St k) :
    (G k D ^ m) U V = ∑ x ∈ strings m, if (U.1 ++ x).drop m = V.1 ∧
      ∀ i < m, ((U.1 ++ x).drop (i + 1)).take k ∉ D then 1 else 0 := by
  induction m generalizing V with
  | zero =>
    rw [strings, Finset.sum_singleton]
    simp [Matrix.one_apply, Subtype.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, sum_strings_succ]
    simp only [ih, G, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hx := mem_strings.mp hx
    have hU := U.2
    have hW : ((U.1 ++ x).drop m).length = k := by simp [hx, hU]
    rw [Finset.sum_eq_single (⟨_, hW⟩ : St k)]
    · have e1 : (U.1 ++ (x ++ [b])).drop (m + 1) = ((U.1 ++ x).drop m ++ [b]).drop 1 := by
        rw [← List.append_assoc, ← List.drop_drop,
          List.drop_append_of_le_length (l₁ := U.1 ++ x) (by simp [hx])]
      have e2 : ∀ i < m, ((U.1 ++ (x ++ [b])).drop (i + 1)).take k
          = ((U.1 ++ x).drop (i + 1)).take k := by
        intro i hi
        rw [← List.append_assoc, List.drop_append_of_le_length (by simp [hx]; omega),
          List.take_append_of_le_length (by simp [hx, hU]; omega)]
      have e3 : ((U.1 ++ (x ++ [b])).drop (m + 1)).take k = (U.1 ++ (x ++ [b])).drop (m + 1) :=
        List.take_of_length_le (by simp [hx, hU])
      simp only [true_and, step, Subtype.ext_iff, ← ite_and, mul_ite, mul_one, mul_zero]
      refine if_congr ?_ rfl rfl
      rw [← e1]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1.symm, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [e2 i hi]; exact h3 i hi
        · rw [e3, ← h1]; exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1.symm, ?_⟩, fun i hi => ?_⟩
        · rw [← h1, ← e3]; exact h2 m (by omega)
        · rw [← e2 i hi]; exact h2 i (by omega)
    · intro W _ hW'
      rw [ite_eq_right, zero_mul]
      rintro ⟨h, -⟩
      exact hW' (Subtype.ext h.symm)
    · simp

/-! ### Closed walks and circular strings -/

/-- The periodic repetition of `x`, read from `k` places before the origin. -/
def per (x : List Bool) (k : ℕ) : List Bool :=
  (List.range (k + x.length)).map fun p => x.getD ((p + k * (x.length - 1)) % x.length) false

lemma length_per (x : List Bool) (k : ℕ) : (per x k).length = k + x.length := by simp [per]

lemma mod_aux {m k q : ℕ} (hm : 0 < m) : (k + q + k * (m - 1)) % m = q % m := by
  obtain ⟨m, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [show k + q + k * (m + 1 - 1) = q + (m + 1) * k by simp; ring, Nat.add_mul_mod_self_left]

lemma eq_per {x U : List Bool} (hU : U.length = k) (hm : 0 < x.length)
    (h : (U ++ x).drop x.length = U) : U ++ x = per x k := by
  have key : ∀ q p, p + q = k + x.length → 0 < q →
      (U ++ x).getD p false = x.getD ((p + k * (x.length - 1)) % x.length) false := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro p hp hq
      by_cases hpk : k ≤ p
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpk
        rw [mod_aux hm, Nat.mod_eq_of_lt (by omega),
          List.getD_append_right _ _ _ _ (by omega), hU, Nat.add_sub_cancel_left]
      · have h1 : (U ++ x).getD p false = U.getD p false :=
          List.getD_append _ _ _ _ (by omega)
        have h2 : U.getD p false = (U ++ x).getD (x.length + p) false := by
          conv_lhs => rw [← h]
          simp [List.getD_eq_getElem?_getD]
        rw [h1, h2, ih (q - x.length) (by omega) (x.length + p) (by omega) (by omega),
          add_assoc, Nat.add_mod_left]
  apply List.ext_getElem (by simp [per, hU])
  intro p h1 h2
  have := key (k + x.length - p) p (by simp [hU] at h1; omega) (by simp [hU] at h1; omega)
  rw [List.getD_eq_getElem _ _ h1] at this
  rw [this]
  simp [per]

lemma per_split (x : List Bool) (k : ℕ) (hm : 0 < x.length) :
    (per x k).take k ++ x = per x k := by
  conv_rhs => rw [← List.take_append_drop k (per x k)]
  congr 1
  apply List.ext_getElem (by simp [length_per])
  intro p h1 h2
  simp only [per, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [mod_aux hm, Nat.mod_eq_of_lt h1, List.getD_eq_getElem _ _ h1]

lemma per_drop (x : List Bool) (k : ℕ) :
    (per x k).drop x.length = (per x k).take k := by
  apply List.ext_getElem (by simp [length_per])
  intro p h1 h2
  simp only [per, List.getElem_drop, List.getElem_map, List.getElem_range, List.getElem_take]
  rw [add_assoc, Nat.add_mod_left]

lemma per_window (x : List Bool) (k i : ℕ) (hi : i < x.length) :
    ((per x k).drop (i + 1)).take k = cyc x ((i + 1 + k * (x.length - 1)) % x.length) k := by
  apply List.ext_getElem (by simp [length_per, cyc]; omega)
  intro p h1 h2
  simp only [per, cyc, List.getElem_drop, List.getElem_map, List.getElem_range, List.getElem_take]
  rw [Nat.mod_add_mod]
  congr 2
  ring

lemma window_iff (x : List Bool) (k : ℕ) (hm : 0 < x.length) (D : Finset (List Bool)) :
    (∀ i < x.length, ((per x k).drop (i + 1)).take k ∉ D) ↔ ∀ i < x.length, cyc x i k ∉ D := by
  constructor
  · intro h i hi
    have h1 := h ((i + k + (x.length - 1)) % x.length) (Nat.mod_lt _ hm)
    rw [per_window x k _ (Nat.mod_lt _ hm)] at h1
    have h2 : ((i + k + (x.length - 1)) % x.length + 1 + k * (x.length - 1)) % x.length = i := by
      rw [add_assoc, Nat.mod_add_mod]
      obtain ⟨m, hm'⟩ : ∃ r, x.length = r + 1 := ⟨x.length - 1, by omega⟩
      rw [hm'] at hi ⊢
      rw [show i + k + (m + 1 - 1) + (1 + k * (m + 1 - 1)) = i + (m + 1) * (k + 1) by
        simp; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    rwa [h2] at h1
  · intro h i hi
    rw [per_window x k i hi]
    exact h _ (Nat.mod_lt _ hm)

/-- The closed walks of length `m` are the circular strings that avoid `D`. -/
theorem trace_G_pow (D : Finset (List Bool)) {m : ℕ} (hm : 0 < m) :
    (G k D ^ m).trace = (((strings m).filter fun x => ∀ i < m, cyc x i k ∉ D).card : ℚ) := by
  simp only [Matrix.trace, Matrix.diag, G_pow]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx := mem_strings.mp hx
  subst hx
  rw [Finset.sum_eq_single (⟨(per x k).take k, by simp [length_per]⟩ : St k)]
  · simp only [per_split x k hm, per_drop, true_and, window_iff x k hm D]
    split_ifs <;> simp
  · intro U _ hU
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    apply hU
    apply Subtype.ext
    have := eq_per U.2 hm h
    simp only [← this]
    rw [List.take_append_of_le_length U.2.ge, List.take_of_length_le U.2.le]
  · simp

/-- The logarithmic derivative of `det (1 - t G D)`. -/
theorem logDeriv_det (k : ℕ) (D : Finset (List Bool)) :
    X * PowerSeries.derivative (pen (G k D)).det =
      - ((pen (G k D)).det * PowerSeries.mk fun m => if m = 0 then 0 else
        (((strings m).filter fun x => ∀ i < m, cyc x i k ∉ D).card : ℚ)) := by
  rw [logDeriv_det_pen]
  congr 3
  ext m
  split_ifs with h
  · rfl
  · exact trace_G_pow D (Nat.pos_of_ne_zero h)

/-- With no deletion the determinant is `1 - 2t`. -/
theorem det_empty (k : ℕ) : (pen (G k ∅)).det = s := by
  have h1 := logDeriv_det k ∅
  have h2 : X * PowerSeries.derivative s =
      - (s * PowerSeries.mk fun m => if m = 0 then 0 else (2 : ℚ) ^ m) := by
    ext m
    rw [coeff_X_mul_derivative, s, show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm, sub_mul, one_mul,
      mul_assoc, map_neg, map_sub, map_sub, coeff_C_mul, coeff_C_mul]
    rcases m with _ | _ | m
    · simp
    · simp [coeff_one, coeff_succ_X_mul]
    · simp [coeff_one, coeff_succ_X_mul, coeff_X, pow_succ]; ring
  simp only [Finset.notMem_empty, not_false_eq_true, implies_true, Finset.filter_true,
    card_strings, Nat.cast_pow, Nat.cast_ofNat] at h1
  rw [mul_comm, mul_comm (pen _).det, ← neg_mul, mul_comm] at h1
  rw [mul_comm s, ← neg_mul] at h2
  refine ode_unique h1 h2 (by simp) ?_
  rw [constantCoeff_det_pen]
  simp [s]

/-- The return series from `U` to `V`. -/
noncomputable def ret (U V : St k) : ℚ⟦X⟧ := geo (G k ∅) U V

/-- The determinant after the deletion of the words `v i`. -/
theorem det_deleted {r : ℕ} (v : Fin r → St k) (hv : Function.Injective v)
    (D : Finset (List Bool)) (hD : ∀ U : St k, U.1 ∈ D ↔ ∃ i, v i = U) :
    (pen (G k D)).det = s * (Matrix.of fun i j => ret (v i) (v j)).det := by
  let J : Matrix (St k) (Fin r) ℚ⟦X⟧ := Matrix.of fun U i => if v i = U then 1 else 0
  have hJ : J * Jᵀ = Matrix.diagonal fun U : St k => if U.1 ∈ D then (1 : ℚ⟦X⟧) else 0 := by
    ext1 U V
    simp only [Matrix.mul_apply, transpose_apply, J, Matrix.of_apply, diagonal_apply, hD]
    by_cases h : ∃ i, v i = U
    · obtain ⟨i, rfl⟩ := h
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (hv.ne hj), zero_mul]) (by simp)]
      simp
    · push Not at h
      simp [h]
  have h1 : pen (G k D) = pen (G k ∅) * (1 + (geo (G k ∅) - 1) * J * Jᵀ) := by
    have h2 : pen (G k ∅) * (geo (G k ∅) - 1) = (X : ℚ⟦X⟧) • (G k ∅).map PowerSeries.C := by
      rw [mul_sub, pen_mul_geo, mul_one, pen, sub_sub_cancel]
    rw [Matrix.mul_assoc, hJ, mul_add, mul_one, ← Matrix.mul_assoc, h2]
    ext1 U V
    simp only [pen, Matrix.sub_apply, Matrix.add_apply, mul_diagonal, Matrix.smul_apply, map_apply,
      smul_eq_mul, G]
    by_cases h : V.1 ∈ D <;> simp [h]
  rw [h1, det_mul, det_empty, det_one_add_mul_comm]
  congr 2
  ext1 i j
  have : ∀ M : Matrix (St k) (St k) ℚ⟦X⟧, (Jᵀ * (M * J)) i j = M (v i) (v j) := by
    intro M
    simp [Matrix.mul_apply, J]
  rw [Matrix.add_apply, this, Matrix.sub_apply, Matrix.of_apply, ret,
    Matrix.one_apply, Matrix.one_apply]
  simp only [hv.eq_iff]
  ring

/-! ### The return series -/

lemma G_empty_succ (m : ℕ) (U V : St k) :
    (G k ∅ ^ (m + 1)) U V = ∑ b : Bool, (G k ∅ ^ m) (step U b) V := by
  rw [pow_succ', Matrix.mul_apply]
  simp only [G, Finset.notMem_empty, not_false_eq_true, and_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

lemma G_pow_le (m : ℕ) (hm : m ≤ k) (U V : St k) :
    (G k ∅ ^ m) U V = if U.1.drop m = V.1.take (k - m) then 1 else 0 := by
  induction m generalizing U with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, List.drop_zero, Nat.sub_zero, Subtype.ext_iff]
    rw [List.take_of_length_le V.2.le]
  | succ m ih =>
    rw [G_empty_succ]
    simp only [ih (by omega), step, List.drop_drop]
    have hU := U.2
    have hV := V.2
    have e1 : ∀ b, (U.1 ++ [b]).drop (1 + m) = U.1.drop (m + 1) ++ [b] := fun b => by
      rw [add_comm, List.drop_append_of_le_length (by omega)]
    have e2 : V.1.take (k - m) = V.1.take (k - (m + 1)) ++ [V.1[k - (m + 1)]'(by omega)] := by
      rw [show k - m = k - (m + 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega)]
    simp only [e1, e2, Fintype.sum_bool]
    have e3 : ∀ b, (U.1.drop (m + 1) ++ [b] = V.1.take (k - (m + 1)) ++ [V.1[k - (m + 1)]'(by omega)])
        ↔ U.1.drop (m + 1) = V.1.take (k - (m + 1)) ∧ b = V.1[k - (m + 1)]'(by omega) := by
      intro b
      constructor
      · intro h
        have := List.append_inj' h rfl
        simpa using this
      · rintro ⟨h, rfl⟩; rw [h]
    simp only [e3]
    cases V.1[k - (m + 1)]'(by omega) <;> simp

lemma G_pow_ge (m : ℕ) (U V : St k) : (G k ∅ ^ (k + m)) U V = 2 ^ m := by
  induction m generalizing U with
  | zero =>
    have := U.2
    rw [add_zero, G_pow_le k le_rfl]; simp [this]
  | succ m ih => rw [← add_assoc, G_empty_succ]; simp [ih, pow_succ]; ring

/-- The series `w / s`. -/
noncomputable def longRet (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => if m < k then 0 else 2 ^ (m - k)

lemma s_mul_long (k : ℕ) : s * longRet k = X ^ k := by
  ext m
  rw [s, show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm, sub_mul, one_mul, mul_assoc, map_sub,
    coeff_C_mul, coeff_X_pow, longRet]
  cases m with
  | zero => rcases Nat.eq_zero_or_pos k with rfl | h
            · simp
            · simp [h, h.ne]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_mk, coeff_mk]
    rcases lt_trichotomy (m + 1) k with h | h | h
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_right h.ne]; ring
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show m + 1 - k = m - k + 1 by omega, pow_succ]; ring

theorem ret_eq (hk : 0 < k) (U V : St k) :
    ret U V = (if U = V then 1 else 0) + C U.1 V.1 + longRet k := by
  ext m
  have hU := U.2
  have hV := V.2
  simp only [ret, geo, coeff_mk, map_add, C, longRet, ov, Overlap, hU]
  have h1 : coeff m (if U = V then (1 : ℚ⟦X⟧) else 0) = if m = 0 ∧ U = V then 1 else 0 := by
    by_cases h : U = V <;> simp [h, coeff_one]
  rw [h1]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Matrix.one_apply, hk]
  · by_cases h : m < k
    · rw [G_pow_le m h.le]
      simp [hm.ne', h, Nat.one_le_iff_ne_zero]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      rw [G_pow_ge]
      simp [hk.ne']

/-- The return series satisfy the renewal equation in the last letter. -/
lemma ret_renewal (U V : St k) :
    ret U V = (if U = V then 1 else 0)
      + X * ∑ W : St k, ret U W * PowerSeries.C (G k ∅ W V) := by
  have h := congrFun (congrFun (geo_mul (G k ∅)) U) V
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply] at h
  have h2 : ret U V = (if U = V then 1 else 0) + (geo (G k ∅) U V - if U = V then 1 else 0) := by
    rw [ret]; ring
  rw [h2, ← h, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun W _ => ?_
  simp only [ret, Matrix.smul_apply, map_apply, smul_eq_mul]
  ring

/-- `Z = det (1 - t G₀)`. -/
theorem det_pair {A B : List Bool} (h : Pair A B) : (pen (G A.length {A, B})).det = Z A B := by
  have hk : 0 < A.length := by have := h.two; omega
  let v : Fin 2 → St A.length := ![⟨A, rfl⟩, ⟨B, h.len.symm⟩]
  have hv : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v, h.ne, h.ne.symm]
  rw [det_deleted v hv {A, B} (by
    intro U
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two, v, Subtype.ext_iff]
    simp [eq_comm]), det_fin_two]
  simp only [Matrix.of_apply, ret_eq hk, v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.mk.injEq, h.ne, h.ne.symm,
    ite_true, ite_false]
  have hs := s_mul_long A.length
  rw [Z, w, E]
  linear_combination (2 + C A A + C B B - C A B - C B A) * hs

end Trace

/-- `Z = det (1 - t G₀)`, so that `L_m(Z) = tr G₀^m = T_m`. -/
theorem trace_log {A B : List Bool} (h : Pair A B) :
    X * (PowerSeries.derivative (Z A B)) =
      - (Z A B * PowerSeries.mk fun m => if m = 0 then 0 else (circ A B m : ℚ)) := by
  rw [← Trace.det_pair h, Trace.logDeriv_det]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, circ]

end Connected.AliceBob
