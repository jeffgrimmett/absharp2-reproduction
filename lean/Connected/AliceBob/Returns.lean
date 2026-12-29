import Connected.AliceBob.Defs

/-!
# First returns

For words `X`, `Y` among `A`, `B` we count the strings `e` of length `m ≥ 1` for which `X ++ e` ends
with `Y` (`rt`), and those for which this is the first return to `{A, B}` (`fr`). Splitting at the
first return gives a renewal equation, and the theorem `returns` is then algebra with four equations.
-/

namespace Connected.AliceBob

open PowerSeries

namespace Returns

theorem mem_strings {n : ℕ} {x : List Bool} : x ∈ strings n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [strings]
  | succ n ih =>
    simp only [strings, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [hy]
    · intro hx
      rcases List.eq_nil_or_concat x with rfl | ⟨y, b, rfl⟩
      · simp at hx
      · have hy : y.length = n := by simpa using hx
        cases b
        · exact Or.inl ⟨y, hy, by simp⟩
        · exact Or.inr ⟨y, hy, by simp⟩

theorem card_strings (n : ℕ) : (strings n).card = 2 ^ n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
      Finset.card_image_of_injective, ih, pow_succ]
    · ring
    · intro x y h; simpa using h
    · intro x y h; simpa using h
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_image] at hx hy
      obtain ⟨y, -, rfl⟩ := hx
      obtain ⟨z, -, hz⟩ := hy
      have := List.append_inj_right' hz rfl
      simp at this

/-- `X ++ e` ends with `Y`, and `e` is not empty. -/
def Ret (X Y e : List Bool) : Prop := 1 ≤ e.length ∧ Y <:+ X ++ e

/-- `e` leads from `X` to `Y`, and no shorter non-empty prefix of `e` leads to `A` or `B`. -/
def First (A B X Y e : List Bool) : Prop :=
  Ret X Y e ∧ ∀ j, 1 ≤ j → j < e.length → ¬ A <:+ X ++ e.take j ∧ ¬ B <:+ X ++ e.take j

open Classical in
/-- The strings of length `m` that lead from `X` to `Y`. -/
noncomputable def rtS (X Y : List Bool) (m : ℕ) : Finset (List Bool) :=
  (strings m).filter (Ret X Y)

open Classical in
/-- The strings of length `m` that lead from `X` to `Y` as a first return. -/
noncomputable def frS (A B X Y : List Bool) (m : ℕ) : Finset (List Bool) :=
  (strings m).filter (First A B X Y)

theorem mem_rtS {X Y e : List Bool} {m : ℕ} : e ∈ rtS X Y m ↔ e.length = m ∧ Ret X Y e := by
  simp [rtS, mem_strings]

theorem mem_frS {A B X Y e : List Bool} {m : ℕ} :
    e ∈ frS A B X Y m ↔ e.length = m ∧ First A B X Y e := by
  simp [frS, mem_strings]

/-- What follows a visit to `W` depends only on `W`. -/
theorem suffix_after {X W Y e f : List Bool} (hWY : W.length = Y.length) (h : W <:+ X ++ e) :
    Y <:+ X ++ (e ++ f) ↔ Y <:+ W ++ f := by
  obtain ⟨P, hP⟩ := h
  rw [← List.append_assoc, ← hP, List.append_assoc]
  constructor
  · intro h
    exact List.suffix_of_suffix_length_le h (List.suffix_append _ _) (by simp; omega)
  · intro h
    exact h.trans (List.suffix_append _ _)

theorem suffix_unique {U V x : List Bool} (hl : U.length = V.length) (hU : U <:+ x)
    (hV : V <:+ x) : U = V :=
  (List.suffix_of_suffix_length_le hU hV hl.le).eq_of_length hl

/-- The strings from `X` to `Y` of length `m` whose first return is to `W`, after `l` letters. -/
noncomputable def via (A B X W Y : List Bool) (m l : ℕ) : Finset (List Bool) :=
  (frS A B X W l ×ˢ rtS W Y (m - l)).image fun p => p.1 ++ p.2

theorem card_via (A B X W Y : List Bool) (m l : ℕ) :
    (via A B X W Y m l).card = (frS A B X W l).card * (rtS W Y (m - l)).card := by
  rw [via, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_frS] at hp hq
  have := List.append_inj h (hp.1.1.trans hq.1.1.symm)
  exact Prod.ext this.1 this.2

theorem mem_via {A B X W Y e : List Bool} {m l : ℕ} (hl : l ≤ m) (hWY : W.length = Y.length) :
    e ∈ via A B X W Y m l ↔ e.length = m ∧ l < m ∧ Ret X Y e ∧ First A B X W (e.take l) := by
  simp only [via, Finset.mem_image, Finset.mem_product, mem_frS, mem_rtS, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hF⟩, hb, hR⟩, rfl⟩
    have h1 := hR.1
    refine ⟨by simp; omega, by omega, ⟨by simp; omega, ?_⟩, ?_⟩
    · exact (suffix_after hWY hF.1.2).2 hR.2
    · rwa [← ha, List.take_left]
  · rintro ⟨he, hlm, hR, hF⟩
    refine ⟨e.take l, e.drop l, ⟨⟨by simp; omega, hF⟩, by simp; omega, by simp; omega, ?_⟩,
      List.take_append_drop l e⟩
    rw [← suffix_after hWY hF.1.2, List.take_append_drop]
    exact hR.2

/-- Two first returns within the same string happen at the same time. -/
theorem first_le {A B X W W' e : List Bool} {l l' : ℕ} (hl : l ≤ e.length) (hl' : l' ≤ e.length)
    (hW : W = A ∨ W = B) (h : First A B X W (e.take l)) (h' : First A B X W' (e.take l')) :
    l' ≤ l := by
  by_contra hlt
  have h1 := h.1.1
  rw [List.length_take] at h1
  have h2 := h'.2 l (by omega) (by rw [List.length_take]; omega)
  rw [List.take_take, min_eq_left (by omega)] at h2
  rcases hW with rfl | rfl
  · exact h2.1 h.1.2
  · exact h2.2 h.1.2

theorem exists_first {A B X Y e : List Bool} (hY : Y = A ∨ Y = B) (h : Ret X Y e) :
    ∃ l ≤ e.length, ∃ W, (W = A ∨ W = B) ∧ First A B X W (e.take l) := by
  classical
  have hex : ∃ l, 1 ≤ l ∧ l ≤ e.length ∧ (A <:+ X ++ e.take l ∨ B <:+ X ++ e.take l) := by
    refine ⟨e.length, h.1, le_rfl, ?_⟩
    rw [List.take_length]
    rcases hY with rfl | rfl
    · exact Or.inl h.2
    · exact Or.inr h.2
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ j, 1 ≤ j → j < (e.take (Nat.find hex)).length →
      ¬ A <:+ X ++ (e.take (Nat.find hex)).take j ∧
        ¬ B <:+ X ++ (e.take (Nat.find hex)).take j := by
    intro j hj hjl
    have hjl' : j < Nat.find hex := by
      rw [List.length_take] at hjl; omega
    have := Nat.find_min hex hjl'
    rw [List.take_take, min_eq_left hjl'.le]
    constructor
    · intro hA; exact this ⟨hj, by omega, Or.inl hA⟩
    · intro hB; exact this ⟨hj, by omega, Or.inr hB⟩
  have hlen : 1 ≤ (e.take (Nat.find hex)).length := by rw [List.length_take]; omega
  rcases h3 with h3 | h3
  · exact ⟨_, h2, A, Or.inl rfl, ⟨hlen, h3⟩, hmin⟩
  · exact ⟨_, h2, B, Or.inr rfl, ⟨hlen, h3⟩, hmin⟩

/-- The renewal equation, by splitting at the first return. -/
theorem renewal {A B X Y : List Bool} (h : Pair A B) (hY : Y = A ∨ Y = B) (m : ℕ) :
    (rtS X Y m).card = (frS A B X Y m).card +
      ∑ l ∈ Finset.range (m + 1), ((frS A B X A l).card * (rtS A Y (m - l)).card +
        (frS A B X B l).card * (rtS B Y (m - l)).card) := by
  classical
  have hlen : ∀ W, W = A ∨ W = B → W.length = Y.length := by
    have := h.len
    rintro W (rfl | rfl) <;> rcases hY with rfl | rfl <;> simp [this]
  have hset : rtS X Y m = frS A B X Y m ∪ (Finset.range (m + 1) ×ˢ ({A, B} : Finset _)).biUnion
      fun p => via A B X p.2 Y m p.1 := by
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, Prod.exists]
    constructor
    · intro he
      obtain ⟨hem, hR⟩ := mem_rtS.1 he
      obtain ⟨l, hl, W, hW, hF⟩ := exists_first hY hR
      rcases hl.lt_or_eq with hlt | rfl
      · exact Or.inr ⟨l, W, ⟨by omega, hW⟩,
          (mem_via (by omega) (hlen W hW)).2 ⟨hem, by omega, hR, hF⟩⟩
      · rw [List.take_length] at hF
        exact Or.inl (mem_frS.2 ⟨hem, hR, hF.2⟩)
    · rintro (he | ⟨l, W, ⟨hl, hW⟩, he⟩)
      · obtain ⟨hem, hF⟩ := mem_frS.1 he
        exact mem_rtS.2 ⟨hem, hF.1⟩
      · obtain ⟨hem, -, hR, -⟩ := (mem_via (by omega) (hlen W hW)).1 he
        exact mem_rtS.2 ⟨hem, hR⟩
  rw [hset, Finset.card_union_of_disjoint, Finset.card_biUnion, Finset.sum_product]
  · simp only [card_via, Finset.sum_pair h.ne]
  · rintro ⟨l, W⟩ hp ⟨l', W'⟩ hq hne
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton] at hp hq
    change Disjoint (via A B X W Y m l) (via A B X W' Y m l')
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨hem, hlm, -, hF⟩ := (mem_via (by omega) (hlen W hp.2)).1 he
    obtain ⟨-, hlm', -, hF'⟩ := (mem_via (by omega) (hlen W' hq.2)).1 he'
    have h1 := first_le (by omega) (by omega) hp.2 hF hF'
    have h2 := first_le (by omega) (by omega) hq.2 hF' hF
    obtain rfl : l = l' := by omega
    exact hne (by rw [suffix_unique ((hlen W hp.2).trans (hlen W' hq.2).symm) hF.1.2 hF'.1.2])
  · rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Prod.exists] at he'
    obtain ⟨l, W, ⟨hl, hW⟩, he'⟩ := he'
    obtain ⟨hem, hF⟩ := mem_frS.1 he
    obtain ⟨-, hlm, -, hF'⟩ := (mem_via (by omega) (hlen W hW)).1 he'
    have hF2 : First A B X Y (e.take m) := by rwa [← hem, List.take_length]
    have := first_le (by omega) (by omega) hW hF' hF2
    omega

/-- The number of strings that lead from `X` to `Y`: an overlap, or anything followed by `Y`. -/
theorem card_rtS {X Y : List Bool} (hXY : X.length = Y.length) (hX : 1 ≤ X.length) (m : ℕ) :
    ((rtS X Y m).card : ℚ) = ov X Y m + if X.length ≤ m then 2 ^ (m - X.length) else 0 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : rtS X Y 0 = ∅ := by
      ext e; simp only [mem_rtS, Ret, Finset.notMem_empty, iff_false]; omega
    rw [this, ite_eq_right (by omega)]
    simp [ov, Overlap]
  rcases le_or_gt X.length m with hk | hk
  · have hS : rtS X Y m = (strings (m - X.length)).image (· ++ Y) := by
      ext e
      simp only [mem_rtS, Ret, Finset.mem_image, mem_strings]
      constructor
      · rintro ⟨he, -, h⟩
        obtain ⟨P, rfl⟩ := List.suffix_of_suffix_length_le h (List.suffix_append X e) (by omega)
        exact ⟨P, by simp at he; omega, rfl⟩
      · rintro ⟨P, hP, rfl⟩
        refine ⟨by simp; omega, by simp; omega, ?_⟩
        rw [← List.append_assoc]
        exact List.suffix_append _ _
    have hov : ov X Y m = 0 := ite_eq_right fun h => by have := h.2.1; omega
    rw [hS, Finset.card_image_of_injective _ (List.append_left_injective Y), card_strings, hov,
      ite_eq_left hk]
    simp
  · have key : ∀ e : List Bool, e.length = m →
        (Y <:+ X ++ e ↔ X.drop m = Y.take (X.length - m) ∧ e = Y.drop (X.length - m)) := by
      intro e he
      rw [List.suffix_iff_eq_drop, List.length_append, he,
        show X.length + m - Y.length = m by omega, List.drop_append_of_le_length hk.le]
      constructor
      · intro h
        have hl : (X.drop m).length = X.length - m := by simp
        rw [h, ← hl]
        simp
      · rintro ⟨h1, h2⟩
        rw [h1, h2, List.take_append_drop]
    rw [ite_eq_right (by omega), add_zero]
    by_cases ho : X.drop m = Y.take (X.length - m)
    · have hS : rtS X Y m = {Y.drop (X.length - m)} := by
        ext e
        simp only [mem_rtS, Ret, Finset.mem_singleton]
        constructor
        · rintro ⟨he, -, h⟩
          exact ((key e he).1 h).2
        · intro h
          have he : e.length = m := by rw [h]; simp; omega
          exact ⟨he, by omega, (key e he).2 ⟨ho, h⟩⟩
      rw [hS, ov, ite_eq_left ⟨hm, hk, ho⟩]
      simp
    · have hS : rtS X Y m = ∅ := by
        ext e
        simp only [mem_rtS, Ret, Finset.notMem_empty, iff_false]
        rintro ⟨he, -, h⟩
        exact ho ((key e he).1 h).1
      rw [hS, ov, ite_eq_right fun h => ho h.2.2]
      simp

/-- The series of first returns. -/
noncomputable def fr (A B X Y : List Bool) : ℚ⟦X⟧ := PowerSeries.mk fun m => ((frS A B X Y m).card : ℚ)

/-- The series of all returns. -/
noncomputable def rt (X Y : List Bool) : ℚ⟦X⟧ := PowerSeries.mk fun m => ((rtS X Y m).card : ℚ)

/-- The series `w / s`. -/
noncomputable def u (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => if k ≤ m then 2 ^ (m - k) else 0

theorem s_mul_u (k : ℕ) : s * u k = X ^ k := by
  ext n
  rw [s, sub_mul, one_mul, mul_assoc, map_sub, ← map_ofNat (PowerSeries.C (R := ℚ)) 2,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, u, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, u, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rcases lt_trichotomy (n + 1) k with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h, h]; simp
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        show n + 1 - k = (n - k) + 1 by omega, pow_succ]
      ring

theorem rt_eq {X Y : List Bool} (hXY : X.length = Y.length) (hX : 1 ≤ X.length) :
    rt X Y = C X Y + u X.length := by
  ext m
  simp only [rt, C, u, map_add, PowerSeries.coeff_mk, card_rtS hXY hX m]

theorem rt_renewal {A B X Y : List Bool} (h : Pair A B) (hY : Y = A ∨ Y = B) :
    rt X Y = fr A B X Y + (fr A B X A * rt A Y + fr A B X B * rt B Y) := by
  ext m
  simp only [map_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [rt, fr, PowerSeries.coeff_mk]
  rw [renewal h hY m, ← Finset.sum_add_distrib]
  push_cast
  rfl

theorem fr_nonneg (A B X Y : List Bool) : Nonneg (fr A B X Y) := fun n => by
  rw [fr, PowerSeries.coeff_mk]; positivity

theorem fr_zero (A B X Y : List Bool) : constantCoeff (fr A B X Y) = 0 := by
  have : frS A B X Y 0 = ∅ := by
    ext e; simp only [mem_frS, First, Ret, Finset.notMem_empty, iff_false]; omega
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, fr, PowerSeries.coeff_mk, this]
  simp

theorem nonneg_mul {f g : ℚ⟦X⟧} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

/-- The algebra of the two by two system `(1 - R) M = 1`, where `w = s u`. -/
theorem algebra {R : Type*} [CommRing R] {s u a b c d p q x y : R}
    (h1 : a + u = p + (p * (a + u) + x * (d + u)))
    (h2 : c + u = x + (p * (c + u) + x * (b + u)))
    (h3 : d + u = y + (y * (a + u) + q * (d + u)))
    (h4 : b + u = q + (y * (c + u) + q * (b + u))) :
    let E := 1 + a + b - c - d
    let Z := s * ((1 + a) * (1 + b) - c * d) + s * u * (1 + E)
    Z * p = s * (a + a * b - c * d) + s * u * E ∧
    Z * q = s * (b + b * a - d * c) + s * u * E ∧
    Z * ((1 - p) * (1 - q) - x * y) = s := by
  have e1 : (1 - p) * (1 + a + u) - x * (d + u) = 1 := by linear_combination h1
  have e2 : (1 - p) * (c + u) - x * (1 + b + u) = 0 := by linear_combination h2
  have e3 : (1 - q) * (d + u) - y * (1 + a + u) = 0 := by linear_combination h3
  have e4 : (1 - q) * (1 + b + u) - y * (c + u) = 1 := by linear_combination h4
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-s * (1 + b + u)) * e1 + s * (d + u) * e2
  · linear_combination (-s * (1 + a + u)) * e4 + s * (c + u) * e3
  · linear_combination s * ((1 - q) * (1 + b + u) - y * (c + u)) * e1 + s * e4
      - s * ((1 - q) * (d + u) - y * (1 + a + u)) * e2

end Returns

open Returns in
/-- The series `p`, `q` of first returns from `A` to `A` and from `B` to `B`, and the product `V` of
those from `A` to `B` and from `B` to `A`, are non-negative. -/
theorem returns {A B : List Bool} (h : Pair A B) : ∃ p q V : ℚ⟦X⟧,
    Nonneg p ∧ Nonneg q ∧ Nonneg V ∧
    constantCoeff p = 0 ∧ constantCoeff q = 0 ∧ constantCoeff V = 0 ∧
    Z A B * p = Zp A B ∧ Z A B * q = Zq A B ∧
    -- det (I - R) = (1 - p)(1 - q) - V = s / Z
    Z A B * ((1 - p) * (1 - q) - V) = s := by
  have hl := h.len
  have h2 := h.two
  have h1 := rt_renewal (X := A) h (Or.inl rfl)
  have h3 := rt_renewal (X := A) h (Or.inr rfl)
  have h4 := rt_renewal (X := B) h (Or.inl rfl)
  have h5 := rt_renewal (X := B) h (Or.inr rfl)
  rw [rt_eq rfl (by omega), rt_eq hl.symm (by omega), ← hl] at h1 h4
  rw [rt_eq hl (by omega), rt_eq rfl (by omega), ← hl] at h3 h5
  obtain ⟨r1, r2, r3⟩ := algebra (s := s) h1 h3 h4 h5
  refine ⟨fr A B A A, fr A B B B, fr A B A B * fr A B B A, fr_nonneg _ _ _ _, fr_nonneg _ _ _ _,
    nonneg_mul (fr_nonneg _ _ _ _) (fr_nonneg _ _ _ _), fr_zero _ _ _ _, fr_zero _ _ _ _,
    by rw [map_mul, fr_zero, zero_mul], ?_, ?_, ?_⟩
  · rw [Z, Zp, E, xi, w, ← s_mul_u]; exact r1
  · rw [Z, Zq, E, xi, w, ← s_mul_u]; exact r2
  · rw [Z, E, w, ← s_mul_u]; exact r3

end Connected.AliceBob
