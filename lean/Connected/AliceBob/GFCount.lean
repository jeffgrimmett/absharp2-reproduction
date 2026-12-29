import Connected.AliceBob.Defs

/-!
# The generating functions of the signed count: the combinatorial part

`T 1` marks the score `occ A x - occ B x`. Dropping the last letter gives one linear relation
between the series of all strings and those of the strings that end in `A` or in `B`; writing `A` or
`B` letter by letter after a string gives two more.
-/

namespace Connected.AliceBob.GF

open PowerSeries LaurentPolynomial

/-- Laurent polynomials in the variable that marks the score. -/
abbrev R := LaurentPolynomial ℚ

theorem mem_strings {n : ℕ} {x : List Bool} : x ∈ strings n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [strings]
  | succ n ih =>
    simp only [strings, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [hy]
    · intro h
      rcases List.eq_nil_or_concat x with rfl | ⟨y, c, rfl⟩
      · simp at h
      · have hy : y.length = n := by simpa using h
        cases c
        · exact Or.inl ⟨y, hy, by simp⟩
        · exact Or.inr ⟨y, hy, by simp⟩

theorem sum_strings_succ {M : Type*} [AddCommMonoid M] (f : List Bool → M) (n : ℕ) :
    ∑ x ∈ strings (n + 1), f x = ∑ x ∈ strings n, (f (x ++ [false]) + f (x ++ [true])) := by
  rw [strings, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_add_distrib]
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, hb⟩ := hy
    simp at hb

theorem occ_snoc {U : List Bool} (hU : U ≠ []) (x : List Bool) (c : Bool) :
    occ U (x ++ [c]) = occ U x + if U <:+ x ++ [c] then 1 else 0 := by
  have hU' : 0 < U.length := List.length_pos_iff.2 hU
  have key : (Finset.range ((x ++ [c]).length + 1)).filter
      (fun i => ((x ++ [c]).drop i).take U.length = U ∧ i + U.length ≤ (x ++ [c]).length)
      = (Finset.range (x.length + 1)).filter (fun i => (x.drop i).take U.length = U ∧
        i + U.length ≤ x.length) ∪
        (if U <:+ x ++ [c] then {x.length + 1 - U.length} else ∅) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, List.length_append,
      List.length_singleton]
    by_cases h1 : i + U.length ≤ x.length
    · have e : ((x ++ [c]).drop i).take U.length = (x.drop i).take U.length := by
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
        simp; omega
      rw [e]
      have : i ∉ (if U <:+ x ++ [c] then {x.length + 1 - U.length} else ∅ : Finset ℕ) := by
        split_ifs
        · simp; omega
        · simp
      simp only [this, or_false]
      constructor
      · rintro ⟨_, h, _⟩; exact ⟨by omega, h, h1⟩
      · rintro ⟨_, h, _⟩; exact ⟨by omega, h, by omega⟩
    · by_cases h2 : i + U.length = x.length + 1
      · have e : ((x ++ [c]).drop i).take U.length = (x ++ [c]).drop i := by
          apply List.take_of_length_le; simp; omega
        rw [e]
        have hi : i = x.length + 1 - U.length := by omega
        have : U <:+ x ++ [c] ↔ (x ++ [c]).drop i = U := by
          rw [List.suffix_iff_eq_drop, hi]; simp [eq_comm]
        by_cases h3 : U <:+ x ++ [c]
        · simp only [h3, ite_true, Finset.mem_singleton, ← hi, or_true, iff_true]
          exact ⟨by omega, this.1 h3, by omega⟩
        · simp only [h3, ite_false, Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨_, h, _⟩; exact absurd (this.2 h) h3
          · rintro ⟨_, _, h⟩; exact absurd h h1
      · constructor
        · rintro ⟨_, _, h⟩; omega
        · rintro (⟨_, _, h⟩ | h)
          · exact absurd h h1
          · split_ifs at h with h3
            · have := h3.length_le
              simp at h this; omega
            · simp at h
  unfold occ
  rw [key, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro i hi
    simp only [Finset.mem_filter] at hi
    split_ifs with h3
    · have := h3.length_le
      simp at this ⊢; omega
    · simp

section
variable (A B : List Bool)

/-- The weight of a string: its score, as an exponent. -/
noncomputable def wt (x : List Bool) : R := T ((occ A x : ℤ) - occ B x)

/-- All strings. -/
noncomputable def S : R⟦X⟧ := PowerSeries.mk fun n => ∑ x ∈ strings n, wt A B x

/-- The strings that end in `U`. -/
noncomputable def SE (U : List Bool) : R⟦X⟧ :=
  PowerSeries.mk fun n => ∑ x ∈ strings n, if U <:+ x then wt A B x else 0

/-- Strings followed by `W`, by the length of the string before `W`. -/
noncomputable def P (W : List Bool) : R⟦X⟧ :=
  PowerSeries.mk fun n => ∑ x ∈ strings n, wt A B (x ++ W)

/-- The same, restricted to those that end in `U`. -/
noncomputable def Q (U W : List Bool) : R⟦X⟧ :=
  PowerSeries.mk fun n => ∑ x ∈ strings n, if U <:+ x ++ W then wt A B (x ++ W) else 0

end

/-- A Laurent polynomial as a constant series. -/
noncomputable abbrev con : R →+* R⟦X⟧ := PowerSeries.C

variable {A B : List Bool}

theorem not_both (h : Pair A B) {x : List Bool} (hA : A <:+ x) (hB : B <:+ x) : False := by
  apply h.ne
  rw [List.suffix_iff_eq_drop] at hA hB
  rw [hA, hB, h.len]

theorem neA (h : Pair A B) : A ≠ [] := by
  rintro rfl; have := h.two; simp at this

theorem neB (h : Pair A B) : B ≠ [] := by
  rintro rfl; have := h.two; rw [h.len] at this; simp at this

theorem wt_snoc (h : Pair A B) (x : List Bool) (c : Bool) :
    wt A B (x ++ [c]) = wt A B x
      + (1 - T (-1)) * (if A <:+ x ++ [c] then wt A B (x ++ [c]) else 0)
      + (1 - T 1) * (if B <:+ x ++ [c] then wt A B (x ++ [c]) else 0) := by
  unfold wt
  rw [occ_snoc (neA h), occ_snoc (neB h)]
  by_cases hA : A <:+ x ++ [c]
  · have hB : ¬ B <:+ x ++ [c] := fun hB => not_both h hA hB
    simp only [hA, hB, ite_true, ite_false, mul_zero, add_zero, sub_mul, one_mul, ← T_add]
    push_cast
    rw [show (-1 + ((occ A x : ℤ) + 1 - occ B x)) = occ A x - occ B x by ring]
    ring
  · by_cases hB : B <:+ x ++ [c]
    · simp only [hA, hB, ite_true, ite_false, mul_zero, add_zero, sub_mul, one_mul, ← T_add]
      push_cast
      rw [show (1 + ((occ A x : ℤ) - (occ B x + 1))) = occ A x - occ B x by ring]
      ring
    · simp [hA, hB]

/-- Dropping the last letter. -/
theorem drop_last (h : Pair A B) :
    (1 - 2 * X) * S A B = 1 + con (1 - T (-1)) * SE A B A + con (1 - T 1) * SE A B B := by
  have e0 : ∀ U : List Bool, U ≠ [] → ¬ U <:+ [] := by
    intro U hU h; exact hU (List.suffix_nil.1 h)
  suffices H : S A B = 1 + con (1 - T (-1)) * SE A B A + con (1 - T 1) * SE A B B
      + X * (2 * S A B) by linear_combination H
  ext1 n
  cases n with
  | zero =>
    simp [S, SE, strings, e0 A (neA h), e0 B (neB h), wt, occ, neA h, neB h]
  | succ n =>
    have e2 : (2 : R⟦X⟧) = con 2 := (map_ofNat con 2).symm
    rw [e2]
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, S, SE,
      PowerSeries.coeff_mk, sum_strings_succ, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false,
      Finset.mul_sum, ← Finset.sum_add_distrib, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := wt_snoc h x false
    have h2 := wt_snoc h x true
    linear_combination h1 + h2

theorem P_snoc (h : Pair A B) (W : List Bool) (c : Bool) :
    P A B (W ++ [c]) = P A B W + con (1 - T (-1)) * Q A B A (W ++ [c])
      + con (1 - T 1) * Q A B B (W ++ [c]) := by
  ext1 n
  simp only [map_add, PowerSeries.coeff_C_mul, P, Q, PowerSeries.coeff_mk, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := wt_snoc h (x ++ W) c
  rwa [List.append_assoc] at this

theorem X_pow_Q (U W : List Bool) (hW : W.length ≤ U.length) :
    X ^ W.length * Q A B U W = if W <:+ U then SE A B U else 0 := by
  ext1 m
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Nat.add_sub_cancel]
    simp only [Q, SE, PowerSeries.coeff_mk]
    refine Finset.sum_of_injOn (fun x => x ++ W) ?_ ?_ ?_ ?_
    · intro x _ y _ h; simpa using h
    · intro x hx
      have := mem_strings.1 hx
      exact mem_strings.2 (by simp [this])
    · intro y hy hn
      rw [ite_eq_right]
      intro hU
      apply hn
      obtain ⟨x, rfl⟩ := h2.trans hU
      refine ⟨x, mem_strings.2 ?_, rfl⟩
      have := mem_strings.1 hy
      simpa using this
    · intro x _; rfl
  · rw [map_zero]
    simp only [Q, PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun x _ => ite_eq_right fun hU => h2 ?_
    exact List.suffix_of_suffix_length_le (List.suffix_append x W) hU hW
  · simp only [SE, PowerSeries.coeff_mk]
    symm
    refine Finset.sum_eq_zero fun x hx => ite_eq_right fun hU => h1 ?_
    have := mem_strings.1 hx
    have := hU.length_le
    omega
  · simp

theorem P_take (h : Pair A B) (V : List Bool) (hV : V.length = A.length) (r : ℕ)
    (hr : r ≤ A.length) :
    X ^ A.length * P A B (V.take r) = X ^ A.length * S A B
      + ∑ i ∈ Finset.range r, X ^ (A.length - 1 - i) *
        (con (1 - T (-1)) * (if V.take (i + 1) <:+ A then SE A B A else 0)
          + con (1 - T 1) * (if V.take (i + 1) <:+ B then SE A B B else 0)) := by
  induction r with
  | zero => simp [P, S]
  | succ r ih =>
    have hl : (V.take (r + 1)).length = r + 1 := by simp; omega
    have e : V.take (r + 1) = V.take r ++ [V[r]] := by simp
    have qA := X_pow_Q (A := A) (B := B) A (V.take (r + 1)) (by omega)
    have qB := X_pow_Q (A := A) (B := B) B (V.take (r + 1)) (by have := h.len; omega)
    rw [hl] at qA qB
    have hp : (X : R⟦X⟧) ^ A.length = X ^ (A.length - 1 - r) * X ^ (r + 1) := by
      rw [← pow_add]; congr 1; omega
    have st := P_snoc h (V.take r) V[r]
    rw [← e] at st
    rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega), ← qA, ← qB, st]
    linear_combination (con (1 - T (-1)) * Q A B A (V.take (r + 1))
      + con (1 - T 1) * Q A B B (V.take (r + 1))) * hp

/-- Rational series as series over the Laurent polynomials. -/
noncomputable abbrev up : ℚ⟦X⟧ →+* R⟦X⟧ := PowerSeries.map LaurentPolynomial.C

theorem sum_ov (U V : List Bool) (hU : U ≠ []) (hV : V.length = U.length) (F : R⟦X⟧) :
    ∑ i ∈ Finset.range U.length, X ^ (U.length - 1 - i) *
      (if V.take (i + 1) <:+ U then F else 0)
      = ((if U = V then 1 else 0) + up (C U V)) * F := by
  have hU' : 0 < U.length := List.length_pos_iff.2 hU
  have hC : up (C U V) = ∑ j ∈ Finset.range U.length, if Overlap U V j then X ^ j else 0 := by
    ext1 n
    simp only [C, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum, ov]
    rw [Finset.sum_eq_single n]
    · split_ifs <;> simp
    · intro b _ hb
      split_ifs
      · rw [PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hb)]
      · simp
    · intro hn
      rw [ite_eq_right]
      · simp
      · rintro ⟨_, h, _⟩; exact hn (Finset.mem_range.2 h)
  rw [← Finset.sum_range_reflect, hC, add_mul, Finset.sum_mul]
  obtain ⟨m, hm⟩ : ∃ m, U.length = m + 1 := ⟨U.length - 1, by omega⟩
  have hs : ∀ j < U.length, (V.take (U.length - 1 - j + 1) <:+ U ↔
      U.drop j = V.take (U.length - j)) := by
    intro j hj
    rw [List.suffix_iff_eq_drop, show U.length - 1 - j + 1 = U.length - j by omega]
    have : U.length - (V.take (U.length - j)).length = j := by simp; omega
    rw [this, eq_comm]
  have h0 : ¬ Overlap U V 0 := fun h => by have := h.1; omega
  rw [Finset.sum_congr rfl (g := fun j => (if j = 0 then (if U = V then 1 else 0) * F else 0)
    + (if Overlap U V j then X ^ j else 0) * F)]
  · rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq' , ite_eq_left (Finset.mem_range.2 hU')]
  · intro j hj
    have hj := Finset.mem_range.1 hj
    rw [show U.length - 1 - (U.length - 1 - j) = j by omega]
    simp only [hs j hj]
    by_cases hj0 : j = 0
    · subst hj0
      have : V.take U.length = V := by rw [← hV]; simp
      simp [h0, this]
    · have : Overlap U V j ↔ U.drop j = V.take (U.length - j) :=
        ⟨fun h => h.2.2, fun h => ⟨by omega, hj, h⟩⟩
      simp only [hj0, ite_false, zero_add, this]
      split_ifs <;> simp

/-- Writing a word letter by letter after a string. -/
theorem append_word (h : Pair A B) (V : List Bool) (hV : V.length = A.length) :
    SE A B V = X ^ A.length * S A B
      + con (1 - T (-1)) * (((if A = V then 1 else 0) + up (C A V)) * SE A B A)
      + con (1 - T 1) * (((if B = V then 1 else 0) + up (C B V)) * SE A B B) := by
  have h1 := P_take h V hV A.length le_rfl
  have h2 := X_pow_Q (A := A) (B := B) V V le_rfl
  have h3 : Q A B V V = P A B V := by simp [Q, P]
  rw [ite_eq_left (List.suffix_refl V), h3, hV] at h2
  rw [show V.take A.length = V by rw [← hV]; simp, h2] at h1
  rw [h1, ← sum_ov A V (neA h) hV, ← sum_ov B V (neB h) (hV.trans h.len), ← h.len, add_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Connected.AliceBob.GF
