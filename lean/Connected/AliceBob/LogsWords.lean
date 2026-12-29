import Connected.AliceBob.LogsCount
import Connected.AliceBob.LogsSeries

/-!
# Alice and Bob: circles shorter than the words

The periods of the two words are used to compare the number of circular strings of length `m < k`
with the logarithm of `P Q`, where `P = 1 - ∑ t^i` over the degrees `i` at which `F` has
coefficient `-1`, and `Q = 1 - t - t^2`. Together with `Growth.long` this gives the inequality
`2 T_m ≥ L_m(P) + ℓ_m` for all `m ≥ 1`.
-/

namespace Connected.AliceBob.Logs

/-- The letter at place `i`. -/
def lt (U : List Bool) (i : ℕ) : Bool := U.getD i false

theorem overlap_iff {U V : List Bool} (h : U.length = V.length) {p : ℕ} :
    Overlap U V p ↔ 1 ≤ p ∧ p < U.length ∧ ∀ r, p + r < U.length → lt U (p + r) = lt V r := by
  refine and_congr_right fun h1 => and_congr_right fun h2 => ⟨fun e r hr => ?_, fun e => ?_⟩
  · have := congrArg (fun l => l.getD r false) e
    simpa [lt, List.getD, List.getElem?_take, show r < U.length - p by omega, hr] using this
  · apply ext_getD
    · simp; omega
    · intro r hr
      simp only [List.length_drop] at hr
      have := e r (by omega)
      simpa [lt, List.getD, List.getElem?_take, hr, show p + r < U.length by omega] using this

theorem const_of {U : List Bool} (h : ∀ r < U.length, lt U r = lt U 0) : Constant U := by
  refine ⟨lt U 0, ext_getD (by simp) fun r hr => ?_⟩
  have := h r hr
  simpa [lt, List.getD, hr] using this

theorem per_mod {U : List Bool} {p : ℕ} (h : Overlap U U p) :
    ∀ r < U.length, lt U r = lt U (r % p) := by
  obtain ⟨h1, h2, h3⟩ := (overlap_iff rfl).1 h
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    rcases Nat.lt_or_ge r p with h4 | h4
    · rw [Nat.mod_eq_of_lt h4]
    · have h5 := h3 (r - p) (by omega)
      rw [show p + (r - p) = r by omega] at h5
      rw [h5, ih (r - p) (by omega) (by omega), ← Nat.mod_eq_sub_mod h4]

theorem mult {U : List Bool} {p j : ℕ} (h : Overlap U U p) (h1 : 1 ≤ j) (h2 : j < U.length)
    (h3 : j % p = 0) : Overlap U U j := by
  refine (overlap_iff rfl).2 ⟨h1, h2, fun r hr => ?_⟩
  rw [per_mod h _ hr, per_mod h r (by omega), Nat.add_mod, h3, zero_add, Nat.mod_mod]

/-- The first few letters agree with those `j` places on, modulo a period. -/
theorem two_per {U : List Bool} {p j : ℕ} (h : Overlap U U p) (hj : Overlap U U j) {r : ℕ}
    (hr : j + r < U.length) : lt U ((j % p + r) % p) = lt U r := by
  rw [← ((overlap_iff rfl).1 hj).2.2 r hr, per_mod h (j + r) hr, Nat.mod_add_mod]

theorem const_of_per {U : List Bool} {p : ℕ} (h : Overlap U U p)
    (h0 : ∀ r < p, lt U r = lt U 0) : Constant U :=
  const_of fun r hr => by
    rw [per_mod h r hr]; exact h0 _ (Nat.mod_lt _ h.1)

section
variable {A B : List Bool} {j : ℕ}

theorem j_two (hj : FirstShift A B j) (hA : ¬ Constant A) : 2 ≤ j := by
  have h1 := hj.self.1
  by_contra h
  obtain rfl : j = 1 := by omega
  exact hA (const_of_per hj.self fun r hr => by rw [show r = 0 by omega])

theorem not_both_two (hl : A.length = B.length) (hj : FirstShift A B j) (hA : ¬ Constant A)
    (h2 : Overlap A A 2) (h2' : Overlap B B 2) : False := by
  have hjk := hj.self.2.1
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · exact hj.other (mult h2' hj.self.1 (by omega) h)
  · have h3 := two_per h2 hj.self (r := 0) (by omega)
    rw [h] at h3
    refine hA (const_of_per h2 fun r hr => ?_)
    interval_cases r
    exacts [rfl, h3]

theorem not_two (hl : A.length = B.length) (hj : FirstShift A B j) (hA : ¬ Constant A) :
    ¬ Overlap B B 2 := by
  intro h2'
  have h2 := j_two hj hA
  rcases Nat.lt_or_ge 2 j with h | h
  · exact not_both_two hl hj hA ((hj.before 2 h).2 h2') h2'
  · obtain rfl : j = 2 := by omega
    exact hj.other h2'

theorem both_three (hl : A.length = B.length) (hj : FirstShift A B j) (hA : ¬ Constant A)
    (h3 : Overlap A A 3) (h3' : Overlap B B 3) : A.length ≤ j + 1 := by
  by_contra hcon
  have hjk := hj.self.2.1
  have h0 := two_per h3 hj.self (r := 0) (by omega)
  have h1 := two_per h3 hj.self (r := 1) (by omega)
  have hlt : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hne : j % 3 ≠ 0 := fun h => hj.other (mult h3' hj.self.1 (by omega) h)
  refine hA (const_of_per h3 fun r hr => ?_)
  generalize j % 3 = q at *
  interval_cases q <;> interval_cases r <;> simp_all

theorem both_four (hl : A.length = B.length) (hj : FirstShift A B j) (hA : ¬ Constant A)
    (h4 : Overlap A A 4) (h4' : Overlap B B 4) (h2 : 3 ≤ j) : A.length ≤ j + 2 := by
  by_contra hcon
  have hjk := hj.self.2.1
  have h0 := two_per h4 hj.self (r := 0) (by omega)
  have h1 := two_per h4 hj.self (r := 1) (by omega)
  have h2 := two_per h4 hj.self (r := 2) (by omega)
  have hlt : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hne : j % 4 ≠ 0 := fun h => hj.other (mult h4' hj.self.1 (by omega) h)
  by_cases hq : j % 4 = 2
  · rw [hq] at h0 h1 h2
    refine not_two hl hj hA ((hj.before 2 (by omega)).1 ?_)
    refine (overlap_iff rfl).2 ⟨by norm_num, by omega, fun r hr => ?_⟩
    rw [per_mod h4 _ hr, per_mod h4 r (by omega), Nat.add_mod]
    have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize r % 4 = q at *
    interval_cases q <;> simp_all
  · refine hA (const_of_per h4 fun r hr => ?_)
    generalize j % 4 = q at *
    interval_cases q <;> interval_cases r <;> simp_all

end

open Classical in
/-- The indicator function of the set `S` of positive degrees at which `F` has coefficient `-1`. -/
noncomputable def uS (A B : List Bool) (j i : ℕ) : ℚ :=
  if 1 ≤ i ∧ Overlap B B (j + i) ∧ ¬ Overlap A A (j + i) then 1 else 0

theorem uS_cases (A B : List Bool) (j i : ℕ) : uS A B j i = 0 ∨ uS A B j i = 1 := by
  unfold uS; split_ifs <;> simp

theorem uS_nonneg (A B : List Bool) (j i : ℕ) : 0 ≤ uS A B j i := by
  rcases uS_cases A B j i with h | h <;> rw [h]; norm_num

theorem uS_le (A B : List Bool) (j i : ℕ) : uS A B j i ≤ 1 := by
  rcases uS_cases A B j i with h | h <;> rw [h]; norm_num

section
variable {A B : List Bool} {j : ℕ}

theorem uS_len (hl : A.length = B.length) {i : ℕ} (h : A.length ≤ j + i) : uS A B j i = 0 := by
  unfold uS
  refine ite_eq_right fun h1 => ?_
  have := h1.2.1.2.1
  omega

theorem uS_self (h : Overlap A A j) (h1 : 1 ≤ j) (hl : A.length = B.length) :
    uS A B j j = 0 := by
  by_cases h2 : A.length ≤ j + j
  · exact uS_len hl h2
  · unfold uS
    refine ite_eq_right fun h3 => h3.2.2 (mult h (by omega) (by omega) (by simp))

theorem lin_growth (hl : A.length = B.length) :
    Growth A.length (fun n => (lin A B n : ℚ)) where
  short n hn := by rw [lin_short hl hn]; norm_num
  step n hn := by exact_mod_cast lin_rec hl hn
  nonneg n := by positivity

theorem goal (h : Pair A B) (hj : FirstShift A B j) (hA : ¬ Constant A) (hB : ¬ Constant B)
    (hk : 5 ≤ A.length) {L l : ℕ → ℚ} (hL : Rec (uS A B j) L) (hl : Rec uQ l) {m : ℕ}
    (hm : 1 ≤ m) : L m + l m ≤ 2 * circ A B m := by
  have hj2 := j_two hj hA
  have hlen := h.len
  rcases Nat.lt_or_ge m A.length with hmk | hmk
  · have hs := circ_short hlen hm hmk
    have hT2 := circ_two hlen hm hA hB
    obtain ⟨l1, l2, l3, l4, -, -⟩ := luc_small hl
    obtain ⟨L1, L2, L3, L4⟩ := hL.small
    have c1 := uS_cases A B j 1
    have c2 := uS_cases A B j 2
    have c3 := uS_cases A B j 3
    have c4 := uS_cases A B j 4
    rcases Nat.lt_or_ge m 5 with hm5 | hm5
    · have hjs := uS_self hj.self (by omega) hlen
      interval_cases m
      · have : (2 : ℚ) ≤ circ A B 1 := by exact_mod_cast hT2
        rw [l1, L1]; linarith [uS_le A B j 1]
      · rw [ite_eq_right (not_two hlen hj hA)] at hs
        by_cases h2 : Overlap A A 2
        · have hj' : j = 2 := by
            by_contra hne
            exact not_two hlen hj hA ((hj.before 2 (by omega)).1 h2)
          rw [hj'] at hjs
          have : (2 : ℚ) ≤ circ A B 2 := by exact_mod_cast hT2
          rw [← hj'] at hjs
          rw [hj'] at hjs
          rw [l2, L2, L1]
          rw [hj'] at c1 ⊢
          rcases c1 with c1 | c1 <;> rw [c1, hjs] <;> linarith
        · rw [ite_eq_right h2] at hs
          have : (4 : ℚ) ≤ circ A B 2 := by exact_mod_cast hs
          rw [l2, L2, L1]
          rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rw [c1, c2] <;> linarith
      · by_cases h3 : Overlap A A 3 ∧ Overlap B B 3
        · have h5 := both_three hlen hj hA h3.1 h3.2
          rw [l3, L3, L2, L1, uS_len hlen (i := 1) (by omega), uS_len hlen (i := 2) (by omega),
            uS_len hlen (i := 3) (by omega)]
          have : (2 : ℚ) ≤ circ A B 3 := by exact_mod_cast hT2
          linarith
        · by_cases h4 : Overlap A A 3 ∨ Overlap B B 3
          · have hj3 : j = 2 ∨ j = 3 := by
              by_contra hne
              have := hj.before 3 (by omega)
              tauto
            have h5 : 5 ≤ circ A B 3 := by
              rcases h4 with h4 | h4
              · rw [ite_eq_left h4, ite_eq_right (fun h => h3 ⟨h4, h⟩)] at hs; omega
              · rw [ite_eq_left h4, ite_eq_right (fun h => h3 ⟨h, h4⟩)] at hs; omega
            have : (5 : ℚ) ≤ circ A B 3 := by exact_mod_cast h5
            rw [l3, L3, L2, L1]
            rcases hj3 with rfl | rfl <;> rw [hjs]
            · rcases c1 with c1 | c1 <;> rcases c3 with c3 | c3 <;> rw [c1, c3] <;> linarith
            · rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rw [c1, c2] <;> linarith
          · rw [ite_eq_right (fun h => h4 (.inl h)), ite_eq_right (fun h => h4 (.inr h))] at hs
            have : (8 : ℚ) ≤ circ A B 3 := by exact_mod_cast hs
            rw [l3, L3, L2, L1]
            rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3 <;>
              rw [c1, c2, c3] <;> linarith
      · by_cases h3 : Overlap A A 4 ∧ Overlap B B 4
        · rw [ite_eq_left h3.1, ite_eq_left h3.2] at hs
          have : (8 : ℚ) ≤ circ A B 4 := by exact_mod_cast (by omega : 8 ≤ circ A B 4)
          rw [l4, L4, L3, L2, L1]
          rcases Nat.lt_or_ge j 3 with h6 | h6
          · obtain rfl : j = 2 := by omega
            rcases c1 with c1 | c1 <;> rcases c3 with c3 | c3 <;> rcases c4 with c4 | c4 <;>
              rw [c1, hjs, c3, c4] <;> linarith
          · have h5 := both_four hlen hj hA h3.1 h3.2 h6
            rw [uS_len hlen (i := 2) (by omega), uS_len hlen (i := 3) (by omega),
              uS_len hlen (i := 4) (by omega)]
            rcases c1 with c1 | c1 <;> rw [c1] <;> linarith
        · have h5 : 12 ≤ circ A B 4 := by
            split_ifs at hs <;> first | omega | tauto
          have : (12 : ℚ) ≤ circ A B 4 := by exact_mod_cast h5
          rw [l4]
          have := hL.le_two_pow (uS_nonneg A B j) (uS_le A B j) 4
          norm_num at this
          linarith
    · have h1 : 2 ^ m ≤ circ A B m + 2 * m := by
        split_ifs at hs <;> omega
      have h2 : (2 : ℚ) ^ m ≤ circ A B m + 2 * m := by exact_mod_cast h1
      have h3 := hL.le_two_pow (uS_nonneg A B j) (uS_le A B j) m
      have h4 := luc_le hl hm5
      linarith
  · refine (lin_growth hlen).long hk hL hl (uS_nonneg A B j) (uS_le A B j)
      (fun i hi => uS_len hlen (by omega)) hmk ?_
    have h1 := circ_long hlen (by omega) hmk
    have h2 : (lin A B m : ℚ) ≤ circ A B m + 2 * ((A.length - 1 : ℕ) : ℚ) * lin A B (m - A.length) :=
      by exact_mod_cast h1
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2

end

end Connected.AliceBob.Logs
