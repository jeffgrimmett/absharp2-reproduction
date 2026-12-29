import Connected.AliceBob.FibShort

/-!
# A Fibonacci bound for cross-overlaps

Lemma 6.1 of the paper: `E / (1 - t - t ^ 2)` has non-negative coefficients when neither word is
constant, the self-overlaps are unequal, and `k ≥ 5`. The coefficients satisfy
`e n = e (n - 1) + e (n - 2) + E n`, and `E n ≥ -2`, so that two consecutive values that are at
least two suffice for all later ones.
-/

namespace Connected.AliceBob

namespace Fib

open Classical in
/-- The coefficient of the overlap polynomial at shift `i`, for words given by functions. -/
noncomputable def I (u v : ℕ → Bool) (k i : ℕ) : ℤ := if 1 ≤ i ∧ i < k ∧ P u v k i then 1 else 0

/-- The coefficient of `E` at shift `i ≥ 1`. -/
noncomputable def EE (u v : ℕ → Bool) (k i : ℕ) : ℤ := I u u k i + I v v k i - I u v k i - I v u k i

/-- The recursion for the coefficients of the quotient. -/
structure Rec (u v : ℕ → Bool) (k : ℕ) (e : ℕ → ℤ) : Prop where
  zero : e 0 = 1
  one : e 1 = 1 + EE u v k 1
  step : ∀ n, e (n + 2) = e (n + 1) + e n + EE u v k (n + 2)

variable {u v : ℕ → Bool} {k : ℕ} {e : ℕ → ℤ}

theorem EE_symm (i : ℕ) : EE u v k i = EE v u k i := by unfold EE; ring

theorem Rec.symm (h : Rec u v k e) : Rec v u k e :=
  ⟨h.zero, by rw [h.one, EE_symm], fun n => by rw [h.step, EE_symm]⟩

theorem I_cases (u v : ℕ → Bool) (k i : ℕ) :
    (I u v k i = 1 ∧ 1 ≤ i ∧ i < k ∧ P u v k i) ∨
      (I u v k i = 0 ∧ ¬ (1 ≤ i ∧ i < k ∧ P u v k i)) := by
  unfold I; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩

theorem I_nonneg (u v : ℕ → Bool) (k i : ℕ) : 0 ≤ I u v k i := by
  rcases I_cases u v k i with h | h <;> omega

theorem I_le (u v : ℕ → Bool) (k i : ℕ) : I u v k i ≤ 1 := by
  rcases I_cases u v k i with h | h <;> omega

theorem I_eq_one {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k) (h : P u v k i) : I u v k i = 1 := by
  simp [I, h1, h2, h]

theorem I_eq_zero {i : ℕ} (h : 1 ≤ i → i < k → ¬ P u v k i) : I u v k i = 0 := by
  rcases I_cases u v k i with h' | h'
  · exact absurd h'.2.2.2 (h h'.2.1 h'.2.2.1)
  · exact h'.1

theorem I_comp_left {i h : ℕ} (hk : i + h < k) :
    I u v k i + I v u k h ≤ 1 + I u u k (i + h) := by
  rcases I_cases u v k i with h1 | h1 <;> rcases I_cases v u k h with h2 | h2 <;>
    have := I_nonneg u u k (i + h)
  · rw [I_eq_one (by omega) hk (comp_left h1.2.2.2 h2.2.2.2)]; omega
  all_goals omega

theorem I_comp_right {i h : ℕ} (hk : i + h < k) :
    I u v k i + I v u k h ≤ 1 + I v v k (i + h) := by
  rcases I_cases u v k i with h1 | h1 <;> rcases I_cases v u k h with h2 | h2 <;>
    have := I_nonneg v v k (i + h)
  · rw [I_eq_one (by omega) hk (comp_right h1.2.2.2 h2.2.2.2)]; omega
  all_goals omega

/-- Three overlaps that exclude one another. -/
theorem I_excl {a b c d a' b' : ℕ → Bool} {i j l : ℕ}
    (H : P a b k i → P c d k j → P a' b' k l → False) :
    I a b k i + I c d k j + I a' b' k l ≤ 2 := by
  rcases I_cases a b k i with h1 | h1 <;> rcases I_cases c d k j with h2 | h2 <;>
    rcases I_cases a' b' k l with h3 | h3
  · exact (H h1.2.2.2 h2.2.2.2 h3.2.2.2).elim
  all_goals omega

theorem EE_ge (i : ℕ) : -2 ≤ EE u v k i := by
  have := I_nonneg u u k i; have := I_nonneg v v k i
  have := I_le u v k i; have := I_le v u k i
  unfold EE; omega

theorem EE_zero {i : ℕ} (h : k ≤ i) : EE u v k i = 0 := by
  unfold EE
  rw [I_eq_zero (by omega), I_eq_zero (by omega), I_eq_zero (by omega), I_eq_zero (by omega)]; rfl

/-- Two consecutive values that are at least two suffice. -/
theorem Rec.two (h : Rec u v k e) {m : ℕ} (h0 : 2 ≤ e m) (h1 : 2 ≤ e (m + 1)) :
    ∀ n, 2 ≤ e (m + n) ∧ 2 ≤ e (m + n + 1) := by
  intro n
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := h.step (m + n); have := EE_ge (u := u) (v := v) (k := k) (m + n + 2)
    rw [show m + (n + 1) + 1 = m + n + 2 by omega]; omega

/-- It is enough to consider the values below `k`. -/
theorem Rec.tail (h : Rec u v k e) (hk : 2 ≤ k) (h0 : ∀ n < k, 0 ≤ e n) : ∀ n, 0 ≤ e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < k
    · exact h0 n hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [h.step, EE_zero (by omega)]
      have := ih m (by omega); have := ih (m + 1) (by omega); omega

section
variable (hk : 5 ≤ k) (hu : NC u k) (hv : NC v k) (hs : ¬ Same u v k) (he : Rec u v k e)
include hk hu hv hs he

/-- An overlap at shift one. -/
theorem case_one (h1 : P u v k 1) : ∀ n < k, 0 ≤ e n := by
  have c1 := I_eq_one (by omega) (by omega) h1
  have d1 : I v u k 1 = 0 := I_eq_zero fun _ _ h => no_c1d1 hk hu hv hs h1 h
  have c2 : I u v k 2 = 0 := I_eq_zero fun _ _ h => no_c1c2 hk hu hv hs h1 h
  have a0 := fun i => I_nonneg u u k i
  have b0 := fun i => I_nonneg v v k i
  have cl := fun i => I_le u v k i
  have dl := fun i => I_le v u k i
  have d0 := fun i => I_nonneg v u k i
  have hE : ∀ n, n + 1 < k → 2 * I v u k n - I v u k (n + 1) - I u v k (n + 1) ≤
      EE u v k (n + 1) := by
    intro n hn
    have h3 := I_comp_left (u := u) (v := v) (k := k) (i := 1) (h := n) (by omega)
    have h4 := I_comp_right (u := u) (v := v) (k := k) (i := 1) (h := n) (by omega)
    rw [add_comm 1 n] at h3 h4
    unfold EE; omega
  have z := he.zero
  have o : 0 ≤ e 1 := by
    rw [he.one]; unfold EE; have := a0 1; have := b0 1; omega
  have t : 1 ≤ e 2 + I v u k 2 := by
    have := he.step 0; have := hE 1 (by omega); simp only [zero_add, Nat.reduceAdd] at *; omega
  by_cases h3 : P u v k 3
  · -- the shared string alternates
    have key : ∀ m, (2 * m + 1 < k → I v u k (2 * m) ≤ e (2 * m + 1)) ∧
        (2 * m + 2 < k → 1 ≤ e (2 * m + 2) + I v u k (2 * m + 2)) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ => ?_, fun _ => by simpa using t⟩
        rw [show I v u k (2 * 0) = 0 from I_eq_zero (by omega)]; simpa using o
      | succ m ih =>
        have A : 2 * (m + 1) + 1 < k → I v u k (2 * (m + 1)) ≤ e (2 * (m + 1) + 1) := by
          intro hm
          have i1 := ih.1 (by omega); have i2 := ih.2 (by omega)
          have s := he.step (2 * m + 1); have f := hE (2 * m + 2) (by omega)
          have g : I v u k (2 * m + 3) = 0 :=
            I_eq_zero fun _ h => c1c3_odd hk hu hv hs h1 h3 h (by omega)
          have := cl (2 * m + 3); have := d0 (2 * m)
          simp only [show 2 * (m + 1) = 2 * m + 2 by ring, add_assoc, Nat.reduceAdd] at *
          omega
        refine ⟨A, fun hm => ?_⟩
        have i1 := A (by omega); have i2 := ih.2 (by omega)
        have s := he.step (2 * m + 2); have f := hE (2 * m + 3) (by omega)
        have g : I u v k (2 * m + 4) = 0 :=
          I_eq_zero fun h' h => c1c3_even hk hu hv hs h1 h3 h' h (by omega)
        have := d0 (2 * m + 3)
        simp only [show 2 * (m + 1) = 2 * m + 2 by ring, add_assoc, Nat.reduceAdd] at *
        omega
    intro n hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · match m, hn with
      | 0, _ => simp [z]
      | m + 1, hn =>
        have := (key m).2 (by omega); have := dl (2 * m + 2)
        rw [show 2 * (m + 1) = 2 * m + 2 by ring]; omega
    · have := (key m).1 hn; have := d0 (2 * m); omega
  · have c3 : I u v k 3 = 0 := I_eq_zero fun _ _ => h3
    have key : ∀ m, m + 3 < k → 1 + I v u k (m + 1) ≤ e (m + 2) + I v u k (m + 2) ∧
        1 + I v u k (m + 2) ≤ e (m + 3) + I v u k (m + 3) := by
      intro m
      induction m with
      | zero =>
        intro _
        have s := he.step 1; have f := hE 2 (by omega)
        simp only [zero_add, Nat.reduceAdd] at *
        omega
      | succ m ih =>
        intro hm
        have i := ih (by omega)
        refine ⟨i.2, ?_⟩
        have s := he.step (m + 2); have f := hE (m + 3) (by omega)
        have := cl (m + 4); have := d0 (m + 1)
        simp only [add_assoc, Nat.reduceAdd] at *
        omega
    intro n hn
    match n, hn with
    | 0, _ => omega
    | 1, _ => exact o
    | 2, _ => have := dl 2; omega
    | n + 3, hn => have := (key n hn).2; have := dl (n + 3); have := d0 (n + 2); omega

/-- Overlaps at shifts two and three in the same direction, and none at shift one. -/
theorem case_two_three (h2 : P u v k 2) (h3 : P u v k 3) (c1 : ¬ P u v k 1) (d1 : ¬ P v u k 1) :
    ∀ n < k, 0 ≤ e n := by
  have c1 := I_eq_zero (k := k) fun _ _ => c1
  have d1 := I_eq_zero (k := k) fun _ _ => d1
  have a0 := fun i => I_nonneg u u k i
  have b0 := fun i => I_nonneg v v k i
  have cl := fun i => I_le u v k i
  have dl := fun i => I_le v u k i
  have d0 := fun i => I_nonneg v u k i
  have z := he.zero
  have o : 1 ≤ e 1 := by rw [he.one]; unfold EE; have := a0 1; have := b0 1; omega
  have hE : ∀ n, -1 - I v u k n ≤ EE u v k n := by
    intro n; unfold EE; have := a0 n; have := b0 n; have := cl n; omega
  have key : ∀ n, n + 4 ≤ k → 1 ≤ e n ∧ 1 ≤ e (n + 1) := by
    intro n
    induction n with
    | zero => intro _; simp only [zero_add]; omega
    | succ n ih =>
      intro hn
      have i := ih (by omega)
      refine ⟨i.2, ?_⟩
      have s := he.step n; have f := hE (n + 2)
      have g : I v u k (n + 2) = 0 :=
        I_eq_zero fun h' _ => c2c3_d hk hu hs h2 h3 h' (by omega)
      simp only [add_assoc, Nat.reduceAdd] at *
      omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have i := key m le_rfl
  have s1 := he.step m; have f1 := hE (m + 2)
  have s2 := he.step (m + 1); have f2 := hE (m + 3)
  have l : I v u (m + 4) (m + 2) + I v u (m + 4) (m + 3) ≤ 1 := by
    rcases I_cases v u (m + 4) (m + 2) with h | h <;>
      rcases I_cases v u (m + 4) (m + 3) with h' | h'
    · exact (c2c3_last hk hs h2 h3 h.2.2.2 h'.2.2.2).elim
    all_goals omega
  have := d0 (m + 3); have := d0 (m + 2)
  simp only [add_assoc, Nat.reduceAdd] at *
  intro n hn
  rcases (show n ≤ m ∨ n = m + 1 ∨ n = m + 2 ∨ n = m + 3 by omega) with h | rfl | rfl | rfl
  · have := (key n (by omega)).1; omega
  all_goals omega

omit hk in
/-- The remaining case, for words of length at least eight. -/
theorem case_long (h9 : 8 ≤ k) (c1 : ¬ P u v k 1) (d1 : ¬ P v u k 1)
    (hc : ¬ (P u v k 2 ∧ P u v k 3)) (hd : ¬ (P v u k 2 ∧ P v u k 3)) : ∀ n, 0 ≤ e n := by
  have c1 := I_eq_zero (k := k) fun _ _ => c1
  have d1 := I_eq_zero (k := k) fun _ _ => d1
  have hs' : ¬ Same v u k := fun h => hs h.symm
  have a0 := fun i => I_nonneg u u k i
  have b0 := fun i => I_nonneg v v k i
  have cl := fun i => I_le u v k i
  have dl := fun i => I_le v u k i
  have c0 := fun i => I_nonneg u v k i
  have d0 := fun i => I_nonneg v u k i
  have x1 := I_excl (fun h1 h2 (_ : P u v k 3) => hc ⟨h1, h2⟩)
  have x2 := I_excl (fun h1 h2 (_ : P v u k 3) => hd ⟨h1, h2⟩)
  have r1 : I u v k 3 + I v u k 3 + I u v k 4 + I v u k 4 ≤ 3 := by
    have l3 := cl 3; have m3 := dl 3; have m4 := dl 4
    rcases I_cases u v k 4 with h | h
    · have := I_excl (fun h1 h2 h3 => no_c3d3c4d4 h9 hu h1 h2 h.2.2.2 h3)
      omega
    · omega
  have r3 := I_excl (no_c2d2c4 h9 hs)
  have r3' := I_excl (no_c2d2c4 h9 hs')
  have r4 := I_excl (no_c2d2c5 (v := v) h9 hu)
  have r4' := I_excl (no_c2d2c5 (v := u) h9 hv)
  have r2 := I_excl (no_c2d2c3 (v := v) h9 hu)
  have r2' := I_excl (no_c2d2c3 (v := u) h9 hv)
  have r6 := I_excl (no_c2d3c4 (v := v) h9 hu)
  have r6' := I_excl (no_c2d3c4 (v := u) h9 hv)
  have r7 := I_excl (no_c2d3d4 (v := v) h9 hu)
  have r7' := I_excl (no_c2d3d4 (v := u) h9 hv)
  have r5 := I_excl (fun h1 h2 h3 => hc ⟨h1, c3_of_c2c4c5 h9 h1 h2 h3⟩)
  have r5' := I_excl (fun h1 h2 h3 => hd ⟨h1, c3_of_c2c4c5 h9 h1 h2 h3⟩)
  have cp : ∀ i h, i + h < k → 2 * I u v k i + 2 * I v u k h - 2 ≤
      I u u k (i + h) + I v v k (i + h) := by
    intro i h hi
    have := I_comp_left (u := u) (v := v) hi; have := I_comp_right (u := u) (v := v) hi; omega
  have p4 := cp 2 2 (by omega)
  have p5 := cp 2 3 (by omega)
  have p5' := cp 3 2 (by omega)
  have p6 := cp 3 3 (by omega)
  have p6' := cp 2 4 (by omega)
  have p6'' := cp 4 2 (by omega)
  have e0 := he.zero
  have e1 : 1 ≤ e 1 := by rw [he.one]; unfold EE; have := a0 1; have := b0 1; omega
  have e2 := he.step 0
  have e3 := he.step 1
  have e4 := he.step 2
  have e5 := he.step 3
  have e6 := he.step 4
  have ab : ∀ i, 0 ≤ I u u k i + I v v k i := fun i => by have := a0 i; have := b0 i; omega
  have q2 := ab 2; have q3 := ab 3; have q4 := ab 4; have q5 := ab 5; have q6 := ab 6
  have fin : (0 ≤ e 2 ∧ 0 ≤ e 3 ∧ 0 ≤ e 4 ∧ 0 ≤ e 5) ∧ 2 ≤ e 6 ∧ 4 ≤ e 5 + e 6 := by
    simp only [EE, zero_add, Nat.reduceAdd] at *
    have l2 := cl 2; have l3 := cl 3; have l4 := cl 4; have l5 := cl 5; have l6 := cl 6
    have m2 := dl 2; have m3 := dl 3; have m4 := dl 4; have m5 := dl 5; have m6 := dl 6
    have l2' := c0 2; have l3' := c0 3; have l4' := c0 4; have l5' := c0 5; have l6' := c0 6
    have m2' := d0 2; have m3' := d0 3; have m4' := d0 4; have m5' := d0 5; have m6' := d0 6
    clear a0 b0 cl dl c0 d0 ab cp he hs hs' hu hv hc hd
    generalize I u v k 2 = c2 at *
    generalize I v u k 2 = d2 at *
    generalize I u v k 3 = c3 at *
    generalize I v u k 3 = d3 at *
    generalize I u v k 4 = c4 at *
    generalize I v u k 4 = d4 at *
    generalize I u v k 5 = c5 at *
    generalize I v u k 5 = d5 at *
    interval_cases c2 <;> interval_cases d2 <;> interval_cases c3 <;> interval_cases d3 <;>
      omega
  intro n
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => exact fin.1.1
  | 3 => exact fin.1.2.1
  | 4 => exact fin.1.2.2.1
  | 5 => exact fin.1.2.2.2
  | n + 6 =>
    have e7 := he.step 5
    have := EE_ge (u := u) (v := v) (k := k) 7
    simp only [Nat.reduceAdd] at e7
    have := (he.two fin.2.1 (show 2 ≤ e (6 + 1) by simp only [Nat.reduceAdd]; omega) n).1
    rw [add_comm n 6]; omega

end

/-! ### Words of length at most seven -/

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, by rintro rfl; exact Nat.beq_refl _⟩

theorem cov_eq (i : ℕ) (h1 : 1 ≤ i) (hi : i < k) :
    (cov k (code u 0 k) (code v 0 k) i : ℤ) = I u v k i := by
  have : code u 0 k >>> i = code v 0 k % 2 ^ (k - i) ↔ P u v k i := by
    rw [code_ov_iff]; simp [P]
  unfold cov I
  by_cases h : P u v k i
  · rw [ite_eq_left ⟨h1, hi, h⟩, beq_iff.2 (this.2 h)]; rfl
  · rw [ite_eq_right (fun h' => h h'.2.2)]
    have : Nat.beq (code u 0 k >>> i) (code v 0 k % 2 ^ (k - i)) = false := by
      rw [Bool.eq_false_iff]; intro h'; exact h (this.1 (Nat.eq_of_beq_eq_true h'))
    rw [this]; rfl

theorem run_spec (he : Rec u v k e) : ∀ (m n p q : ℕ), n + 2 + m ≤ k → e n = p →
    e (n + 1) = q → run k (code u 0 k) (code v 0 k) m (n + 2) p q = true →
    ∀ j < m, 0 ≤ e (n + 2 + j) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ j hj; omega
  | succ m ih =>
    intro n p q hn hp hq hr j hj
    simp only [run, Bool.and_eq_true] at hr
    have hle := Nat.le_of_ble_eq_true hr.1
    have hs := he.step n
    have hval : e (n + 2) = ((p + q + cov k (code u 0 k) (code u 0 k) (n + 2)
        + cov k (code v 0 k) (code v 0 k) (n + 2) - (cov k (code u 0 k) (code v 0 k) (n + 2) +
          cov k (code v 0 k) (code u 0 k) (n + 2)) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [cov_eq (n + 2) (by omega) (by omega), cov_eq (n + 2) (by omega) (by omega),
        cov_eq (n + 2) (by omega) (by omega), cov_eq (n + 2) (by omega) (by omega), hs, hp, hq]
      unfold EE; ring
    match j, hj with
    | 0, _ => rw [add_zero, hval]; positivity
    | j + 1, hj =>
      have := ih (n + 1) _ _ (by omega) hq hval hr.2 j (by omega)
      rwa [show n + 2 + (j + 1) = n + 1 + 2 + j by omega]

theorem same_spec : ∀ (m n : ℕ), 1 ≤ n → n + m ≤ k →
    same k (code u 0 k) (code v 0 k) m n = true →
    ∀ j < m, I u u k (n + j) = I v v k (n + j) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ j hj; omega
  | succ m ih =>
    intro n h1 hn h j hj
    simp only [same, Bool.and_eq_true] at h
    match j, hj with
    | 0, _ =>
      rw [add_zero, ← cov_eq _ h1 (by omega), ← cov_eq _ h1 (by omega),
        Nat.eq_of_beq_eq_true h.1]
    | j + 1, hj =>
      have := ih (n + 1) (by omega) (by omega) h.2 j (by omega)
      rwa [show n + (j + 1) = n + 1 + j by omega]

theorem code_nc (hu : NC u k) : code u 0 k ≠ 0 ∧ code u 0 k ≠ 2 ^ k - 1 := by
  obtain ⟨r, hr, hne⟩ := hu
  constructor <;> intro h <;> apply hne
  · simpa using code_const (Or.inl h) hr
  · simpa using code_const (Or.inr h) hr

theorem case_short (hk : 5 ≤ k) (h8 : k ≤ 7) (hu : NC u k) (hv : NC v k) (hs : ¬ Same u v k)
    (he : Rec u v k e) : ∀ n < k, 0 ≤ e n := by
  have g := good_all hk h8 (code_lt u 0 k) (code_lt v 0 k)
  have cu := code_nc hu
  have cv := code_nc hv
  simp only [good, Bool.or_eq_true, beq_iff, cu.1, cu.2, cv.1, cv.2, or_false] at g
  rcases g with g | g
  · -- the first step of the run is the one at shift one
    let e' : ℕ → ℤ := fun n => match n with
      | 0 => 0
      | n + 1 => e n
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [show m + 2 - 1 = m + 1 by omega, run, Bool.and_eq_true] at g
    have hle := Nat.le_of_ble_eq_true g.1
    have hval : e 1 = ((0 + 1 + cov (m + 2) (code u 0 (m + 2)) (code u 0 (m + 2)) 1
        + cov (m + 2) (code v 0 (m + 2)) (code v 0 (m + 2)) 1
        - (cov (m + 2) (code u 0 (m + 2)) (code v 0 (m + 2)) 1 +
          cov (m + 2) (code v 0 (m + 2)) (code u 0 (m + 2)) 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [cov_eq 1 (by omega) (by omega), cov_eq 1 (by omega) (by omega),
        cov_eq 1 (by omega) (by omega), cov_eq 1 (by omega) (by omega), he.one]
      unfold EE; ring
    have key := run_spec he m 0 1 _ (by omega) (by rw [he.zero]; rfl) hval g.2
    intro n hn
    match n, hn with
    | 0, _ => rw [he.zero]; omega
    | 1, _ => rw [hval]; positivity
    | n + 2, hn => have := key n (by omega); rwa [show 0 + 2 + n = n + 2 by omega] at this
  · exfalso
    apply hs
    intro i h1 hi
    have := same_spec (k - 1) 1 le_rfl (by omega) g (i - 1) (by omega)
    rw [show 1 + (i - 1) = i by omega] at this
    rcases I_cases u u k i with h | h <;> rcases I_cases v v k i with h' | h'
    · exact ⟨fun _ => h'.2.2.2, fun _ => h.2.2.2⟩
    · omega
    · omega
    · exact ⟨fun x => (h.2 ⟨h1, hi, x⟩).elim, fun x => (h'.2 ⟨h1, hi, x⟩).elim⟩

/-- The bound, for words given by functions. -/
theorem nonneg (hk : 5 ≤ k) (hu : NC u k) (hv : NC v k) (hs : ¬ Same u v k)
    (he : Rec u v k e) : ∀ n, 0 ≤ e n := by
  have hs' : ¬ Same v u k := fun h => hs h.symm
  by_cases h8 : k ≤ 7
  · exact he.tail (by omega) (case_short hk h8 hu hv hs he)
  by_cases c1 : P u v k 1
  · exact he.tail (by omega) (case_one hk hu hv hs he c1)
  by_cases d1 : P v u k 1
  · exact he.tail (by omega) (case_one hk hv hu hs' he.symm d1)
  by_cases hc : P u v k 2 ∧ P u v k 3
  · exact he.tail (by omega) (case_two_three hk hu hv hs he hc.1 hc.2 c1 d1)
  by_cases hd : P v u k 2 ∧ P v u k 3
  · exact he.tail (by omega) (case_two_three hk hv hu hs' he.symm hd.1 hd.2 d1 c1)
  exact case_long hu hv hs he (by omega) c1 d1 hc hd

/-! ### Lists -/

/-- The letters of a word. -/
def lt (U : List Bool) (r : ℕ) : Bool := U.getD r false

theorem overlap_iff {U V : List Bool} (h : U.length = V.length) (i : ℕ) :
    Overlap U V i ↔ 1 ≤ i ∧ i < U.length ∧ P (lt U) (lt V) U.length i := by
  unfold Overlap
  refine and_congr_right fun _ => and_congr_right fun hi => ?_
  constructor
  · intro he r hr
    have := congrArg (fun l => l.getD r false) he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take] at this
    rw [ite_eq_left (by omega), add_comm i r] at this
    simpa [lt, List.getD_eq_getElem?_getD] using this
  · intro hp
    apply List.ext_getElem
    · simp; omega
    · intro r h1 h2
      simp only [List.length_drop] at h1
      have := hp r (by omega)
      simp only [lt] at this
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      simp only [List.getElem_drop, List.getElem_take]
      rw [← this]; congr 1; omega

theorem nc_of_not_constant {U : List Bool} (h : ¬ Constant U) : NC (lt U) U.length := by
  by_contra hc
  apply h
  have hr : ∀ r, r < U.length → lt U r = lt U 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      rw [← ih (by omega)]
      by_contra hne
      exact hc ⟨r, hr, fun h => hne h.symm⟩
  refine ⟨lt U 0, List.ext_getElem (by simp) fun r h1 h2 => ?_⟩
  rw [List.getElem_replicate, ← hr r h1]
  simp [lt, h1]

theorem ov_eq {U V : List Bool} (h : U.length = V.length) (i : ℕ) :
    ov U V i = (I (lt U) (lt V) U.length i : ℚ) := by
  unfold ov I
  by_cases hp : Overlap U V i
  · rw [ite_eq_left hp, ite_eq_left ((overlap_iff h i).1 hp)]; simp
  · rw [ite_eq_right hp, ite_eq_right (fun h' => hp ((overlap_iff h i).2 h'))]; simp

/-- The sequence defined by the recursion. -/
noncomputable def seq (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1 + f 1
  | n + 2 => seq f (n + 1) + seq f n + f (n + 2)

end Fib

open PowerSeries Fib

/-- Lemma 6.1: `E / (1 - t - t ^ 2)` has non-negative coefficients. -/
theorem fib {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (hA : ¬ Constant A) (hB : ¬ Constant B) (hk : 5 ≤ A.length) :
    Nonneg (E A B * (1 - X - X ^ 2 : ℚ⟦X⟧)⁻¹) := by
  have hl := h.len
  set u := lt A with hu
  set v := lt B with hv
  set k := A.length with hkdef
  have hs : ¬ Same u v k := by
    intro hs
    have h1 := (overlap_iff rfl j).1 hj.self
    exact hj.other ((overlap_iff rfl j).2
      ⟨h1.1, by rw [← hl]; exact h1.2.1, by rw [← hl]; exact (hs j h1.1 h1.2.1).1 h1.2.2⟩)
  have hv' : NC v k := by rw [hl]; exact nc_of_not_constant hB
  have he : Rec u v k (seq (EE u v k)) := ⟨by simp [seq], by simp [seq], fun n => by simp [seq]⟩
  have hn := nonneg hk (nc_of_not_constant hA) hv' hs he
  have hE : ∀ n, coeff n (E A B) = (if n = 0 then 1 else 0) + ((EE u v k n : ℤ) : ℚ) := by
    intro n
    simp only [E, C, map_add, map_sub, coeff_mk, coeff_one]
    rw [ov_eq rfl, ov_eq rfl, ov_eq hl, ov_eq hl.symm, ← hl]
    unfold EE; push_cast; ring
  have hq : E A B * (1 - X - X ^ 2 : ℚ⟦X⟧)⁻¹ =
      PowerSeries.mk fun n => ((seq (EE u v k) n : ℤ) : ℚ) := by
    rw [eq_comm, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ext n
    rw [hE, mul_sub, mul_sub, mul_one, pow_two, ← mul_assoc]
    match n with
    | 0 =>
      have : EE u v k 0 = 0 := by simp [EE, I]
      simp [this, seq]
    | 1 =>
      have hc : coeff 1 ((PowerSeries.mk fun n => ((seq (EE u v k) n : ℤ) : ℚ)) * X * X) = 0 := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_mul_X]; simp
      rw [map_sub, map_sub, hc]
      rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_mul_X]
      simp [seq]
    | n + 2 =>
      rw [map_sub, map_sub, coeff_succ_mul_X, coeff_succ_mul_X, coeff_succ_mul_X]
      simp [seq]; ring
  intro n
  rw [hq, coeff_mk]
  exact_mod_cast hn n

end Connected.AliceBob
