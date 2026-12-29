import Connected.AliceBob.Defs

/-!
# Alice and Bob: positivity through logarithmic derivatives

If `X f' = f L` and `L ≥ 0` then `f ≥ 0`. The series `L` belonging to `1 / (1 - ∑ u_i t^i)` is
determined by a recurrence, from which the upper bounds of Section 7 of the paper are derived by
induction. The remainder of the file compares these with sequences that grow like the number of
strings that avoid two words.
-/

namespace Connected.AliceBob.Logs

open PowerSeries Finset

theorem nonneg_mul {f g : ℚ⟦X⟧} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f * g) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

theorem pos_mul {f g : ℚ⟦X⟧} (hf : Nonneg f) (h0 : 0 < constantCoeff f) (hg : Pos g) :
    Pos (f * g) := by
  intro n
  rw [coeff_mul]
  refine Finset.sum_pos' (fun p _ => mul_nonneg (hf _) (hg _).le) ⟨(0, n), by simp, ?_⟩
  exact mul_pos (by simpa using h0) (hg n)

theorem Pos.nonneg {f : ℚ⟦X⟧} (h : Pos f) : Nonneg f := fun n => (h n).le

/-- A series whose logarithmic derivative is non-negative, with positive linear term, has
strictly positive coefficients. -/
theorem log_pos {f L : ℚ⟦X⟧} (h0 : constantCoeff f = 1) (hd : X * derivative f = f * L)
    (hL : Nonneg L) (h1 : 0 < coeff 1 L) : Pos f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [h0]
    · have h := congrArg (coeff (n + 1)) hd
      rw [coeff_succ_X_mul, coeff_derivative, coeff_mul] at h
      have hpos : 0 < ∑ p ∈ antidiagonal (n + 1), coeff p.1 f * coeff p.2 L := by
        refine Finset.sum_pos' (fun p hp => ?_) ⟨(n, 1), by simp, mul_pos (ih n (by omega)) h1⟩
        rcases Nat.lt_or_ge p.1 (n + 1) with h2 | h2
        · exact mul_nonneg (ih _ h2).le (hL _)
        · have h3 := mem_antidiagonal.1 hp
          have h4 : p.2 = 0 := by omega
          have h5 : coeff 0 L = 0 := by
            have := congrArg (coeff 0) hd
            simpa [h0] using this.symm
          rw [h4, h5, mul_zero]
      rw [← h] at hpos
      exact pos_of_mul_pos_left hpos (by positivity)

/-- `1 / (1 - σ) ≥ 0` for `σ ≥ 0`. -/
theorem inv_nonneg {σ R : ℚ⟦X⟧} (hσ : Nonneg σ) (h0 : constantCoeff σ = 0)
    (hR : (1 - σ) * R = 1) : Nonneg R := by
  have hR' : R = 1 + σ * R := by linear_combination hR
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hR', map_add, coeff_mul]
    refine add_nonneg (by rw [coeff_one]; split_ifs <;> norm_num) (Finset.sum_nonneg fun p hp => ?_)
    have h3 := mem_antidiagonal.1 hp
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [h]; simp [h0]
    · exact mul_nonneg (hσ _) (ih _ (by omega))

/-- The recurrence that determines `L_n(1 - ∑ u_i t^i)`. -/
def Rec (u L : ℕ → ℚ) : Prop :=
  ∀ n, L n = n * u n + ∑ i ∈ range n, u (i + 1) * L (n - 1 - i)

theorem rec_of_series {σ L : ℚ⟦X⟧} (h0 : constantCoeff σ = 0)
    (hL : (1 - σ) * L = X * derivative σ) : Rec (fun n => coeff n σ) (fun n => coeff n L) := by
  intro n
  have hL' : L = X * derivative σ + σ * L := by linear_combination hL
  have h := congrArg (coeff n) hL'
  rw [map_add, coeff_mul n σ L,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i σ * coeff j L),
    Finset.sum_range_succ'] at h
  simp only [coeff_zero_eq_constantCoeff, h0, zero_mul, add_zero] at h
  dsimp only
  rw [h]
  congr 1
  · rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [show n - (i + 1) = n - 1 - i by omega]

section
variable {u L : ℕ → ℚ}

theorem Rec.nonneg (h : Rec u L) (hu : ∀ i, 0 ≤ u i) (n : ℕ) : 0 ≤ L n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h n]
    refine add_nonneg (mul_nonneg (by positivity) (hu _)) (Finset.sum_nonneg fun i hi => ?_)
    have := Finset.mem_range.1 hi
    exact mul_nonneg (hu _) (ih _ (by omega))

theorem Rec.mono {u' L' : ℕ → ℚ} (h : Rec u L) (h' : Rec u' L') (hu : ∀ i, 0 ≤ u i)
    (hle : ∀ i, 1 ≤ i → u i ≤ u' i) (n : ℕ) : L n ≤ L' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h n, h' n]
    refine add_le_add ?_ (Finset.sum_le_sum fun i hi => ?_)
    · rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hle n h) (by positivity)
    · have := Finset.mem_range.1 hi
      exact mul_le_mul (hle _ (by omega)) (ih _ (by omega)) (h.nonneg hu _)
        ((hu _).trans (hle _ (by omega)))

theorem sum_two (n : ℕ) : ∑ i ∈ range n, (2 : ℚ) ^ (n - 1 - i) = 2 ^ n - 1 := by
  rw [Finset.sum_range_reflect (fun i => (2 : ℚ) ^ i) n, geom_sum_eq (by norm_num)]
  norm_num

theorem Rec.le_two_pow (h : Rec u L) (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (n : ℕ) :
    L n ≤ 2 ^ n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h n]
    have h1 : (n : ℚ) * u n ≤ n := mul_le_of_le_one_right (by positivity) (hu1 n)
    have h2 : ∑ i ∈ range n, u (i + 1) * L (n - 1 - i) ≤
        ∑ i ∈ range n, ((2 : ℚ) ^ (n - 1 - i) - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have := Finset.mem_range.1 hi
      exact (mul_le_of_le_one_left (h.nonneg hu _) (hu1 _)).trans (ih _ (by omega))
    rw [Finset.sum_sub_distrib, sum_two] at h2
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h2
    linarith

/-- Beyond the largest part `r`, each value is at most the sum of the `r` preceding ones. -/
theorem Rec.le_sum (h : Rec u L) (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) {r : ℕ}
    (hr : ∀ i, r < i → u i = 0) {n : ℕ} (hn : r < n) : L n ≤ ∑ i ∈ range r, L (n - 1 - i) := by
  rw [h n, hr n hn, mul_zero, zero_add]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hn.le)]
  · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (h.nonneg hu _) (hu1 _)
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [hr _ (by omega), zero_mul]

theorem Rec.small (h : Rec u L) :
    L 1 = u 1 ∧ L 2 = 2 * u 2 + u 1 * L 1 ∧ L 3 = 3 * u 3 + u 1 * L 2 + u 2 * L 1 ∧
      L 4 = 4 * u 4 + u 1 * L 3 + u 2 * L 2 + u 3 * L 1 := by
  have h0 : L 0 = 0 := by rw [h 0]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h 1
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, h0, Nat.cast_one, one_mul, mul_zero,
      zero_add, add_zero, Nat.sub_self] using this
  · have := h 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0] at this
    norm_num [h0] at this; exact this
  · have := h 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0] at this
    norm_num [h0] at this; linarith
  · have := h 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0] at this
    norm_num [h0] at this; linarith

end

/-! ### The Lucas numbers, that is, parts one and two -/

/-- The indicator function of `{1, 2}`. -/
def uQ (i : ℕ) : ℚ := if i = 1 ∨ i = 2 then 1 else 0

theorem uQ_nonneg (i : ℕ) : 0 ≤ uQ i := by unfold uQ; split_ifs <;> norm_num

theorem luc_rec {l : ℕ → ℚ} (h : Rec uQ l) {n : ℕ} (hn : 1 ≤ n) : l (n + 2) = l (n + 1) + l n := by
  rw [h (n + 2), Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [uQ, show n ≠ 0 by omega]; ring
  · intro i _; simp [uQ]

theorem luc_small {l : ℕ → ℚ} (h : Rec uQ l) :
    l 1 = 1 ∧ l 2 = 3 ∧ l 3 = 4 ∧ l 4 = 7 ∧ l 5 = 11 ∧ l 6 = 18 := by
  obtain ⟨h1, h2, -, -⟩ := h.small
  have h3 := luc_rec h (n := 1) le_rfl
  have h4 := luc_rec h (n := 2) (by norm_num)
  have h5 := luc_rec h (n := 3) (by norm_num)
  have h6 := luc_rec h (n := 4) (by norm_num)
  norm_num [uQ] at h1 h2 h3 h4 h5 h6
  rw [h1] at h2
  norm_num at h2
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem luc_le {l : ℕ → ℚ} (h : Rec uQ l) {m : ℕ} (hm : 5 ≤ m) : l m ≤ 2 ^ m - 4 * m := by
  obtain ⟨-, -, -, -, h5, h6⟩ := luc_small h
  have : ∀ m, 5 ≤ m → l m ≤ 2 ^ m - 4 * m ∧ l (m + 1) ≤ 2 ^ (m + 1) - 4 * (m + 1 : ℕ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [h5, h6]; norm_num
    | succ m hm ih =>
      refine ⟨ih.2, ?_⟩
      rw [luc_rec h (by omega : 1 ≤ m)]
      have e : (2 : ℚ) ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ m + 2 ^ m := by ring
      have : (32 : ℚ) ≤ 2 ^ m := by
        calc (32 : ℚ) = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
      have h7 : (5 : ℚ) ≤ m := by exact_mod_cast hm
      have := ih.1
      have := ih.2
      push_cast at *
      linarith
  exact (this m hm).1

/-! ### Comparison with the growth of avoiding strings -/

/-- What is used about the number of linear strings that avoid two words of length `k`. -/
structure Growth (k : ℕ) (N : ℕ → ℚ) : Prop where
  short : ∀ n < k, N n = 2 ^ n
  step : ∀ n, k ≤ n + 1 → 2 * N n ≤ N (n + 1) + 2 * N (n + 1 - k)
  nonneg : ∀ n, 0 ≤ N n

section
variable {k : ℕ} {N : ℕ → ℚ}

theorem iter {lam : ℚ} (hlam : 0 ≤ lam) {n : ℕ} (h : ∀ i < n, lam * N i ≤ N (i + 1)) :
    ∀ d ≤ n, lam ^ d * N (n - d) ≤ N n := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro hd
    have h1 := h (n - (d + 1)) (by omega)
    rw [show n - (d + 1) + 1 = n - d by omega] at h1
    calc lam ^ (d + 1) * N (n - (d + 1)) = lam ^ d * (lam * N (n - (d + 1))) := by ring
      _ ≤ lam ^ d * N (n - d) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ N n := ih (by omega)

theorem Growth.ratio (G : Growth k N) {lam : ℚ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (hk : 1 ≤ k)
    (h : 2 ≤ (2 - lam) * lam ^ (k - 1)) (n : ℕ) : lam * N n ≤ N (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge (n + 1) k with h1 | h1
    · rw [G.short _ h1, G.short _ (by omega), pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    · have h3 := iter h0 ih (k - 1) (by omega)
      have h4 := G.step n h1
      rw [show n + 1 - k = n - (k - 1) by omega] at h4
      have h5 := mul_le_mul_of_nonneg_right h (G.nonneg (n - (k - 1)))
      have h6 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h2)
      linarith

theorem Growth.nine (G : Growth k N) (hk : 5 ≤ k) (n : ℕ) : 9 / 5 * N n ≤ N (n + 1) := by
  refine G.ratio (by norm_num) (by norm_num) (by omega) ?_ n
  have : (9 / 5 : ℚ) ^ 4 ≤ (9 / 5) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at *
  linarith

theorem Growth.fifteen (G : Growth k N) (hk : 6 ≤ k) (n : ℕ) : 15 / 8 * N n ≤ N (n + 1) := by
  refine G.ratio (by norm_num) (by norm_num) (by omega) ?_ n
  have : (15 / 8 : ℚ) ^ 5 ≤ (15 / 8) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at *
  linarith

theorem Growth.block5 (G : Growth 5 N) {m : ℕ} (hm : 5 ≤ m) : 16 * N (m - 5) ≤ N m := by
  have h := iter (N := N) (lam := 9 / 5) (by norm_num) (fun i (_ : i < m) => G.nine le_rfl i) 5 hm
  have := G.nonneg (m - 5)
  norm_num at h
  linarith

theorem Growth.block (G : Growth k N) (hk : 6 ≤ k) {m : ℕ} (hm : k ≤ m) :
    8 * ((k : ℚ) - 1) * N (m - k) ≤ N m := by
  have h := iter (N := N) (lam := 15 / 8) (by norm_num) (fun i (_ : i < m) => G.fifteen hk i) k hm
  have h1 : 8 * ((k : ℚ) - 1) ≤ (15 / 8) ^ k := by
    clear h hm G
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : (6 : ℚ) ≤ k := by exact_mod_cast hk
      rw [pow_succ]; push_cast
      linarith
  exact (mul_le_mul_of_nonneg_right h1 (G.nonneg _)).trans h

theorem Growth.luc (G : Growth k N) (hk : 5 ≤ k) {l : ℕ → ℚ} (h : Rec uQ l) {m : ℕ} (hm : 4 ≤ m) :
    2 * l m ≤ N m := by
  obtain ⟨-, -, -, h4, h5, -⟩ := luc_small h
  have e4 : N 4 = 16 := by rw [G.short 4 (by omega)]; norm_num
  have : ∀ m, 4 ≤ m → 2 * l m ≤ N m ∧ 2 * l (m + 1) ≤ N (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have := G.nine hk 4
      norm_num [h4, h5, e4] at *
      linarith
    | succ m hm ih =>
      refine ⟨ih.2, ?_⟩
      rw [luc_rec h (by omega : 1 ≤ m)]
      have h1 := G.nine hk m
      have h2 := G.nine hk (m + 1)
      have := G.nonneg m
      have := G.nonneg (m + 1)
      linarith [ih.1, ih.2]
  exact (this m hm).1

theorem sum_pow (n r : ℕ) (hr : r ≤ n + 1) :
    ∑ i ∈ range r, (2 : ℚ) ^ (n - i) = 2 ^ (n + 1) - 2 ^ (n + 1 - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega), show n + 1 - r = (n - r) + 1 by omega,
      show n + 1 - (r + 1) = n - r by omega]
    ring

theorem Growth.sum_le (G : Growth k N) (hk : 5 ≤ k) {m : ℕ} (hm : k ≤ m + 1) :
    ∑ i ∈ range (k - 3), N (m - 1 - i) ≤ N m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k - 1 + d := ⟨m - (k - 1), by omega⟩
  clear hm
  induction d with
  | zero =>
    rw [add_zero, G.short (k - 1) (by omega),
      Finset.sum_congr rfl (g := fun i => (2 : ℚ) ^ (k - 2 - i)) fun i hi => by
        rw [show k - 1 - 1 - i = k - 2 - i by omega]; exact G.short _ (by omega),
      sum_pow _ _ (by omega), show k - 2 + 1 = k - 1 by omega]
    linarith [show (0 : ℚ) ≤ 2 ^ (k - 1 - (k - 3)) by positivity]
  | succ d ih =>
    set m := k - 1 + d with hm
    rw [show k - 1 + (d + 1) = m + 1 by omega]
    have h1 := Finset.sum_range_succ (fun i => N (m - i)) (k - 3)
    rw [Finset.sum_range_succ', Finset.sum_congr rfl (g := fun i => N (m - 1 - i)) fun i _ => by
      rw [show m - (i + 1) = m - 1 - i by omega]] at h1
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at h1 ⊢
    have h2 := G.step m (by omega)
    have h3 := G.nine hk (m + 1 - k)
    have h4 := G.nine hk (m + 1 - k + 1)
    rw [show m + 1 - k + 1 + 1 = m - (k - 3) by omega] at h4
    have := G.nonneg (m + 1 - k)
    linarith

theorem Growth.rec_le (G : Growth k N) (hk : 5 ≤ k) {u L : ℕ → ℚ} (h : Rec u L)
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (hr : ∀ i, k - 3 < i → u i = 0) (n : ℕ) :
    L n ≤ N n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n k with h1 | h1
    · rw [G.short n h1]; linarith [h.le_two_pow hu hu1 n]
    · refine (h.le_sum hu hu1 hr (by omega)).trans
        ((Finset.sum_le_sum fun i hi => ih _ (by omega)).trans (G.sum_le hk (by omega)))

/-- The inequality of Section 7 for circles at least as long as the words. -/
theorem Growth.long (G : Growth k N) (hk : 5 ≤ k) {u L l : ℕ → ℚ} (h : Rec u L) (hl : Rec uQ l)
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (hr : ∀ i, k - 3 < i → u i = 0) {m : ℕ}
    (hm : k ≤ m) {T : ℚ} (hT : N m ≤ T + 2 * ((k : ℚ) - 1) * N (m - k)) : L m + l m ≤ 2 * T := by
  have h1 := G.luc hk hl (m := m) (by omega)
  rcases Nat.lt_or_ge 5 k with h5 | h5
  · have h2 := G.rec_le hk h hu hu1 hr m
    have h3 := G.block h5 hm
    linarith
  · obtain rfl : k = 5 := by omega
    have h2 : L m ≤ l m := h.mono hl hu (fun i hi => by
      by_cases h : i = 1 ∨ i = 2
      · simpa [uQ, h] using hu1 i
      · rw [hr i (by omega)]; exact uQ_nonneg i) m
    have h3 := G.block5 hm
    norm_num at hT
    linarith

end

end Connected.AliceBob.Logs
