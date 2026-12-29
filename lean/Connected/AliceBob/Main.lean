import Connected.AliceBob.Factor
import Connected.AliceBob.Const
import Connected.AliceBob.Long
import Connected.AliceBob.Short
import Connected.AliceBob.Logs

/-!
# Alice and Bob: the main theorems

Theorem 2.1 is `winner`, `fair` and `least_threshold`, with `index_eq_iff` for the case division.
Theorem 2.2 is `half_fair` and `half`.
-/

namespace Connected.AliceBob

open PowerSeries

variable {A B : List Bool}

/-! ### Self-overlaps and the index -/

/-- A finite binary fraction exceeds another if its digit is larger at the first difference. -/
theorem tail_lt (f : ℕ → ℚ) (hf : ∀ i, f i ≤ 1) (j k : ℕ) (hjk : j < k) :
    ∑ i ∈ Finset.Ico (j + 1) k, f i / 2 ^ i < 1 / 2 ^ j := by
  have key : ∀ m, ∑ i ∈ Finset.Ico (j + 1) (j + 1 + m), f i / 2 ^ i
      ≤ 1 / 2 ^ j - 1 / 2 ^ (j + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      have : f (j + 1 + m) / 2 ^ (j + 1 + m) ≤ 1 / 2 ^ (j + 1 + m) := by
        gcongr; exact hf _
      have e : (1 : ℚ) / 2 ^ (j + m) = 2 * (1 / 2 ^ (j + 1 + m)) := by
        rw [show j + 1 + m = j + m + 1 by omega, pow_succ]; field_simp
      have e' : (1 : ℚ) / 2 ^ (j + (m + 1)) = 1 / 2 ^ (j + 1 + m) := by
        rw [show j + (m + 1) = j + 1 + m by omega]
      rw [e']; linarith
  have := key (k - (j + 1))
  rw [show j + 1 + (k - (j + 1)) = k by omega] at this
  have hp : (0 : ℚ) < 1 / 2 ^ (j + (k - (j + 1))) := by positivity
  linarith

theorem ov_nonneg (U V : List Bool) (i : ℕ) : 0 ≤ ov U V i := by unfold ov; split <;> norm_num
theorem ov_le_one (U V : List Bool) (i : ℕ) : ov U V i ≤ 1 := by unfold ov; split <;> norm_num

theorem index_lt_of_first (h : Pair A B) {j : ℕ} (hj : FirstShift A B j) : index B < index A := by
  have hjk : j < A.length := hj.self.2.1
  have split : ∀ U : List Bool, U.length = A.length → index U =
      ∑ i ∈ Finset.range j, ov U U i / 2 ^ i + ov U U j / 2 ^ j
        + ∑ i ∈ Finset.Ico (j + 1) A.length, ov U U i / 2 ^ i := by
    intro U hU
    rw [index, hU, ← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ (by omega)]
  rw [split A rfl, split B h.len.symm]
  have e : ∑ i ∈ Finset.range j, ov A A i / 2 ^ i = ∑ i ∈ Finset.range j, ov B B i / 2 ^ i :=
    Finset.sum_congr rfl fun i hi => by
      have := hj.before i (Finset.mem_range.1 hi)
      simp only [ov, this]
  have a1 : ov A A j = 1 := by simp [ov, hj.self]
  have b0 : ov B B j = 0 := by simp [ov, hj.other]
  have t := tail_lt (ov B B) (ov_le_one B B) j A.length hjk
  have t' : 0 ≤ ∑ i ∈ Finset.Ico (j + 1) A.length, ov A A i / 2 ^ i :=
    Finset.sum_nonneg fun i _ => div_nonneg (ov_nonneg _ _ _) (by positivity)
  rw [e, a1, b0, zero_div]
  linarith

/-- Either the self-overlaps agree, or there is a first shift at which they differ. -/
theorem trichotomy (_ : Pair A B) : (∀ i, Overlap A A i ↔ Overlap B B i) ∨
    (∃ j, FirstShift A B j) ∨ ∃ j, FirstShift B A j := by
  by_cases H : ∀ i, Overlap A A i ↔ Overlap B B i
  · exact Or.inl H
  · right
    push Not at H
    classical
    have hj := Nat.find_spec H
    have hb : ∀ i < Nat.find H, (Overlap A A i ↔ Overlap B B i) := fun i hi => by
      have := Nat.find_min H hi
      tauto
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, h1, h2, hb⟩
    · exact Or.inr ⟨_, h2, h1, fun i hi => (hb i hi).symm⟩

theorem Pair.symm (h : Pair A B) : Pair B A := ⟨h.len.symm, h.len ▸ h.two, h.ne.symm⟩

theorem index_eq_of (h : Pair A B) (H : ∀ i, Overlap A A i ↔ Overlap B B i) :
    index A = index B := by
  unfold index
  rw [h.len]
  exact Finset.sum_congr rfl fun i _ => by simp only [ov, H i]

/-- The indices agree if and only if the self-overlap polynomials do. -/
theorem index_eq_iff (h : Pair A B) :
    index A = index B ↔ ∀ i, Overlap A A i ↔ Overlap B B i := by
  refine ⟨fun e => ?_, index_eq_of h⟩
  rcases trichotomy h with H | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact H
  · exact absurd e (index_lt_of_first h hj).ne'
  · exact absurd e (index_lt_of_first h.symm hj).ne

theorem exists_first (h : Pair A B) (hi : index B < index A) : ∃ j, FirstShift A B j := by
  rcases trichotomy h with H | hj | ⟨j, hj⟩
  · exact absurd (index_eq_of h H) hi.ne'
  · exact hj
  · exact absurd (index_lt_of_first h.symm hj) hi.le.not_gt

/-! ### The likelier winner -/

theorem C_eq_of (H : ∀ i, Overlap A A i ↔ Overlap B B i) : C A A = C B B := by
  ext i; simp only [C, coeff_mk, ov, H i]

theorem cnt_eq_of (h : Pair A B) (H : ∀ i, Overlap A A i ↔ Overlap B B i) (n : ℕ) :
    cntA A B n = cntB A B n := by
  obtain ⟨φ, ψ, g, G⟩ := gfData h
  obtain ⟨p, q, V, R⟩ := retData h
  obtain ⟨J, -, DJ, -⟩ := positive_factor h G R
  have := G.diff h (j := 0) (F := 0) (by rw [C_eq_of H]; simp) DJ
  rw [zero_mul, zero_mul, zero_mul, mul_zero, sub_eq_zero] at this
  have := congrArg (coeff n) this
  simp only [serA, serB, coeff_mk] at this
  exact_mod_cast this.symm

/-- `a - b = t ^ j F`. -/
theorem exists_F {j : ℕ} (hj : FirstShift A B j) :
    ∃ F : ℚ⟦X⟧, C A A - C B B = X ^ j * F ∧ constantCoeff F = 1 := by
  have d : X ^ j ∣ C A A - C B B := by
    rw [X_pow_dvd_iff]
    intro i hi
    simp only [C, map_sub, coeff_mk, ov, hj.before i hi, sub_self]
  obtain ⟨F, hF⟩ := d
  refine ⟨F, hF, ?_⟩
  have := congrArg (coeff j) hF
  rw [← coeff_zero_eq_constantCoeff_apply]
  rw [show coeff j (X ^ j * F) = coeff 0 F by simpa using coeff_X_pow_mul F j 0] at this
  rw [← this]
  simp [C, ov, hj.self, hj.other]

theorem coeff_cnt (n : ℕ) : coeff n (serB A B - serA A B) = (cntB A B n : ℚ) - cntA A B n := by
  simp [serA, serB]

theorem le_coeff_mul {M K : ℚ⟦X⟧} (hM : Pos M) (hK : Nonneg K) (cK : constantCoeff K = 1) (m : ℕ) :
    coeff m M ≤ coeff m (M * K) := by
  have hm : (m, 0) ∈ Finset.HasAntidiagonal.antidiagonal m := by simp
  have := Finset.single_le_sum (f := fun i : ℕ × ℕ => coeff i.1 M * coeff i.2 K)
    (fun i _ => mul_nonneg (hM i.1).le (hK i.2)) hm
  rw [coeff_mul]
  simpa [cK] using this

/-- The counts in Theorem 2.1. -/
theorem counts (h : Pair A B) {j : ℕ} (hj : FirstShift A B j) :
    (∀ n < A.length + j, cntA A B n = cntB A B n) ∧
    cntB A B (A.length + j) = cntA A B (A.length + j) + 1 ∧
    ∀ n ≥ A.length + j, cntA A B n < cntB A B n := by
  obtain ⟨φ, ψ, g, G⟩ := gfData h
  obtain ⟨p, q, V, R⟩ := retData h
  obtain ⟨J, cJ, DJ, J0, L0, -, -⟩ := positive_factor h G R
  obtain ⟨F, hF, cF⟩ := exists_F hj
  have D := G.diff h hF DJ
  have P := factor_pos h hj F hF
  have cZ := const_Z (A := A) (B := B) h.two
  have cL : constantCoeff (J * (Z A B * g)) = 1 := by simp [cJ, cZ, G.cg]
  have cM : constantCoeff (F * E A B * (Z A B)⁻¹ ^ 2) = 1 := by simp [cF, E, constC, cZ]
  have low := le_coeff_mul P (J0.mul L0) cL
  generalize F * E A B * (Z A B)⁻¹ ^ 2 = M at D P cM low
  generalize J * (Z A B * g) = K at D cL low
  have co : ∀ m, coeff m (M * K) = cntB A B (A.length + j + m) - cntA A B (A.length + j + m) :=
    fun m => by rw [← coeff_cnt, D, add_comm (A.length + j) m, coeff_X_pow_mul]
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · have : coeff n (serB A B - serA A B) = 0 := by
      rw [D, coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [coeff_cnt, sub_eq_zero] at this
    exact_mod_cast this.symm
  · have := co 0
    rw [add_zero, coeff_zero_eq_constantCoeff_apply, map_mul, cL, cM] at this
    have : (cntB A B (A.length + j) : ℚ) = cntA A B (A.length + j) + 1 := by linarith
    exact_mod_cast this
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 := co m
    have h2 := low m
    have h3 := P m
    have : (cntA A B (A.length + j + m) : ℚ) < cntB A B (A.length + j + m) := by linarith
    exact_mod_cast this

/-- Theorem 2.1, equal self-overlaps. -/
theorem fair (h : Pair A B) (H : ∀ i, Overlap A A i ↔ Overlap B B i) (n : ℕ) :
    winA A B n = winB A B n := by
  rw [winA, winB, cnt_eq_of h H]

/-- Theorem 2.1, unequal self-overlaps. -/
theorem winner (h : Pair A B) {j : ℕ} (hj : FirstShift A B j) :
    (∀ n < A.length + j, winB A B n - winA A B n = 0) ∧
    winB A B (A.length + j) - winA A B (A.length + j) = 1 / 2 ^ (A.length + j) ∧
    ∀ n ≥ A.length + j, 1 / 2 ^ n ≤ winB A B n - winA A B n := by
  obtain ⟨h1, h2, h3⟩ := counts h hj
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · rw [winA, winB, h1 n hn, sub_self]
  · rw [winA, winB, h2]; push_cast; ring
  · rw [winA, winB, ← sub_div]
    gcongr
    have : cntA A B n + 1 ≤ cntB A B n := h3 n hn
    have : (cntA A B n : ℚ) + 1 ≤ cntB A B n := by exact_mod_cast this
    linarith

/-! ### The larger winning probability -/

theorem mem_strings {n : ℕ} {x : List Bool} : x ∈ strings n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [strings]
  | succ n ih =>
    simp only [strings, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [hy]
    · intro hx
      have hne : x ≠ [] := by rintro rfl; simp at hx
      have e := List.dropLast_append_getLast hne
      have l : x.dropLast.length = n := by simp [hx]
      cases hb : x.getLast hne
      · left; exact ⟨_, l, by rw [hb] at e; exact e⟩
      · right; exact ⟨_, l, by rw [hb] at e; exact e⟩

theorem card_strings (n : ℕ) : (strings n).card = 2 ^ n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
      Finset.card_image_of_injective, ih, pow_succ]
    · ring
    · intro x y; simp
    · intro x y; simp
    · rw [Finset.disjoint_left]
      rintro x hx hy
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hy
      simp at hz

/-- Wins of either player are fewer than all strings when some string gives a tie. -/
theorem cnt_add_lt {n : ℕ} {x : List Bool} (hx : x.length = n) (ht : occ A x = occ B x) :
    cntA A B n + cntB A B n < 2 ^ n := by
  rw [← card_strings, cntA, cntB, ← Finset.card_union_of_disjoint]
  · apply Finset.card_lt_card
    refine ⟨fun y hy => ?_, fun hs => ?_⟩
    · rcases Finset.mem_union.1 hy with h | h <;> exact (Finset.mem_filter.1 h).1
    · rcases Finset.mem_union.1 (hs (mem_strings.2 hx)) with h | h <;>
        have := (Finset.mem_filter.1 h).2 <;> omega
  · rw [Finset.disjoint_left]
    intro y h1 h2
    have := (Finset.mem_filter.1 h1).2
    have := (Finset.mem_filter.1 h2).2
    omega

/-- A word read in `x` consists of letters of `x`, read in order. -/
theorem occ_eq_zero {U x : List Bool} (H : ∀ i, i + U.length ≤ x.length →
    (x.drop i).take U.length ≠ U) : occ U x = 0 := by
  rw [occ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨h1, h2⟩
  exact H i h2 h1

theorem occ_replicate {U : List Bool} {n : ℕ} {b : Bool} (H : U ≠ List.replicate U.length b) :
    occ U (List.replicate n b) = 0 := by
  apply occ_eq_zero
  intro i hi e
  apply H
  rw [List.length_replicate] at hi
  rw [List.drop_replicate, List.take_replicate] at e
  conv_lhs => rw [← e]
  congr 1; omega

/-- The alternating string of length `n`. -/
def alt (n : ℕ) : List Bool := (List.range n).map fun i => i % 2 == 0

theorem occ_alt {U : List Bool} {n : ℕ} {b : Bool} (h2 : 2 ≤ U.length)
    (H : U = List.replicate U.length b) : occ U (alt n) = 0 := by
  apply occ_eq_zero
  intro i hi e
  simp only [alt, List.length_map, List.length_range] at hi
  have g : ∀ r < U.length, (alt n)[i + r]? = some b := by
    intro r hr
    have : ((alt n).drop i |>.take U.length)[r]? = U[r]? := by rw [e]
    rw [List.getElem?_take_of_lt hr, List.getElem?_drop] at this
    rw [this, H, List.getElem?_replicate]; simp [hr]
  have g0 := g 0 (by omega)
  have g1 := g 1 (by omega)
  simp only [alt, List.getElem?_map] at g0 g1
  rw [List.getElem?_range (by omega)] at g0 g1
  simp only [Option.map_some, Option.some.injEq] at g0 g1
  rw [← g1] at g0
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have : (i + 1) % 2 = 1 := by omega
    simp [h, this] at g0
  · have : (i + 1) % 2 = 0 := by omega
    simp [h, this] at g0

theorem exists_tie (h : Pair A B) (n : ℕ) : ∃ x : List Bool, x.length = n ∧ occ A x = occ B x := by
  by_cases h0 : A = List.replicate A.length false ∨ B = List.replicate B.length false
  · by_cases h1 : A = List.replicate A.length true ∨ B = List.replicate B.length true
    · refine ⟨alt n, by simp [alt], ?_⟩
      have two' : 2 ≤ B.length := h.len ▸ h.two
      have nA : ¬ (A = List.replicate A.length false ∧ A = List.replicate A.length true) := by
        rintro ⟨e1, e2⟩
        have := e1.symm.trans e2
        rw [List.replicate_inj] at this
        rcases this.2 with h' | h'
        · have := h.two; omega
        · simp at h'
      have nB : ¬ (B = List.replicate B.length false ∧ B = List.replicate B.length true) := by
        rintro ⟨e1, e2⟩
        have := e1.symm.trans e2
        rw [List.replicate_inj] at this
        rcases this.2 with h' | h'
        · omega
        · simp at h'
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd ⟨h0, h1⟩ nA
      · rw [occ_alt h.two h0, occ_alt two' h1]
      · rw [occ_alt h.two h1, occ_alt two' h0]
      · exact absurd ⟨h0, h1⟩ nB
    · push Not at h1
      exact ⟨List.replicate n true, by simp, by rw [occ_replicate h1.1, occ_replicate h1.2]⟩
  · push Not at h0
    exact ⟨List.replicate n false, by simp, by rw [occ_replicate h0.1, occ_replicate h0.2]⟩

theorem winB_lt_half {n : ℕ} (H : 2 * cntB A B n < 2 ^ n) : winB A B n < 1 / 2 := by
  rw [winB, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have : (2 * cntB A B n : ℚ) < 2 ^ n := by exact_mod_cast H
  linarith

/-- Theorem 2.2(a). -/
theorem half_fair (h : Pair A B) (H : ∀ i, Overlap A A i ↔ Overlap B B i) (n : ℕ) :
    winA A B n = winB A B n ∧ winB A B n < 1 / 2 := by
  refine ⟨fair h H n, winB_lt_half ?_⟩
  obtain ⟨x, hx, ht⟩ := exists_tie h n
  have := cnt_add_lt hx ht
  rw [cnt_eq_of h H] at this
  omega

/-- A constant word overlaps itself at every shift. -/
theorem not_constant_right (h : Pair A B) {j : ℕ} (hj : FirstShift A B j) : ¬ Constant B := by
  rintro ⟨b, hb⟩
  apply hj.other
  refine ⟨hj.self.1, h.len ▸ hj.self.2.1, ?_⟩
  rw [hb, List.length_replicate, List.drop_replicate, List.take_replicate]
  congr 1; omega

theorem two_cntB_lt (h : Pair A B) {j : ℕ} (hj : FirstShift A B j) (n : ℕ) :
    2 * cntB A B n < 2 ^ n := by
  by_cases hA : Constant A
  · exact const h hj hA n
  have hB := not_constant_right h hj
  by_cases h2 : Overlap A A 2
  · by_cases hk : A.length ≤ 11
    · exact short h hj hA hB (Or.inr ⟨hk, h2⟩) n
    · exact long h hj hA hB (by omega) (fun _ => by omega) n
  · by_cases hk : A.length ≤ 9
    · exact short h hj hA hB (Or.inl hk) n
    · exact long h hj hA hB (by omega) (fun h' => absurd h' h2) n

/-- Theorem 2.2(b). -/
theorem half (h : Pair A B) {j : ℕ} (hj : FirstShift A B j) :
    (∀ n < A.length + j, winA A B n = winB A B n ∧ winB A B n < 1 / 2) ∧
    ∀ n ≥ A.length + j, winA A B n < winB A B n ∧ winB A B n < 1 / 2 := by
  obtain ⟨h1, -, h3⟩ := counts h hj
  refine ⟨fun n hn => ⟨by rw [winA, winB, h1 n hn], winB_lt_half (two_cntB_lt h hj n)⟩,
    fun n hn => ⟨?_, winB_lt_half (two_cntB_lt h hj n)⟩⟩
  rw [winA, winB]
  gcongr
  exact h3 n hn

/-! ### The least uniform threshold -/

/-- `0 1^(k-2) 0`. -/
def wordA (m : ℕ) : List Bool := false :: (List.replicate m true ++ [false])

/-- `0 1^(k-1)`. -/
def wordB (m : ℕ) : List Bool := false :: (List.replicate m true ++ [true])

theorem wordB_eq (m : ℕ) : wordB m = false :: List.replicate (m + 1) true := by
  rw [wordB, List.replicate_succ']

theorem word_pair (m : ℕ) : Pair (wordA m) (wordB m) :=
  ⟨by simp [wordA, wordB], by simp [wordA], by simp [wordA, wordB]⟩

theorem word_first (m : ℕ) : FirstShift (wordA m) (wordB m) (m + 1) := by
  have hB : ∀ i, ¬ Overlap (wordB m) (wordB m) i := by
    rintro i ⟨h1, h2, h3⟩
    rw [wordB_eq] at h2 h3
    simp only [List.length_cons, List.length_replicate] at h2 h3
    obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, m + 1 + 1 - (i + 1) = r + 1 := ⟨m - i, by omega⟩
    rw [List.drop_succ_cons, List.drop_replicate, hr, List.take_succ_cons,
      show m + 1 - i = r + 1 by omega, List.replicate_succ] at h3
    simp at h3
  refine ⟨⟨by omega, by simp [wordA], ?_⟩, hB _, fun i hi => iff_of_false ?_ (hB i)⟩
  · simp [wordA]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have e : (wordA m).drop (i + 1) = List.replicate (m - i) true ++ [false] := by
      rw [wordA, List.drop_succ_cons, List.drop_append_of_le_length (by simp; omega),
        List.drop_replicate]
    obtain ⟨r, hr⟩ : ∃ r, m - i = r + 1 := ⟨m - i - 1, by omega⟩
    have l : (wordA m).length - (i + 1) = r + 2 := by simp [wordA]; omega
    rw [e, hr, l, wordA, List.replicate_succ, List.take_succ_cons] at h3
    simp at h3

/-- Theorem 2.1, last sentence. -/
theorem least_threshold {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    (∀ A B : List Bool, A.length = k → B.length = k → index B < index A →
      ∀ n ≥ N, winA A B n < winB A B n) ↔ 2 * k - 1 ≤ N := by
  constructor
  · intro H
    by_contra hN
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hp := word_pair m
    have hf := word_first m
    have := H (wordA m) (wordB m) (by simp [wordA]) (by simp [wordB])
      (index_lt_of_first hp hf) (2 * m + 2) (by omega)
    have e := ((half hp hf).1 (2 * m + 2) (by simp [wordA]; omega)).1
    exact this.ne e
  · intro hN A B hA hB hi n hn
    have hp : Pair A B := ⟨hA.trans hB.symm, hA ▸ hk, by rintro rfl; exact lt_irrefl _ hi⟩
    obtain ⟨j, hj⟩ := exists_first hp hi
    exact ((half hp hj).2 n (by have := hj.self.2.1; omega)).1

/-! ### Numbers quoted in the paper -/

/-- Remark 2.3. -/
theorem remark_three : winA [false, false] [false, true] 3 = 1 / 4 ∧
    winB [false, false] [false, true] 3 = 3 / 8 ∧
    (((strings 3).filter fun x => occ [false, false] x = occ [false, true] x).card : ℚ) / 2 ^ 3 = 3 / 8 := by
  have h1 : cntA [false, false] [false, true] 3 = 2 := by decide +kernel
  have h2 : cntB [false, false] [false, true] 3 = 3 := by decide +kernel
  have h3 : ((strings 3).filter fun x => occ [false, false] x = occ [false, true] x).card = 3 := by
    decide +kernel
  rw [winA, winB, h1, h2, h3]; norm_num

/-- Remark 2.4. -/
theorem remark_mono : winB [false, true, false] [false, true, true] 7 = 51 / 128 ∧
    winB [false, true, false] [false, true, true] 8 = 50 / 128 := by
  have h1 : cntB [false, true, false] [false, true, true] 7 = 51 := by decide +kernel
  have h2 : cntB [false, true, false] [false, true, true] 8 = 100 := by decide +kernel
  rw [winB, winB, h1, h2]; norm_num

end Connected.AliceBob
