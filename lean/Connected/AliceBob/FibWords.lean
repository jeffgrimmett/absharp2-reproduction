import Connected.AliceBob.Defs

/-!
# Overlaps of words as facts on letters

A word of length `k` is given here by a function `u : ℕ → Bool`, of which only the values below `k`
matter. `P u v k i` states that `u` overlaps `v` at shift `i`. An overlap is inherited by each pair
of windows of the two words, and the implications between overlaps at small shifts are therefore
consequences of a finite check on windows of eight letters.
-/

namespace Connected.AliceBob.Fib

set_option linter.unusedSectionVars false

/-- The overlap at shift `i` of two words of length `k`, as a fact on letters. -/
def P (u v : ℕ → Bool) (k i : ℕ) : Prop := ∀ r, r + i < k → u (r + i) = v r

/-- The word is not constant. -/
def NC (u : ℕ → Bool) (k : ℕ) : Prop := ∃ r, r + 1 < k ∧ u r ≠ u (r + 1)

/-- The two words have the same self-overlaps. -/
def Same (u v : ℕ → Bool) (k : ℕ) : Prop := ∀ i, 1 ≤ i → i < k → (P u u k i ↔ P v v k i)

theorem Same.symm {u v : ℕ → Bool} {k : ℕ} (h : Same u v k) : Same v u k :=
  fun i h1 h2 => (h i h1 h2).symm

variable {u v : ℕ → Bool} {k : ℕ}

theorem comp_left {i h : ℕ} (hc : P u v k i) (hd : P v u k h) : P u u k (i + h) := by
  intro r hr
  have h1 := hc (r + h) (by omega)
  have h2 := hd r (by omega)
  rw [← h2, ← h1]; congr 1; omega

theorem comp_right {i h : ℕ} (hc : P u v k i) (hd : P v u k h) : P v v k (i + h) := by
  rw [add_comm]; exact comp_left hd hc

/-! ### Windows coded by natural numbers -/

/-- The window of `K` letters from place `m`, the letter in place `m + t` being bit `t`. -/
def code (u : ℕ → Bool) (m K : ℕ) : ℕ := Nat.ofBits (fun t : Fin K => u (m + t))

theorem code_lt (u : ℕ → Bool) (m K : ℕ) : code u m K < 2 ^ K := Nat.ofBits_lt_two_pow _

theorem testBit_code {m K t : ℕ} (h : t < K) : (code u m K).testBit t = u (m + t) := by
  simp [code, Nat.testBit_ofBits_lt _ _ h]

theorem testBit_code_ge {m K t : ℕ} (h : K ≤ t) : (code u m K).testBit t = false := by
  simp [code, Nat.testBit_ofBits_ge _ _ h]

theorem code_ov_iff {m K i : ℕ} : code u m K >>> i = code v m K % 2 ^ (K - i) ↔
    ∀ t, t + i < K → u (m + (t + i)) = v (m + t) := by
  constructor
  · intro h t ht
    have := congrArg (fun n => Nat.testBit n t) h
    simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow] at this
    rw [add_comm i t, testBit_code ht, testBit_code (by omega)] at this
    simpa [show t < K - i by omega] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    rw [add_comm i t]
    by_cases ht : t + i < K
    · rw [testBit_code ht, testBit_code (by omega), h t ht]
      simp [show t < K - i by omega]
    · rw [testBit_code_ge (by omega)]
      simp [show ¬ t < K - i by omega]

theorem code_ov {m K i : ℕ} (hm : m + K ≤ k) (h : P u v k i) :
    code u m K >>> i = code v m K % 2 ^ (K - i) := by
  rw [code_ov_iff]; intro t ht
  rw [← add_assoc]; exact h _ (by omega)

theorem code_const {m K : ℕ} (h : code u m K = 0 ∨ code u m K = 2 ^ K - 1) {t : ℕ}
    (ht : t + 1 < K) : u (m + t) = u (m + (t + 1)) := by
  rw [← testBit_code (u := u) (m := m) (show t < K by omega), ← testBit_code (u := u) (m := m) ht]
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]; simp; omega

/-- If each window of eight letters is constant then so is the word. -/
theorem const_of_windows (hk : 8 ≤ k)
    (h : ∀ m, m + 8 ≤ k → code u m 8 = 0 ∨ code u m 8 = 255) : ¬ NC u k := by
  rintro ⟨r, hr, hne⟩
  apply hne
  have := code_const (h (min r (k - 8)) (by omega)) (t := r - min r (k - 8)) (by omega)
  rw [show min r (k - 8) + (r - min r (k - 8)) = r by omega,
    show min r (k - 8) + (r - min r (k - 8) + 1) = r + 1 by omega] at this
  exact this

/-! ### The checks on eight letters

In `w1` to `w7`, the words `x`, `y` are windows of the two words. An overlap of `x` with `y` at shift
`i` reads `x >>> i = y % 2 ^ (8 - i)`. -/

/-- A word that is overlapped at shift `i` is determined by the overlap and its last `i` letters. -/
theorem split_word {x y i : ℕ} (hi : i ≤ 8) (hy : y < 256) (h : x >>> i = y % 2 ^ (8 - i)) :
    ∃ l < 2 ^ i, y = x >>> i + 2 ^ (8 - i) * l := by
  refine ⟨y / 2 ^ (8 - i), ?_, by rw [h, Nat.mod_add_div]⟩
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show 8 - i + i = 8 by omega]; exact hy

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem w1 {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : x >>> 3 = y % 2 ^ (8 - 3)) :
    y >>> 3 = x % 2 ^ (8 - 3) → x >>> 4 = y % 2 ^ (8 - 4) → y >>> 4 = x % 2 ^ (8 - 4) →
      x = 0 ∨ x = 255 := by
  have H : ∀ x < 256, ∀ l < 2 ^ 3, (x >>> 3 + 2 ^ (8 - 3) * l) >>> 3 = x % 2 ^ (8 - 3) →
      x >>> 4 = (x >>> 3 + 2 ^ (8 - 3) * l) % 2 ^ (8 - 4) →
      (x >>> 3 + 2 ^ (8 - 3) * l) >>> 4 = x % 2 ^ (8 - 4) → x = 0 ∨ x = 255 := by
    decide +kernel
  obtain ⟨l, hl, rfl⟩ := split_word (by norm_num) hy h
  exact H x hx l hl

theorem w2 {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : x >>> 2 = y % 2 ^ (8 - 2)) :
    y >>> 2 = x % 2 ^ (8 - 2) → x >>> 3 = y % 2 ^ (8 - 3) → x = 0 ∨ x = 255 := by
  have H : ∀ x < 256, ∀ l < 2 ^ 2, (x >>> 2 + 2 ^ (8 - 2) * l) >>> 2 = x % 2 ^ (8 - 2) →
      x >>> 3 = (x >>> 2 + 2 ^ (8 - 2) * l) % 2 ^ (8 - 3) → x = 0 ∨ x = 255 := by
    decide +kernel
  obtain ⟨l, hl, rfl⟩ := split_word (by norm_num) hy h
  exact H x hx l hl

theorem w3 {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : x >>> 2 = y % 2 ^ (8 - 2)) :
    y >>> 2 = x % 2 ^ (8 - 2) → x >>> 4 = y % 2 ^ (8 - 4) → x = y := by
  have H : ∀ x < 256, ∀ l < 2 ^ 2, (x >>> 2 + 2 ^ (8 - 2) * l) >>> 2 = x % 2 ^ (8 - 2) →
      x >>> 4 = (x >>> 2 + 2 ^ (8 - 2) * l) % 2 ^ (8 - 4) → x = (x >>> 2 + 2 ^ (8 - 2) * l) := by
    decide +kernel
  obtain ⟨l, hl, rfl⟩ := split_word (by norm_num) hy h
  exact H x hx l hl

theorem w4 {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : x >>> 2 = y % 2 ^ (8 - 2)) :
    y >>> 2 = x % 2 ^ (8 - 2) → x >>> 5 = y % 2 ^ (8 - 5) → x = 0 ∨ x = 255 := by
  have H : ∀ x < 256, ∀ l < 2 ^ 2, (x >>> 2 + 2 ^ (8 - 2) * l) >>> 2 = x % 2 ^ (8 - 2) →
      x >>> 5 = (x >>> 2 + 2 ^ (8 - 2) * l) % 2 ^ (8 - 5) → x = 0 ∨ x = 255 := by
    decide +kernel
  obtain ⟨l, hl, rfl⟩ := split_word (by norm_num) hy h
  exact H x hx l hl

theorem w5 {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : x >>> 2 = y % 2 ^ (8 - 2)) :
    x >>> 4 = y % 2 ^ (8 - 4) → x >>> 5 = y % 2 ^ (8 - 5) → x >>> 3 = y % 2 ^ (8 - 3) := by
  have H : ∀ x < 256, ∀ l < 2 ^ 2, x >>> 4 = (x >>> 2 + 2 ^ (8 - 2) * l) % 2 ^ (8 - 4) →
      x >>> 5 = (x >>> 2 + 2 ^ (8 - 2) * l) % 2 ^ (8 - 5) →
      x >>> 3 = (x >>> 2 + 2 ^ (8 - 2) * l) % 2 ^ (8 - 3) := by
    decide +kernel
  obtain ⟨l, hl, rfl⟩ := split_word (by norm_num) hy h
  exact H x hx l hl

theorem w6 {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : x >>> 2 = y % 2 ^ (8 - 2)) :
    y >>> 3 = x % 2 ^ (8 - 3) → x >>> 4 = y % 2 ^ (8 - 4) → x = 0 ∨ x = 255 := by
  have H : ∀ x < 256, ∀ l < 2 ^ 2, (x >>> 2 + 2 ^ (8 - 2) * l) >>> 3 = x % 2 ^ (8 - 3) →
      x >>> 4 = (x >>> 2 + 2 ^ (8 - 2) * l) % 2 ^ (8 - 4) → x = 0 ∨ x = 255 := by
    decide +kernel
  obtain ⟨l, hl, rfl⟩ := split_word (by norm_num) hy h
  exact H x hx l hl

theorem w7 {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : x >>> 2 = y % 2 ^ (8 - 2)) :
    y >>> 3 = x % 2 ^ (8 - 3) → y >>> 4 = x % 2 ^ (8 - 4) → x = 0 ∨ x = 255 := by
  have H : ∀ x < 256, ∀ l < 2 ^ 2, (x >>> 2 + 2 ^ (8 - 2) * l) >>> 3 = x % 2 ^ (8 - 3) →
      (x >>> 2 + 2 ^ (8 - 2) * l) >>> 4 = x % 2 ^ (8 - 4) → x = 0 ∨ x = 255 := by
    decide +kernel
  obtain ⟨l, hl, rfl⟩ := split_word (by norm_num) hy h
  exact H x hx l hl

/-! ### Overlaps that cannot occur together -/

section
variable (hk : 8 ≤ k)
include hk

theorem no_c3d3c4d4 (hu : NC u k) (h1 : P u v k 3) (h2 : P v u k 3) (h3 : P u v k 4)
    (h4 : P v u k 4) : False :=
  const_of_windows hk (fun m hm => w1 (code_lt u m 8) (code_lt v m 8)
    (code_ov hm h1) (code_ov hm h2) (code_ov hm h3) (code_ov hm h4)) hu

theorem no_c2d2c3 (hu : NC u k) (h1 : P u v k 2) (h2 : P v u k 2) (h3 : P u v k 3) : False :=
  const_of_windows hk (fun m hm => w2 (code_lt u m 8) (code_lt v m 8)
    (code_ov hm h1) (code_ov hm h2) (code_ov hm h3)) hu

theorem no_c2d2c5 (hu : NC u k) (h1 : P u v k 2) (h2 : P v u k 2) (h3 : P u v k 5) : False :=
  const_of_windows hk (fun m hm => w4 (code_lt u m 8) (code_lt v m 8)
    (code_ov hm h1) (code_ov hm h2) (code_ov hm h3)) hu

theorem no_c2d3c4 (hu : NC u k) (h1 : P u v k 2) (h2 : P v u k 3) (h3 : P u v k 4) : False :=
  const_of_windows hk (fun m hm => w6 (code_lt u m 8) (code_lt v m 8)
    (code_ov hm h1) (code_ov hm h2) (code_ov hm h3)) hu

theorem no_c2d3d4 (hu : NC u k) (h1 : P u v k 2) (h2 : P v u k 3) (h3 : P v u k 4) : False :=
  const_of_windows hk (fun m hm => w7 (code_lt u m 8) (code_lt v m 8)
    (code_ov hm h1) (code_ov hm h2) (code_ov hm h3)) hu

theorem no_c2d2c4 (hs : ¬ Same u v k) (h1 : P u v k 2) (h2 : P v u k 2) (h3 : P u v k 4) :
    False := by
  have huv : ∀ r < k, u r = v r := by
    intro r hr
    have hm : min r (k - 8) + 8 ≤ k := by omega
    have h := w3 (code_lt u _ 8) (code_lt v _ 8) (code_ov hm h1) (code_ov hm h2) (code_ov hm h3)
    have h' := congrArg (fun n => Nat.testBit n (r - min r (k - 8))) h
    change Nat.testBit _ _ = Nat.testBit _ _ at h'
    rwa [testBit_code (by omega), testBit_code (by omega),
      show min r (k - 8) + (r - min r (k - 8)) = r by omega] at h'
  apply hs
  intro i _ _
  constructor <;> intro h r hr
  · rw [← huv _ hr, ← huv _ (by omega)]; exact h r hr
  · rw [huv _ hr, huv _ (by omega)]; exact h r hr

theorem c3_of_c2c4c5 (h1 : P u v k 2) (h2 : P u v k 4) (h3 : P u v k 5) : P u v k 3 := by
  intro r hr
  have hm : min r (k - 8) + 8 ≤ k := by omega
  have h := w5 (code_lt u _ 8) (code_lt v _ 8) (code_ov hm h1) (code_ov hm h2) (code_ov hm h3)
  have h' := code_ov_iff.1 h (r - min r (k - 8)) (by omega)
  rwa [show min r (k - 8) + (r - min r (k - 8)) = r by omega,
    show min r (k - 8) + (r - min r (k - 8) + 3) = r + 3 by omega] at h'

end

/-! ### Reversals and complements have the same self-overlaps -/

theorem same_of_rev (h : ∀ r < k, u r = v (k - 1 - r)) : Same u v k := by
  intro i _ _
  constructor <;> intro hp r hr
  · have h1 := hp (k - 1 - (r + i)) (by omega)
    rw [h _ (by omega), h _ (by omega)] at h1
    rw [show k - 1 - (k - 1 - (r + i) + i) = r by omega,
      show k - 1 - (k - 1 - (r + i)) = r + i by omega] at h1
    exact h1.symm
  · have h1 := hp (k - 1 - (r + i)) (by omega)
    rw [h _ (by omega), h _ (by omega)]
    rw [show k - 1 - (r + i) + i = k - 1 - r by omega] at h1
    exact h1.symm

theorem same_of_compl (h : ∀ r < k, v r = !u r) : Same u v k := by
  intro i _ _
  constructor <;> intro hp r hr
  · rw [h _ hr, h _ (by omega), hp r hr]
  · have h1 := hp r hr
    rw [h _ hr, h _ (by omega)] at h1
    simpa using h1

/-- A word of period two is constant or alternates. -/
theorem alternates {s : ℕ → Bool} {m : ℕ} (h : ∀ r, r + 2 < m → s (r + 2) = s r)
    (h0 : s 1 = !s 0) : ∀ r, r + 1 < m → s (r + 1) = !s r := by
  intro r
  induction r with
  | zero => intro _; simpa using h0
  | succ r ih =>
    intro hr
    rw [show r + 1 + 1 = r + 2 by omega, h r (by omega), ih (by omega)]; simp

theorem const_of_period_two {s : ℕ → Bool} {m : ℕ} (h : ∀ r, r + 2 < m → s (r + 2) = s r)
    (h0 : s 1 = s 0) : ∀ r, r < m → s r = s 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    match r, ih, hr with
    | 0, _, _ => rfl
    | 1, _, _ => exact h0
    | r + 2, ih, hr => rw [h r hr, ih r (by omega) (by omega)]

theorem not_NC_of_const (z : Bool) (h : ∀ r < k, u r = z) : ¬ NC u k := by
  rintro ⟨r, hr, hne⟩
  exact hne (by rw [h r (by omega), h _ hr])

/-- An alternating stretch is determined by parity. -/
theorem alt_parity {s : ℕ → Bool} {m : ℕ} (h : ∀ r, r + 1 < m → s (r + 1) = !s r) :
    ∀ r, r < m → s r = (if r % 2 = 0 then s 0 else !s 0) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro hr
    rw [h r hr, ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one r with h2 | h2
    · simp [h2, show (r + 1) % 2 = 1 by omega]
    · simp [h2, show (r + 1) % 2 = 0 by omega]

/-! ### An overlap at shift one -/

section
variable (hk : 5 ≤ k) (hu : NC u k) (hv : NC v k) (hs : ¬ Same u v k) (h1 : P u v k 1)
include hk hu hv hs h1

theorem no_c1d1 (hd : P v u k 1) : False := by
  have hp : ∀ r, r + 2 < k → u (r + 2) = u r := comp_left h1 hd
  by_cases h0 : u 1 = u 0
  · exact not_NC_of_const _ (const_of_period_two hp h0) hu
  have ha := alternates hp (by revert h0; cases u 1 <;> cases u 0 <;> simp)
  apply hs
  apply same_of_compl
  intro r hr
  by_cases hr' : r + 1 < k
  · rw [← h1 r hr', ha r hr']
  · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [hd q hr, ha q hr]; simp

theorem no_c1c2 (h2 : P u v k 2) : False := by
  have hc : ∀ r, r + 1 < k → v r = v 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      rw [← ih (by omega), ← h2 r (by omega), ← h1 (r + 1) (by omega)]
  have hc' : ∀ r, 1 ≤ r → r < k → u r = v 0 := by
    intro r h hr
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [h1 q hr, hc q hr]
  have hu0 : u 0 ≠ v 0 := by
    intro h
    refine not_NC_of_const (v 0) (fun r hr => ?_) hu
    rcases Nat.eq_zero_or_pos r with rfl | h'
    · exact h
    · exact hc' r h' hr
  have hv0 : v (k - 1) ≠ v 0 := by
    intro h
    refine not_NC_of_const (v 0) (fun r hr => ?_) hv
    by_cases h' : r + 1 < k
    · exact hc r h'
    · rw [show r = k - 1 by omega]; exact h
  apply hs
  apply same_of_rev
  intro r hr
  rcases Nat.eq_zero_or_pos r with rfl | h'
  · rw [Nat.sub_zero]; revert hu0 hv0; cases u 0 <;> cases v 0 <;> cases v (k - 1) <;> simp
  · rw [hc' r h' hr, hc (k - 1 - r) (by omega)]

/-- When shifts one and three both occur, the shared string alternates. -/
theorem c1c3_alt (h3 : P u v k 3) :
    ∀ r, r < k - 1 → v r = (if r % 2 = 0 then v 0 else !v 0) := by
  have hp : ∀ r, r + 2 < k - 1 → v (r + 2) = v r := by
    intro r hr
    rw [← h1 (r + 2) (by omega), ← h3 r (by omega)]
  by_cases h0 : v 1 = v 0
  · exfalso
    have hc := const_of_period_two hp h0
    refine no_c1c2 hk hu hv hs h1 (fun r hr => ?_)
    have := h1 (r + 1) (by omega)
    rw [hc (r + 1) (by omega), ← hc r (by omega)] at this
    exact this
  · exact alt_parity (alternates hp (by revert h0; cases v 1 <;> cases v 0 <;> simp))

theorem c1c3_even (h3 : P u v k 3) {i : ℕ} (hi : 1 ≤ i) (hik : i < k) (h2 : i % 2 = 0) :
    ¬ P u v k i := by
  intro h
  have ha := c1c3_alt hk hu hv hs h1 h3 (i - 1) (by omega)
  have e1 := h 0 (by omega)
  have e2 := h1 (i - 1) (by omega)
  rw [show i - 1 + 1 = 0 + i by omega, e1, ha, ite_eq_right (by omega)] at e2
  revert e2; cases v 0 <;> simp

theorem c1c3_odd (h3 : P u v k 3) {i : ℕ} (hik : i < k) (h2 : i % 2 = 1) :
    ¬ P v u k i := by
  intro h
  have ha := c1c3_alt hk hu hv hs h1 h3
  have hu' : ∀ r, 1 ≤ r → r < k → u r = v (r - 1) := by
    intro r hr hr'
    have := h1 (r - 1) (by omega)
    rwa [show r - 1 + 1 = r by omega] at this
  by_cases hi : i = k - 1
  · apply hs
    apply same_of_rev
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | h'
    · rw [← h 0 (by omega)]; congr 1; omega
    · rw [hu' r h' hr, ha (r - 1) (by omega), ha (k - 1 - r) (by omega)]
      by_cases hp : (r - 1) % 2 = 0
      · rw [ite_eq_left hp, ite_eq_left (by omega)]
      · rw [ite_eq_right hp, ite_eq_right (by omega)]
  · refine no_c1d1 hk hu hv hs h1 (fun r hr => ?_)
    rcases Nat.eq_zero_or_pos r with rfl | h'
    · rw [← h 0 (by omega), ha (0 + 1) (by omega), ha (0 + i) (by omega)]
      simp [h2]
    · by_cases hr2 : r + 1 < k - 1
      · rw [hu' r h' (by omega), ha _ hr2, ha (r - 1) (by omega)]
        by_cases hp : (r - 1) % 2 = 0
        · rw [ite_eq_left hp, ite_eq_left (by omega)]
        · rw [ite_eq_right hp, ite_eq_right (by omega)]
      · have e := h (k - 1 - i) (by omega)
        rw [hu' (k - 1 - i) (by omega) (by omega), ha (k - 1 - i - 1) (by omega)] at e
        rw [show r + 1 = k - 1 - i + i by omega, e, hu' r h' (by omega), ha (r - 1) (by omega)]
        by_cases hp : (r - 1) % 2 = 0
        · rw [ite_eq_left hp, ite_eq_left (by omega)]
        · rw [ite_eq_right hp, ite_eq_right (by omega)]

end

/-! ### Overlaps at shifts two and three in the same direction -/

section
variable (hk : 5 ≤ k) (hu : NC u k) (hs : ¬ Same u v k) (h2 : P u v k 2) (h3 : P u v k 3)
include hk h2 h3

theorem c2c3_v : ∀ r, r < k - 2 → v r = v 0 := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro hr
    rw [← ih (by omega), ← h3 r (by omega), ← h2 (r + 1) (by omega)]

theorem c2c3_u : ∀ r, 2 ≤ r → r < k → u r = v 0 := by
  intro r hr hr'
  have := h2 (r - 2) (by omega)
  rw [show r - 2 + 2 = r by omega] at this
  rw [this, c2c3_v hk h2 h3 (r - 2) (by omega)]

include hs in
theorem c2c3_rev (e0 : u 0 = v (k - 1)) (e1 : u 1 = v (k - 2)) : False := by
  apply hs
  apply same_of_rev
  intro r hr
  match r, hr with
  | 0, _ => simpa using e0
  | 1, _ => rw [e1]; congr 1
  | r + 2, hr => rw [c2c3_u hk h2 h3 _ (by omega) hr, c2c3_v hk h2 h3 (k - 1 - (r + 2)) (by omega)]

include hu hs in
theorem c2c3_d {i : ℕ} (_hi : 1 ≤ i) (hik : i + 3 ≤ k) : ¬ P v u k i := by
  intro h
  have e0 := h 0 (by omega)
  have e1 := h 1 (by omega)
  have e2 := h 2 (by omega)
  rw [zero_add, c2c3_v hk h2 h3 i (by omega)] at e0
  by_cases hi3 : i + 3 = k
  · rw [c2c3_u hk h2 h3 2 (by omega) (by omega)] at e2
    refine c2c3_rev hk hs h2 h3 ?_ ?_
    · rw [← e0, ← e2]; congr 1; omega
    · rw [← e1]; congr 1; omega
  · rw [c2c3_v hk h2 h3 (1 + i) (by omega)] at e1
    refine not_NC_of_const (v 0) (fun r hr => ?_) hu
    match r, hr with
    | 0, _ => exact e0.symm
    | 1, _ => exact e1.symm
    | r + 2, hr => exact c2c3_u hk h2 h3 _ (by omega) hr

include hs in
theorem c2c3_last (h : P v u k (k - 2)) (h' : P v u k (k - 1)) : False := by
  have e0 := h 0 (by omega)
  have e1 := h 1 (by omega)
  have e2 := h' 0 (by omega)
  refine c2c3_rev hk hs h2 h3 ?_ ?_
  · rw [← e2]; congr 1; omega
  · rw [← e1, show 1 + (k - 2) = 0 + (k - 1) by omega, e2, ← e0]; congr 1; omega

end

end Connected.AliceBob.Fib
