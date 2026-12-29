import Connected.AliceBob.Core
import Connected.AliceBob.Trace

/-!
# Constant words

If `A` repeats one letter then `2 cntB n < 2 ^ n` for all `n`. We write `A = β ^ k`. The series
`t / (Z p)` is the exponential of a count of circular strings that avoid three words, so that it is
strictly positive, while `ξ + w E κ g` is non-negative with positive linear coefficient.
-/

namespace Connected.AliceBob

open PowerSeries Matrix

namespace Const

/-! ### Series with non-negative coefficients -/

lemma nn_add {f g : ℚ⟦X⟧} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f + g) := fun n => by
  rw [map_add]; exact add_nonneg (hf n) (hg n)

lemma nn_mul {f g : ℚ⟦X⟧} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f * g) := fun n => by
  rw [coeff_mul]; exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

lemma nn_one : Nonneg 1 := fun n => by rw [coeff_one]; split_ifs <;> simp

lemma nn_X_pow (k : ℕ) : Nonneg (X ^ k) := fun n => by rw [coeff_X_pow]; split_ifs <;> simp

lemma nn_X : Nonneg X := by simpa using nn_X_pow 1

lemma nn_two : Nonneg 2 := by
  rw [← one_add_one_eq_two]; exact nn_add nn_one nn_one

lemma nn_inv {h : ℚ⟦X⟧} (hh : Nonneg h) (h0 : constantCoeff h = 0) : Nonneg (1 - h)⁻¹ := by
  have h1 : (1 - h) * (1 - h)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [h0])
  have h2 : (1 - h)⁻¹ = 1 + h * (1 - h)⁻¹ := by linear_combination h1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h2, map_add, coeff_mul]
    refine add_nonneg (nn_one n) (Finset.sum_nonneg fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h3 | h3
    · rw [h3, coeff_zero_eq_constantCoeff_apply, h0, zero_mul]
    · exact mul_nonneg (hh _) (ih _ (by omega))

/-- The square root of `1 / (1 - 4x)` is non-negative if `x` is. -/
lemma nn_sqrt {r x : ℚ⟦X⟧} (hx : Nonneg x) (hx0 : constantCoeff x = 0)
    (hr0 : constantCoeff r = 1) (h : r ^ 2 * (1 - 4 * x) = 1) : Nonneg r := by
  have h4 : Nonneg (4 * x) := by
    rw [show (4 : ℚ⟦X⟧) = 2 * 2 by norm_num]; exact nn_mul (nn_mul nn_two nn_two) hx
  have hv : (1 - 4 * x) * (1 - 4 * x)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hx0])
  have hr : r ≠ 0 := by rintro rfl; simp at hr0
  have hd := congrArg (PowerSeries.derivative (R := ℚ)) h
  have h4' : PowerSeries.derivative (R := ℚ) (4 : ℚ⟦X⟧) = 0 := by
    rw [show (4 : ℚ⟦X⟧) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm, derivative_C]
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, derivative_one, smul_eq_mul,
    h4', nsmul_eq_mul] at hd
  have hd' : (1 - 4 * x) * PowerSeries.derivative r = 2 * r * PowerSeries.derivative x := by
    apply mul_left_cancel₀ hr
    have h2 : (2 : ℚ⟦X⟧) ≠ 0 := fun h => by
      have := congrArg (constantCoeff (R := ℚ)) h
      rw [map_ofNat, map_zero] at this
      norm_num at this
    apply mul_left_cancel₀ h2
    push_cast at hd
    linear_combination hd
  refine exp_nonneg (L := 2 * (X * PowerSeries.derivative x) * (1 - 4 * x)⁻¹) ?_ (by simp) ?_ hr0
  · linear_combination (X * (1 - 4 * x)⁻¹) * hd' - X * PowerSeries.derivative r * hv
  · refine nn_mul (nn_mul nn_two fun n => ?_) (nn_inv h4 (by simp [hx0]))
    rw [Trace.coeff_X_mul_derivative]
    exact mul_nonneg (by positivity) (hx n)

/-- `t ^ u + ... + t ^ (v - 1)`. -/
noncomputable def block (u v : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => if u ≤ n ∧ n < v then 1 else 0

lemma block_mul {u v : ℕ} (h : u ≤ v) : block u v * (1 - X) = X ^ u - X ^ v := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_sub, coeff_X_pow, coeff_X_pow, block]
  cases n with
  | zero =>
    simp only [coeff_mk, coeff_zero_mul_X, sub_zero]
    split_ifs <;> first | omega | norm_num
  | succ n =>
    rw [coeff_succ_mul_X, coeff_mk, coeff_mk]
    split_ifs <;> first | omega | norm_num

lemma one_sub_X_ne : (1 - X : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := ℚ)) h
  simp at this

lemma nn_gamma {h : ℚ⟦X⟧} {i k : ℕ} (hik : i < k) (hh : Nonneg h) (h0 : constantCoeff h = 0)
    (h1 : ∀ n, 1 ≤ n → n ≤ i → 1 ≤ coeff n h) :
    Nonneg ((X ^ k + s * block (k - i) k) * (1 - h)⁻¹) := by
  have hv : (1 - h) * (1 - h)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [h0])
  have e1 := block_mul (show k - i ≤ k by omega)
  have e2 := block_mul (show 1 ≤ i + 1 by omega)
  have e3 : (X : ℚ⟦X⟧) ^ k = X ^ (k - i) * X ^ i := by rw [← pow_add]; congr 1; omega
  have e4 : X ^ k + s * block (k - i) k = X ^ (k - i) * (1 - block 1 (i + 1)) := by
    apply mul_right_cancel₀ one_sub_X_ne
    rw [s]
    linear_combination (1 - 2 * X) * e1 + X ^ (k - i) * e2 + X * e3
  have e5 : (X ^ k + s * block (k - i) k) * (1 - h)⁻¹
      = X ^ (k - i) * (1 + (h - block 1 (i + 1)) * (1 - h)⁻¹) := by
    rw [e4]; linear_combination X ^ (k - i) * hv
  rw [e5]
  refine nn_mul (nn_X_pow _) (nn_add nn_one (nn_mul (fun n => ?_) (nn_inv hh h0)))
  rw [map_sub, block, coeff_mk]
  split_ifs with h2
  · linarith [h1 n h2.1 (by omega)]
  · rw [sub_zero]; exact hh n

/-! ### The overlaps of a constant word -/

open scoped Classical

lemma coeff_C (U V : List Bool) (i : ℕ) : coeff i (C U V) = if Overlap U V i then 1 else 0 := by
  rw [C, coeff_mk, ov]

lemma of_ite {P : Prop} [Decidable P] (h : (if P then (1 : ℚ) else 0) = 1) : P := by
  by_contra hP
  simp [hP] at h

lemma ov_eq {U V : List Bool} {k : ℕ} (hU : U.length = k) (hV : V.length = k) (i : ℕ) :
    coeff i (C U V) = if 1 ≤ i ∧ i < k ∧ ∀ p, p + i < k → U.getD (p + i) false = V.getD p false
      then 1 else 0 := by
  rw [coeff_C]
  refine if_congr ?_ rfl rfl
  unfold Overlap
  rw [hU]
  refine and_congr_right fun _ => and_congr_right fun hi => ?_
  constructor
  · intro h p hp
    have := congrArg (fun l => l.getD p false) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, show p < k - i by omega, add_comm]
      using this
  · intro h
    apply List.ext_getElem (by simp [hU, hV])
    intro p h1 h2
    have h3 : p + i < k := by simp [hU] at h1; omega
    have := h p h3
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    simp only [List.getElem_drop, List.getElem_take]
    rw [← this]
    congr 1
    omega

section words
variable {β : Bool} {k : ℕ} {B : List Bool}

lemma getD_rep {p : ℕ} (hp : p < k) : (List.replicate k β).getD p false = β := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp)]; simp

lemma cAA (n : ℕ) : coeff n (C (List.replicate k β) (List.replicate k β))
    = if 1 ≤ n ∧ n < k then 1 else 0 := by
  rw [ov_eq (k := k) (by simp) (by simp)]
  refine if_congr ?_ rfl rfl
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun p hp => ?_⟩⟩
  rw [getD_rep hp, getD_rep (by omega)]

lemma cAB (hB : B.length = k) (n : ℕ) : coeff n (C (List.replicate k β) B)
    = if 1 ≤ n ∧ n < k ∧ ∀ p, p + n < k → B.getD p false = β then 1 else 0 := by
  rw [ov_eq (k := k) (by simp) hB]
  refine if_congr (and_congr_right fun _ => and_congr_right fun _ => ?_) rfl rfl
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  rw [getD_rep hp, eq_comm]

lemma cBA (hB : B.length = k) (n : ℕ) : coeff n (C B (List.replicate k β))
    = if 1 ≤ n ∧ n < k ∧ ∀ p, p + n < k → B.getD (p + n) false = β then 1 else 0 := by
  rw [ov_eq (k := k) hB (by simp)]
  refine if_congr (and_congr_right fun _ => and_congr_right fun _ => ?_) rfl rfl
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  rw [getD_rep (p := p) (by omega)]

lemma aa_eq : C (List.replicate k β) (List.replicate k β) = block 1 k := by
  ext n; rw [cAA, block, coeff_mk]

lemma nn_C (U V : List Bool) : Nonneg (C U V) := fun n => by
  rw [C, coeff_mk, ov]; split_ifs <;> simp

lemma C_zero (U V : List Bool) : constantCoeff (C U V) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_C, ite_eq_right]
  exact fun h => absurd h.1 (by norm_num)

lemma C_le (U V : List Bool) (n : ℕ) : coeff n (C U V) = 0 ∨ coeff n (C U V) = 1 := by
  rw [C, coeff_mk, ov]; split_ifs <;> simp

lemma exists_ne (hB : B.length = k) (hne : ∀ b, B ≠ List.replicate k b) :
    ∃ q < k, B.getD q false ≠ β := by
  by_contra h
  push Not at h
  apply hne β
  rw [List.eq_replicate_iff]
  refine ⟨hB, fun b hb => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
  rw [← h q (by omega), List.getD_eq_getElem _ _ hq]

/-- The initial run of `B`. -/
lemma run_left (hB : B.length = k) (hne : ∀ b, B ≠ List.replicate k b) :
    ∃ i < k, C (List.replicate k β) B = block (k - i) k ∧
      ∀ n, 1 ≤ n → n ≤ i → coeff n (C B B) = 0 := by
  obtain ⟨q, hq, hqβ⟩ := exists_ne (β := β) hB hne
  have hex : ∃ n, 1 ≤ n ∧ ∀ p, p + n < k → B.getD p false = β := ⟨k, by omega, by omega⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin : ∀ m, 1 ≤ m → (∀ p, p + m < k → B.getD p false = β) → Nat.find hex ≤ m :=
    fun m hm h => Nat.find_min' hex ⟨hm, h⟩
  have hle := hmin k (by omega) (by omega)
  generalize Nat.find hex = N at h1 h2 hmin hle
  obtain ⟨p, hp, hpβ⟩ : ∃ p, p + N = k ∧ B.getD p false ≠ β := by
    rcases Nat.lt_or_ge 1 N with hN | hN
    · by_contra hcon
      push Not at hcon
      have := hmin (N - 1) (by omega) fun p hp => by
        rcases Nat.lt_or_ge (p + N) k with h | h
        · exact h2 p h
        · exact hcon p (by omega)
      omega
    · refine ⟨q, ?_, hqβ⟩
      by_contra hcon
      exact hqβ (h2 q (by omega))
  refine ⟨k - N, by omega, ?_, fun n hn hn' => ?_⟩
  · ext n
    rw [cAB hB, block, coeff_mk]
    refine if_congr ?_ rfl rfl
    refine ⟨fun h => ⟨?_, h.2.1⟩, fun h => ⟨by omega, h.2, fun p hp => h2 p (by omega)⟩⟩
    have := hmin n h.1 h.2.2
    omega
  · rw [ov_eq hB hB, ite_eq_right]
    rintro ⟨-, -, h⟩
    have h3 := h (p - n) (by omega)
    rw [Nat.sub_add_cancel (by omega), h2 (p - n) (by omega)] at h3
    exact hpβ h3

/-- The final run of `B`. -/
lemma run_right (hB : B.length = k) (hne : ∀ b, B ≠ List.replicate k b) :
    ∃ i < k, C B (List.replicate k β) = block (k - i) k ∧
      ∀ n, 1 ≤ n → n ≤ i → coeff n (C B B) = 0 := by
  obtain ⟨q, hq, hqβ⟩ := exists_ne (β := β) hB hne
  have hex : ∃ n, 1 ≤ n ∧ ∀ p, p + n < k → B.getD (p + n) false = β := ⟨k, by omega, by omega⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin : ∀ m, 1 ≤ m → (∀ p, p + m < k → B.getD (p + m) false = β) → Nat.find hex ≤ m :=
    fun m hm h => Nat.find_min' hex ⟨hm, h⟩
  have hle := hmin k (by omega) (by omega)
  generalize Nat.find hex = N at h1 h2 hmin hle
  have h2' : ∀ r, N ≤ r → r < k → B.getD r false = β := fun r hr hr' => by
    have := h2 (r - N) (by omega)
    rwa [Nat.sub_add_cancel hr] at this
  have hpβ : B.getD (N - 1) false ≠ β := by
    intro hcon
    rcases Nat.lt_or_ge 1 N with hN | hN
    · have := hmin (N - 1) (by omega) fun p hp => by
        rcases Nat.eq_zero_or_pos p with rfl | h
        · rw [zero_add]; exact hcon
        · exact h2' _ (by omega) hp
      omega
    · rcases Nat.eq_zero_or_pos q with rfl | h
      · exact hqβ (by rwa [show N - 1 = 0 by omega] at hcon)
      · exact hqβ (h2' q (by omega) hq)
  refine ⟨k - N, by omega, ?_, fun n hn hn' => ?_⟩
  · ext n
    rw [cBA hB, block, coeff_mk]
    refine if_congr ?_ rfl rfl
    refine ⟨fun h => ⟨?_, h.2.1⟩, fun h => ⟨by omega, h.2, fun p hp => h2' _ (by omega) hp⟩⟩
    have := hmin n h.1 h.2.2
    omega
  · rw [ov_eq hB hB, ite_eq_right]
    rintro ⟨-, -, h⟩
    have h3 := h (N - 1) (by omega)
    rw [h2' _ (by omega) (by omega)] at h3
    exact hpβ h3.symm

/-! ### Part (a) -/

lemma cd_le_b (hB : B.length = k) {n : ℕ} (hc : coeff n (C (List.replicate k β) B) = 1)
    (hd : coeff n (C B (List.replicate k β)) = 1) : coeff n (C B B) = 1 := by
  rw [cAB hB] at hc
  rw [cBA hB] at hd
  have hc' := of_ite hc
  have hd' := of_ite hd
  rw [ov_eq hB hB, ite_eq_left]
  exact ⟨hc'.1, hc'.2.1, fun p hp => by rw [hc'.2.2 p hp, hd'.2.2 p hp]⟩

lemma c_mono (hB : B.length = k) {p q : ℕ} (hpq : p ≤ q) (hq : q < k)
    (hc : coeff p (C (List.replicate k β) B) = 1) :
    coeff q (C (List.replicate k β) B) = 1 := by
  rw [cAB hB] at hc ⊢
  have h := of_ite hc
  rw [ite_eq_left]
  exact ⟨by omega, hq, fun r hr => h.2.2 r (by omega)⟩

lemma d_mono (hB : B.length = k) {p q : ℕ} (hpq : p ≤ q) (hq : q < k)
    (hc : coeff p (C B (List.replicate k β)) = 1) :
    coeff q (C B (List.replicate k β)) = 1 := by
  rw [cBA hB] at hc ⊢
  have h := of_ite hc
  rw [ite_eq_left]
  refine ⟨by omega, hq, fun r hr => ?_⟩
  have := h.2.2 (r + q - p) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

lemma C_range {U V : List Bool} (hU : U.length = k) {n : ℕ} (h : coeff n (C U V) = 1) :
    1 ≤ n ∧ n < k := by
  rw [coeff_C] at h
  have h := of_ite h
  exact ⟨h.1, hU ▸ h.2.1⟩

lemma pair_le (hB : B.length = k) {p q : ℕ} (hpq : p ≤ q) :
    coeff p (C (List.replicate k β) B) * coeff q (C B (List.replicate k β))
      + coeff q (C (List.replicate k β) B) * coeff p (C B (List.replicate k β))
    ≤ coeff p (C (List.replicate k β) (List.replicate k β)) * coeff q (C B B)
      + coeff q (C (List.replicate k β) (List.replicate k β)) * coeff p (C B B) := by
  have ha : ∀ n, 1 ≤ n ∧ n < k →
      coeff n (C (List.replicate k β) (List.replicate k β)) = 1 := fun n hn => by
    rw [cAA, ite_eq_left hn]
  have hb0 := nn_C B B p
  have h1 := @cd_le_b β k B hB p
  have h2 := @cd_le_b β k B hB q
  have h3 := nn_mul (nn_C (List.replicate k β) (List.replicate k β)) (nn_C B B)
  have hr : 0 ≤ coeff p (C (List.replicate k β) (List.replicate k β)) * coeff q (C B B)
      + coeff q (C (List.replicate k β) (List.replicate k β)) * coeff p (C B B) :=
    add_nonneg (mul_nonneg (nn_C _ _ _) (nn_C _ _ _)) (mul_nonneg (nn_C _ _ _) (nn_C _ _ _))
  have hA : (List.replicate k β).length = k := by simp
  rcases C_le (List.replicate k β) B p with cp | cp <;>
  rcases C_le B (List.replicate k β) q with dq | dq
  case inr.inr =>
    have hp := C_range hA cp
    have hq := C_range hB dq
    have cq := c_mono hB hpq hq.2 cp
    rw [ha p hp, ha q hq, h2 cq dq, cp, dq, cq]
    rcases C_le B (List.replicate k β) p with dp | dp
    · rw [dp]; linarith
    · rw [dp, h1 cp dp]
  all_goals
    rw [cp, dq]
    rcases C_le (List.replicate k β) B q with cq | cq <;>
    rcases C_le B (List.replicate k β) p with dp | dp
    case inr.inr =>
      have hp := C_range hB dp
      have hq := C_range hA cq
      have dq' := d_mono hB hpq hq.2 dp
      rw [ha p hp, ha q hq, h2 cq dq', cq, dp]
      linarith
    all_goals rw [cq, dp]; linarith

lemma nn_ab_sub_cd (hB : B.length = k) :
    Nonneg (C (List.replicate k β) (List.replicate k β) * C B B
      - C (List.replicate k β) B * C B (List.replicate k β)) := by
  intro n
  rw [map_sub, coeff_mul, coeff_mul, sub_nonneg]
  have e1 := Finset.Nat.sum_antidiagonal_swap (n := n)
    (f := fun p => coeff p.1 (C (List.replicate k β) (List.replicate k β)) * coeff p.2 (C B B))
  have e2 := Finset.Nat.sum_antidiagonal_swap (n := n)
    (f := fun p => coeff p.1 (C (List.replicate k β) B) * coeff p.2 (C B (List.replicate k β)))
  have e3 := Finset.sum_le_sum fun (p : ℕ × ℕ) (_ : p ∈ Finset.HasAntidiagonal.antidiagonal n) =>
    show coeff p.1 (C (List.replicate k β) B) * coeff p.2 (C B (List.replicate k β))
      + coeff p.2 (C (List.replicate k β) B) * coeff p.1 (C B (List.replicate k β))
      ≤ coeff p.1 (C (List.replicate k β) (List.replicate k β)) * coeff p.2 (C B B)
      + coeff p.2 (C (List.replicate k β) (List.replicate k β)) * coeff p.1 (C B B) by
      rcases le_total p.1 p.2 with h | h
      · exact pair_le hB h
      · have := pair_le (β := β) hB h
        linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e3
  simp only [Prod.fst_swap, Prod.snd_swap] at e1 e2
  linarith

lemma nn_E (hB : B.length = k) : Nonneg (E (List.replicate k β) B) := by
  intro n
  rw [E, map_sub, map_sub, map_add, map_add]
  have h1 := nn_one n
  have ha := nn_C (List.replicate k β) (List.replicate k β) n
  have hb := nn_C B B n
  have h2 := @cd_le_b β k B hB n
  have hA : (List.replicate k β).length = k := by simp
  have h3 : 1 ≤ n ∧ n < k → coeff n (C (List.replicate k β) (List.replicate k β)) = 1 :=
    fun hn => by rw [cAA, ite_eq_left hn]
  rcases C_le (List.replicate k β) B n with c | c <;>
  rcases C_le B (List.replicate k β) n with d | d
  · rw [c, d]; linarith
  · rw [c, d, h3 (C_range hB d)]; linarith
  · rw [c, d, h3 (C_range hA c)]; linarith
  · rw [c, d, h3 (C_range hA c), h2 c d]; linarith

lemma nn_kap_g (hk : 0 < k) (hB : B.length = k) (hne : ∀ b, B ≠ List.replicate k b) {g : ℚ⟦X⟧}
    (g0 : constantCoeff g = 1)
    (hg : g ^ 2 * (s * (s * ((1 + C (List.replicate k β) (List.replicate k β) + C B B) ^ 2
      - 4 * C (List.replicate k β) B * C B (List.replicate k β))
      + 4 * w (List.replicate k β) * E (List.replicate k β) B)) = 1) :
    Nonneg (kap (List.replicate k β) B * g) := by
  obtain ⟨i, hi, hc, hbi⟩ := run_left (β := β) hB hne
  obtain ⟨i', hi', hd, hbi'⟩ := run_right (β := β) hB hne
  have hw : w (List.replicate k β) = X ^ k := by simp [w]
  rw [E, hw] at hg
  rw [kap]
  have ha := aa_eq (β := β) (k := k)
  have ha' := cAA (β := β) (k := k)
  have a0 := C_zero (List.replicate k β) (List.replicate k β)
  have b0 := C_zero B B
  have c0 := C_zero (List.replicate k β) B
  have hbn := nn_C B B
  have hb1 : ∀ n, coeff n (C B B) ≤ coeff n (C (List.replicate k β) (List.replicate k β)) := by
    intro n
    rcases C_le B B n with h | h
    · rw [h]; exact nn_C _ _ n
    · rw [h, ha' n, ite_eq_left (C_range hB h)]
  generalize C (List.replicate k β) (List.replicate k β) = a at *
  generalize C (List.replicate k β) B = c at *
  generalize C B (List.replicate k β) = d at *
  generalize C B B = b at *
  have hbl := block_mul (show 1 ≤ k by omega)
  rw [← ha] at hbl
  have rel : s * (1 + a) + 2 * X ^ k = 1 - a := by
    rw [s]; linear_combination 2 * hbl
  obtain ⟨h, hh⟩ : ∃ h, h = a - b + 2 * X * b := ⟨_, rfl⟩
  have h0 : constantCoeff h = 0 := by rw [hh]; simp [a0, b0]
  have h2b : Nonneg (2 * X * b) := nn_mul (nn_mul nn_two nn_X) hbn
  have hnn : Nonneg h := by
    rw [hh]
    refine nn_add (fun n => ?_) h2b
    rw [map_sub]; exact sub_nonneg.mpr (hb1 n)
  have hge : ∀ n, 1 ≤ n → n < k → coeff n b = 0 → 1 ≤ coeff n h := by
    intro n h1 h2 h3
    rw [hh, map_add, map_sub, ha' n, ite_eq_left ⟨h1, h2⟩, h3]
    linarith [h2b n]
  have hγ := nn_gamma hi hnn h0 fun n h1 h2 => hge n h1 (by omega) (hbi n h1 h2)
  have hγ' := nn_gamma hi' hnn h0 fun n h1 h2 => hge n h1 (by omega) (hbi' n h1 h2)
  rw [← hc] at hγ
  rw [← hd] at hγ'
  have hu : (1 - h) * (1 - h)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [h0])
  have hun := nn_inv hnn h0
  generalize (1 - h)⁻¹ = u at *
  have hr : Nonneg ((1 - h) * g) := by
    refine nn_sqrt (nn_mul hγ hγ') ?_ (by simp [h0, g0]) ?_
    · simp [c0, hk.ne']
    · have e1 : s ^ 2 * ((1 + a + b) ^ 2 - 4 * c * d) + 4 * X ^ k * s * (1 + a + b - c - d)
          = (1 - h) ^ 2 - 4 * (X ^ k + s * c) * (X ^ k + s * d) := by
        have e2 : s * (1 + a + b) = 1 - h - 2 * X ^ k := by
          rw [hh]
          have hs : s = 1 - 2 * X := rfl
          linear_combination rel + b * hs
        linear_combination (s * (1 + a + b) + 1 - h + 2 * X ^ k) * e2
      linear_combination hg - g ^ 2 * e1
        - 4 * g ^ 2 * (X ^ k + s * c) * (X ^ k + s * d) * ((1 - h) * u + 1) * hu
  have e : (1 - a + b) * g = (1 + 2 * X * b * u) * ((1 - h) * g) := by
    rw [show 1 - a + b = 1 - h + 2 * X * b by rw [hh]; ring]
    linear_combination -(2 * X * b * g) * hu
  rw [e]
  exact nn_mul (nn_add nn_one (nn_mul h2b hun)) hr

/-! ### Part (b) -/

open Trace

/-- The states that lead to a constant word. -/
lemma G_const (W : St (k + 1)) :
    G (k + 1) ∅ W ⟨List.replicate (k + 1) β, by simp⟩
      = (if W = ⟨List.replicate (k + 1) β, by simp⟩ then 1 else 0)
        + (if W = ⟨(!β) :: List.replicate k β, by simp⟩ then 1 else 0) := by
  obtain ⟨W, hW⟩ := W
  obtain ⟨x, W, rfl⟩ : ∃ x W', W = x :: W' := by
    cases W with
    | nil => simp at hW
    | cons x W => exact ⟨x, W, rfl⟩
  have e : ∀ b, List.replicate (k + 1) β = W ++ [b] ↔ W = List.replicate k β ∧ b = β := by
    intro b
    rw [List.replicate_succ']
    constructor
    · intro h
      have := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at this
      exact ⟨this.1.symm, this.2.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [G, step, Subtype.mk.injEq, List.cons_append, List.drop_succ_cons, List.drop_zero, e,
    Finset.notMem_empty, not_false_eq_true, and_true, Fintype.sum_bool]
  simp only [List.replicate_succ, List.cons.injEq]
  by_cases h : W = List.replicate k β <;> cases x <;> cases β <;> simp [h]

lemma renewal (U : St (k + 1)) :
    ret U ⟨List.replicate (k + 1) β, by simp⟩
      = (if U = ⟨List.replicate (k + 1) β, by simp⟩ then 1 else 0)
        + X * (ret U ⟨List.replicate (k + 1) β, by simp⟩
          + ret U ⟨(!β) :: List.replicate k β, by simp⟩) := by
  conv_lhs => rw [ret_renewal]
  congr 2
  simp only [G_const, map_add, mul_add, Finset.sum_add_distrib]
  congr 1 <;>
  · rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      (fun W _ hW => by rw [ite_eq_right hW]; simp)]
    simp

lemma C_flip (V : List Bool) :
    C ((!β) :: List.replicate k β) V = C (List.replicate (k + 1) β) V := by
  ext i
  simp only [C, coeff_mk, ov, Overlap]
  cases i with
  | zero => simp
  | succ i => simp [List.replicate_succ]

/-- `Z p` is `t` times the determinant after deletion of three words. -/
lemma Zp_eq (hB : B.length = k + 1) (hne : ∀ b, B ≠ List.replicate (k + 1) b) :
    X * (pen (G (k + 1) {List.replicate (k + 1) β, (!β) :: List.replicate k β, B})).det
      = Zp (List.replicate (k + 1) β) B := by
  have hA : (List.replicate (k + 1) β).length = k + 1 := by simp
  have hA' : ((!β) :: List.replicate k β).length = k + 1 := by simp
  have hAA' : List.replicate (k + 1) β ≠ (!β) :: List.replicate k β := by
    rw [List.replicate_succ]; cases β <;> simp
  have hBA := hne β
  have hs := s_mul_long (k + 1)
  have R1 := renewal (β := β) ⟨List.replicate (k + 1) β, hA⟩
  have R2 := renewal (β := β) ⟨B, hB⟩
  have hw : w (List.replicate (k + 1) β) = X ^ (k + 1) := by simp [w]
  by_cases hB' : B = (!β) :: List.replicate k β
  · let v : Fin 2 → St (k + 1) := ![⟨List.replicate (k + 1) β, hA⟩, ⟨B, hB⟩]
    have hv : Function.Injective v := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [v, hBA, hBA.symm]
    rw [det_deleted v hv _ (by
      intro U
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two, v, Subtype.ext_iff,
        ← hB']
      simp [eq_comm]), det_fin_two]
    simp only [← hB'] at R1 R2
    simp only [ret_eq (Nat.succ_pos k), Subtype.mk.injEq, hBA, hBA.symm, ite_true, ite_false]
      at R1 R2
    simp only [Matrix.of_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      ret_eq (Nat.succ_pos k), Subtype.mk.injEq, hBA, hBA.symm, ite_true, ite_false]
    rw [Zp, xi, hw, E]
    generalize C (List.replicate (k + 1) β) (List.replicate (k + 1) β) = a at *
    generalize C (List.replicate (k + 1) β) B = c at *
    generalize C B (List.replicate (k + 1) β) = d at *
    generalize C B B = b at *
    generalize longRet (k + 1) = z at *
    linear_combination -(s * (1 + b + z)) * R1 + s * (c + z) * R2 + (1 + a + b - c - d) * hs
  · let v : Fin 3 → St (k + 1) :=
      ![⟨(!β) :: List.replicate k β, hA'⟩, ⟨List.replicate (k + 1) β, hA⟩, ⟨B, hB⟩]
    have hv : Function.Injective v := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [v, hBA, hBA.symm, hAA', hAA'.symm, hB', Ne.symm hB']
    rw [det_deleted v hv _ (by
      intro U
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, v,
        Subtype.ext_iff]
      simp [eq_comm, or_left_comm]), det_fin_three]
    simp only [ret_eq (Nat.succ_pos k), Subtype.mk.injEq, hBA, hAA', hB', ite_true,
      ite_false] at R1 R2
    simp only [Matrix.of_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ret_eq (Nat.succ_pos k), Subtype.mk.injEq, hBA, hBA.symm, hAA', hAA'.symm, hB',
      Ne.symm hB', ite_true, ite_false, C_flip]
    rw [Zp, xi, hw, E]
    generalize C (List.replicate (k + 1) β) (List.replicate (k + 1) β) = a at *
    generalize C (List.replicate (k + 1) β) B = c at *
    generalize C B (List.replicate (k + 1) β) = d at *
    generalize C B B = b at *
    generalize C (List.replicate (k + 1) β) ((!β) :: List.replicate k β) = e1 at *
    generalize C B ((!β) :: List.replicate k β) = e2 at *
    generalize longRet (k + 1) = z at *
    linear_combination -(s * (1 + b + z)) * R1 + s * (c + z) * R2 + (1 + a + b - c - d) * hs

lemma cyc_rep {m : ℕ} (hm : 0 < m) (b : Bool) (i k : ℕ) :
    cyc (List.replicate m b) i k = List.replicate k b := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [cyc], fun x hx => ?_⟩
  simp only [cyc, List.mem_map, List.length_replicate] at hx
  obtain ⟨r, -, rfl⟩ := hx
  exact getD_rep (Nat.mod_lt _ hm)

/-- If some constant word survives, then the inverse determinant is strictly positive. -/
lemma pos_inv_det (k : ℕ) (D : Finset (List Bool)) (b : Bool) (hb : List.replicate k b ∉ D) :
    Pos (pen (G k D)).det⁻¹ := by
  have h0 := constantCoeff_det_pen (G k D)
  refine exp_pos (ode_inv (logDeriv_det k D) h0) (by simp) (fun n => ?_) ?_ (by simp [h0])
  · rw [coeff_mk]; split_ifs
    · exact le_rfl
    · positivity
  · rw [coeff_mk, ite_eq_right one_ne_zero, Nat.cast_pos, Finset.card_pos]
    refine ⟨List.replicate 1 b, Finset.mem_filter.mpr ⟨mem_strings.mpr (by simp), fun i _ => ?_⟩⟩
    rw [cyc_rep one_pos]; exact hb

end words

end Const

/-- The case of a constant word, from the identities of `core`. -/
theorem const' {A B : List Bool}
    (core : ∃ g : ℚ⟦X⟧, constantCoeff g = 1 ∧
      Zp A B * (PowerSeries.mk fun n => (2 : ℚ) ^ n - 2 * cntB A B n)
        = xi A B + w A * E A B * kap A B * g ∧
      Nonneg (Z A B * g) ∧
      g ^ 2 * (s * (s * ((1 + C A A + C B B) ^ 2 - 4 * C A B * C B A) + 4 * w A * E A B)) = 1)
    (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (hA : Constant A) (n : ℕ) : 2 * cntB A B n < 2 ^ n := by
  obtain ⟨g, g0, hY, -, hg⟩ := core
  have h2 := h.two
  have hB := h.len.symm
  have hne : ∀ b, B ≠ List.replicate A.length b := by
    intro b hb
    apply hj.other
    have h1 := hj.self
    refine ⟨h1.1, by have := h1.2.1; omega, ?_⟩
    rw [hb]; simp
  obtain ⟨β, hβ⟩ := hA
  obtain ⟨k, hk⟩ : ∃ k, A.length = k + 1 := ⟨A.length - 1, by omega⟩
  rw [hk] at hβ hB hne h2
  clear hk hj h
  subst hβ
  have hZ := Const.Zp_eq (β := β) hB hne
  have hpos := Const.pos_inv_det (k + 1)
    {List.replicate (k + 1) β, (!β) :: List.replicate k β, B} (!β) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, (hne _).symm⟩
      · rw [List.replicate_succ, List.replicate_succ]; cases β <;> simp
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        simp only [List.replicate_succ]; cases β <;> simp)
  have h0 := Trace.constantCoeff_det_pen
    (Trace.G (k + 1) {List.replicate (k + 1) β, (!β) :: List.replicate k β, B})
  have hinv := PowerSeries.mul_inv_cancel _ (show constantCoeff (Trace.pen (Trace.G (k + 1)
    {List.replicate (k + 1) β, (!β) :: List.replicate k β, B})).det ≠ 0 by
      rw [h0]; exact one_ne_zero)
  have hrest : Nonneg (C (List.replicate (k + 1) β) (List.replicate (k + 1) β) * C B B
      - C (List.replicate (k + 1) β) B * C B (List.replicate (k + 1) β)
      + w (List.replicate (k + 1) β) * E (List.replicate (k + 1) β) B
        * (kap (List.replicate (k + 1) β) B * g)) :=
    Const.nn_add (Const.nn_ab_sub_cd hB) (Const.nn_mul (Const.nn_mul (Const.nn_X_pow _)
      (Const.nn_E hB)) (Const.nn_kap_g (Nat.succ_pos k) hB hne g0 hg))
  generalize (Trace.pen (Trace.G (k + 1)
    {List.replicate (k + 1) β, (!β) :: List.replicate k β, B})).det = P at *
  obtain ⟨R, hR⟩ : ∃ R, R = xi (List.replicate (k + 1) β) B + w (List.replicate (k + 1) β)
    * E (List.replicate (k + 1) β) B * kap (List.replicate (k + 1) β) B * g := ⟨_, rfl⟩
  have hR' : R = C (List.replicate (k + 1) β) (List.replicate (k + 1) β)
      + (C (List.replicate (k + 1) β) (List.replicate (k + 1) β) * C B B
      - C (List.replicate (k + 1) β) B * C B (List.replicate (k + 1) β)
      + w (List.replicate (k + 1) β) * E (List.replicate (k + 1) β) B
        * (kap (List.replicate (k + 1) β) B * g)) := by rw [hR, xi]; ring
  have hRn : Nonneg R := by rw [hR']; exact Const.nn_add (Const.nn_C _ _) hrest
  have hR1 : 0 < coeff 1 R := by
    rw [hR', map_add, Const.cAA, ite_eq_left ⟨le_rfl, by omega⟩]
    linarith [hrest 1]
  rw [← hR, ← hZ] at hY
  generalize hYd : (PowerSeries.mk fun n => (2 : ℚ) ^ n
    - 2 * cntB (List.replicate (k + 1) β) B n) = Y at hY
  have hXY : X * Y = P⁻¹ * R := by linear_combination P⁻¹ * hY - X * Y * hinv
  have hYn : 0 < coeff n Y := by
    rw [← coeff_succ_X_mul, hXY, coeff_mul]
    exact Finset.sum_pos' (fun p _ => mul_nonneg (hpos _).le (hRn _))
      ⟨(n, 1), by simp, mul_pos (hpos n) hR1⟩
  rw [← hYd, coeff_mk, sub_pos] at hYn
  exact_mod_cast hYn

/-- If `A` repeats one letter then Bob wins with probability less than a half. -/
theorem const {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (hA : Constant A) (n : ℕ) : 2 * cntB A B n < 2 ^ n :=
  const' (core h) h hj hA n

end Connected.AliceBob
