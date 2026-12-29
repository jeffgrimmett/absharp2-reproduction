import Connected.AliceBob.ShortCase

/-!
# Short words, part 3: all pairs of words

A word is written as a number in base two. The overlaps of two words are found by comparing
remainders and quotients by powers of two, and written as a number again. The kernel goes through all
pairs of words and finds the overlaps of each pair in a table, a search tree; each entry of the table
has a certificate for `check`.
-/

namespace Connected.AliceBob.Short

open PowerSeries

noncomputable section

/-! ### Words as numbers -/

/-- The number whose digits in base two are the letters. -/
def num : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat * 2 ^ l.length + num l

theorem num_lt (l : List Bool) : num l < 2 ^ l.length := by
  induction l with
  | nil => simp [num]
  | cons b l ih => cases b <;> simp [num, pow_succ] <;> omega

theorem num_inj {l m : List Bool} (h : l.length = m.length) (e : num l = num m) : l = m := by
  induction l generalizing m with
  | nil => exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons b l ih =>
    match m, h with
    | c :: m, h =>
      have hl : l.length = m.length := by simpa using h
      have h1 := num_lt l
      have h2 := num_lt m
      rw [num, num, hl] at e
      rw [hl] at h1
      cases b <;> cases c <;> simp at e ⊢
      · exact ih hl e
      · omega
      · omega
      · exact ih hl e

theorem num_drop (l : List Bool) (i : ℕ) : num (l.drop i) = num l % 2 ^ (l.length - i) := by
  induction l generalizing i with
  | nil => simp [num]
  | cons b l ih =>
    cases i with
    | zero => exact (Nat.mod_eq_of_lt (num_lt (b :: l))).symm
    | succ i =>
      rw [List.drop_succ_cons, ih, num, List.length_cons, Nat.add_sub_add_right,
        ← Nat.sub_add_cancel (Nat.sub_le l.length i)]
      obtain ⟨c, hc⟩ : 2 ^ (l.length - i) ∣ b.toNat * 2 ^ l.length :=
        Dvd.dvd.mul_left (pow_dvd_pow 2 (Nat.sub_le _ _)) _
      rw [Nat.sub_add_cancel (Nat.sub_le l.length i), hc, Nat.mul_add_mod]

theorem num_take (l : List Bool) (i : ℕ) (hi : i ≤ l.length) :
    num (l.take (l.length - i)) = num l / 2 ^ i := by
  induction l with
  | nil => simp [num]
  | cons b l ih =>
    rcases Nat.eq_or_lt_of_le hi with h | h
    · rw [← h, Nat.sub_self, List.take_zero, Nat.div_eq_of_lt (by rw [h]; exact num_lt _)]; rfl
    · have h : i ≤ l.length := by simpa [Nat.lt_succ_iff] using h
      rw [List.length_cons, Nat.succ_sub h, List.take_succ_cons, num, ih h, num, List.length_take,
        Nat.min_eq_left (Nat.sub_le _ _)]
      have : b.toNat * 2 ^ l.length = 2 ^ i * (b.toNat * 2 ^ (l.length - i)) := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' h]
      rw [this, Nat.mul_add_div (by positivity)]

theorem natBeq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem overlap_iff {U V : List Bool} {k i : ℕ} (hU : U.length = k) (hV : V.length = k)
    (h1 : 1 ≤ i) (h2 : i < k) : Overlap U V i ↔ num U % 2 ^ (k - i) = num V / 2 ^ i := by
  have e1 := num_drop U i
  have e2 := num_take V i (by omega)
  rw [hU] at e1
  rw [hV] at e2
  rw [← e1, ← e2, Overlap, hU]
  constructor
  · rintro ⟨-, -, h⟩; rw [h]
  · intro h; exact ⟨h1, h2, num_inj (by simp [hU, hV]) h⟩

/-! ### Overlaps as numbers -/

/-- The number with digit `p j` at `2 ^ j`, for `j < w`. -/
def mskP (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | w + 1 => cond (p w) (mskP p w + 2 ^ w) (mskP p w)

theorem mskP_lt (p : ℕ → Bool) (w : ℕ) : mskP p w < 2 ^ w := by
  induction w with
  | zero => simp [mskP]
  | succ w ih => rw [mskP, pow_succ]; cases p w <;> simp <;> omega

theorem mskP_gt {p q : ℕ → Bool} {j w : ℕ} (hj : j < w) (h1 : p j = true) (h2 : q j = false)
    (h : ∀ i, j < i → i < w → p i = q i) : mskP q w < mskP p w := by
  induction w, hj using Nat.le_induction with
  | base =>
    rw [Nat.succ_eq_add_one, mskP, mskP, h1, h2]
    have := mskP_lt q j
    simp; omega
  | succ w hw ih =>
    have := ih fun i a b => h i a (by omega)
    rw [mskP, mskP, h w hw (by omega)]
    cases q w <;> simp <;> omega

/-- The `w` lowest digits in base two, the highest first. -/
def bits (w m : ℕ) : List ℤ :=
  Nat.rec [] (fun w ih => Int.ofNat (Nat.mod (Nat.div m (Nat.pow 2 w)) 2) :: ih) w

theorem bits_succ (w m : ℕ) : bits (w + 1) m = Int.ofNat (m / 2 ^ w % 2) :: bits w m := rfl

theorem bits_add (w x y : ℕ) : bits w (x + 2 ^ w * y) = bits w x := by
  induction w generalizing y with
  | zero => rfl
  | succ w ih =>
    have e : 2 ^ (w + 1) * y = 2 ^ w * (2 * y) := by ring
    rw [bits_succ, bits_succ, e, ih, Nat.add_mul_div_left _ _ (by positivity)]
    congr 2; omega

theorem bits_mskP (p : ℕ → Bool) (w i : ℕ) (hi : i < w) :
    (bits w (mskP p w)).getD i 0 = if p (w - 1 - i) then 1 else 0 := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    have hlt := mskP_lt p w
    have e : mskP p (w + 1) = mskP p w + 2 ^ w * (p w).toNat := by
      rw [mskP]; cases p w <;> simp
    rw [e, bits_succ, bits_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt]
    cases i with
    | zero => cases h : p w <;> simp [h]
    | succ i => rw [List.getD_cons_succ, ih i (by omega)]; congr 3; omega

theorem length_bits (w m : ℕ) : (bits w m).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [bits_succ, ih]

/-- The comparison of the last `j + 1` letters of `U` with the first `j + 1` letters of `V`. -/
def cmp (k U V j : ℕ) : Bool := Nat.beq (U % 2 ^ (j + 1)) (V / 2 ^ (k - (j + 1)))

/-- `mskP (cmp k U V)`, written out for speed. -/
def msk (k U V : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun w ih => Bool.rec ih (Nat.add ih (Nat.pow 2 w))
    (Nat.beq (Nat.mod U (Nat.pow 2 (Nat.succ w)))
      (Nat.div V (Nat.pow 2 (Nat.sub k (Nat.succ w)))))

theorem msk_eq (k U V w : ℕ) : msk k U V w = mskP (cmp k U V) w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [mskP, ← ih]
    change (Bool.rec (msk k U V w) (msk k U V w + 2 ^ w) (cmp k U V w) : ℕ) = _
    cases cmp k U V w <;> rfl

/-- The overlaps of two words of length `k` as a number. -/
def mw (k : ℕ) (U V : List Bool) : ℕ := msk k (num U) (num V) (k - 1)

theorem cmp_iff {U V : List Bool} {k i : ℕ} (hU : U.length = k) (hV : V.length = k)
    (h1 : 1 ≤ i) (h2 : i < k) : cmp k (num U) (num V) (k - 1 - i) = true ↔ Overlap U V i := by
  rw [overlap_iff hU hV h1 h2, cmp, natBeq_iff, show k - 1 - i + 1 = k - i by omega,
    show k - (k - i) = i by omega]

/-- The list of coefficients of an overlap polynomial. -/
def lst (k m : ℕ) : List ℤ := Int.ofNat 0 :: bits (k - 1) m

theorem C_eq {U V : List Bool} {k : ℕ} (hk : 0 < k) (hU : U.length = k) (hV : V.length = k) :
    C U V = P (lst k (mw k U V)) := by
  ext i
  rw [coeff_P, C, coeff_mk, ov, lst]
  cases i with
  | zero => simp [Overlap]
  | succ i =>
    rw [List.getD_cons_succ]
    by_cases h : i + 1 < k
    · rw [mw, msk_eq, bits_mskP _ _ _ (by omega)]
      have := cmp_iff hU hV (i := i + 1) (by omega) h
      rw [show k - 1 - (i + 1) = k - 1 - 1 - i by omega] at this
      by_cases h' : Overlap U V (i + 1)
      · simp [h', this.2 h']
      · have : cmp k (num U) (num V) (k - 1 - 1 - i) = false := by
          rw [← Bool.not_eq_true, this]; exact h'
        simp [h', this]
    · rw [List.getD_eq_default _ _ (by rw [length_bits]; omega)]
      have : ¬ Overlap U V (i + 1) := fun h' => h (hU ▸ h'.2.1)
      simp [this]

theorem mw_lt {A B : List Bool} {k j : ℕ} (hA : A.length = k) (hB : B.length = k)
    (hj : FirstShift A B j) : mw k B B < mw k A A := by
  have h1 := hj.self.1
  have h2 : j < k := hA ▸ hj.self.2.1
  rw [mw, mw, msk_eq, msk_eq]
  refine mskP_gt (j := k - 1 - j) (by omega) ((cmp_iff hA hA h1 h2).2 hj.self) ?_ ?_
  · rw [← Bool.not_eq_true, cmp_iff hB hB h1 h2]; exact hj.other
  · intro i a b
    have := hj.before (k - 1 - i) (by omega)
    rw [← cmp_iff hA hA (by omega) (by omega), ← cmp_iff hB hB (by omega) (by omega),
      show k - 1 - (k - 1 - i) = i by omega] at this
    exact Bool.eq_iff_iff.2 this

/-! ### The table -/

/-- A search tree. The leaves have a key and a certificate. -/
inductive Tree
  | leaf (key t : ℕ)
  | node (p : ℕ) (l r : Tree)

def Tree.has (T : Tree) (K : ℕ) : Bool :=
  Tree.rec (fun key _ => Nat.beq K key) (fun p _ _ l r => Bool.rec r l (Nat.ble (Nat.succ K) p)) T

def Tree.all (f : ℕ → ℕ → Bool) : Tree → Bool
  | .leaf key t => f key t
  | .node _ l r => l.all f && r.all f

theorem Tree.node_all {f : ℕ → ℕ → Bool} {p : ℕ} {l r : Tree} (hl : l.all f = true)
    (hr : r.all f = true) : (Tree.node p l r).all f = true := by
  rw [Tree.all, hl, hr]; rfl

theorem Tree.has_all {f : ℕ → ℕ → Bool} {T : Tree} {K : ℕ} (h : T.has K = true)
    (ha : T.all f = true) : ∃ t, f K t = true := by
  induction T with
  | leaf key t => exact ⟨t, by rw [Nat.eq_of_beq_eq_true h]; exact ha⟩
  | node p l r hl hr =>
    rw [Tree.all, Bool.and_eq_true] at ha
    change (Bool.rec (r.has K) (l.has K) (Nat.ble (K + 1) p) : Bool) = true at h
    cases hp : Nat.ble (K + 1) p <;> rw [hp] at h
    · exact hr h ha.2
    · exact hl h ha.1

/-- Four numbers below `2 ^ (k - 1)` as one. -/
def key (k a b c d : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul a (Nat.pow 2 (k - 1))) b)
    (Nat.pow 2 (k - 1))) c) (Nat.pow 2 (k - 1))) d

theorem key_eq (k a b c d : ℕ) :
    key k a b c d = ((a * 2 ^ (k - 1) + b) * 2 ^ (k - 1) + c) * 2 ^ (k - 1) + d := rfl

/-- `check` for a key and its certificate. -/
def chk (k K t : ℕ) : Bool :=
  forceL (lst k (K / 2 ^ (k - 1) / 2 ^ (k - 1) / 2 ^ (k - 1))) fun a =>
  forceL (lst k (K / 2 ^ (k - 1) / 2 ^ (k - 1) % 2 ^ (k - 1))) fun b =>
  forceL (lst k (K / 2 ^ (k - 1) % 2 ^ (k - 1))) fun c =>
  forceL (lst k (K % 2 ^ (k - 1))) fun d => check k a b c d t

theorem chk_key {k a b c d t : ℕ} (hb : b < 2 ^ (k - 1)) (hc : c < 2 ^ (k - 1))
    (hd : d < 2 ^ (k - 1)) (h : chk k (key k a b c d) t = true) :
    check k (lst k a) (lst k b) (lst k c) (lst k d) t = true := by
  have e : ∀ x y : ℕ, y < 2 ^ (k - 1) → (x * 2 ^ (k - 1) + y) / 2 ^ (k - 1) = x := fun x y h => by
    rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h, add_zero]
  have e' : ∀ x y : ℕ, y < 2 ^ (k - 1) → (x * 2 ^ (k - 1) + y) % 2 ^ (k - 1) = y := fun x y h => by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  simpa only [chk, forceL_eq, key_eq, e _ _ hb, e _ _ hc, e _ _ hd, e' _ _ hb, e' _ _ hc, e' _ _ hd]
    using h

/-! ### The loop over all pairs -/

/-- Look up the overlaps `c`, `d`, the larger one first. -/
def look (k : ℕ) (T : Tree) (a b c d : ℕ) : Bool :=
  Bool.rec (force (key k a b c d) T.has) (force (key k a b d c) T.has) (Nat.blt c d)

/-- All words `V` of the list `ws` (words with their self-overlaps) for a word `U` with
self-overlaps `a`. -/
def loopV (k : ℕ) (T : Tree) (U a : ℕ) : List (ℕ × ℕ) → Bool :=
  List.rec true fun x _ ih => Prod.rec (fun V b => Bool.rec
    (and (force (msk k U V (Nat.sub k 1)) fun c => force (msk k V U (Nat.sub k 1)) fun d =>
      look k T a b c d) ih) ih (Nat.ble a b)) x

theorem loopV_cons (k : ℕ) (T : Tree) (U a V b : ℕ) (ws : List (ℕ × ℕ)) :
    loopV k T U a ((V, b) :: ws) = cond (Nat.ble a b) (loopV k T U a ws)
      (force (msk k U V (k - 1)) (fun c => force (msk k V U (k - 1)) fun d => look k T a b c d) &&
        loopV k T U a ws) := by
  change (Bool.rec (force (msk k U V (k - 1)) (fun c => force (msk k V U (k - 1)) fun d =>
    look k T a b c d) && loopV k T U a ws) (loopV k T U a ws) (Nat.ble a b) : Bool) = _
  cases Nat.ble a b <;> rfl

/-- The words `U = u, ..., u + n - 1`; with `alt` only those with an overlap at 2. -/
def loopU (k : ℕ) (alt : Bool) (T : Tree) (ws : List (ℕ × ℕ)) (u : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => force (u + n) (fun U => force (msk k U U (k - 1)) fun a =>
      cond (Nat.beq U 0 || (alt && Nat.beq (a / 2 ^ (k - 3) % 2) 0)) true (loopV k T U a ws)) &&
      loopU k alt T ws u n

/-- The words below `n` with their self-overlaps. -/
def words (k : ℕ) : ℕ → List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool :=
  Nat.rec (fun ws f => f ws) fun n ih ws f =>
    force (msk k n n (Nat.sub k 1)) fun a => ih ((n, a) :: ws) f

theorem words_succ (k n : ℕ) (ws : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → Bool) :
    words k (n + 1) ws f = words k n ((n, msk k n n (k - 1)) :: ws) f :=
  force_eq (msk k n n (k - 1)) fun a => words k n ((n, a) :: ws) f

def loop (k : ℕ) (alt : Bool) (T : Tree) (u n : ℕ) : Bool :=
  words k (2 ^ k) [] fun ws => loopU k alt T ws u n

theorem words_sound (k n : ℕ) (ws : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → Bool)
    (h : words k n ws f = true) : ∃ ws', f ws' = true ∧ (∀ x ∈ ws, x ∈ ws') ∧
      ∀ V < n, (V, msk k V V (k - 1)) ∈ ws' := by
  induction n generalizing ws with
  | zero => exact ⟨ws, h, fun _ h => h, by simp⟩
  | succ n ih =>
    rw [words_succ] at h
    obtain ⟨ws', h1, h2, h3⟩ := ih _ h
    refine ⟨ws', h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), fun V hV => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hV with h | h
    · exact h3 V h
    · subst h; exact h2 _ List.mem_cons_self

theorem loopV_sound {k : ℕ} {T : Tree} {U a : ℕ} {ws : List (ℕ × ℕ)} (h : loopV k T U a ws = true)
    {V b : ℕ} (hV : (V, b) ∈ ws) (hab : b < a) :
    look k T a b (msk k U V (k - 1)) (msk k V U (k - 1)) = true := by
  induction ws with
  | nil => simp at hV
  | cons x ws ih =>
    obtain ⟨V', b'⟩ := x
    rw [loopV_cons, force_eq, force_eq] at h
    rcases List.mem_cons.1 hV with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have : Nat.ble a b = false := by
        rw [← Bool.not_eq_true]; intro h; exact absurd (Nat.le_of_ble_eq_true h) (by omega)
      rw [this, Bool.cond_false, Bool.and_eq_true] at h
      exact h.1
    · refine ih ?_ e
      cases h' : Nat.ble a b' <;> rw [h'] at h
      · rw [Bool.cond_false, Bool.and_eq_true] at h; exact h.2
      · exact h

theorem loopU_sound {k : ℕ} {alt : Bool} {T : Tree} {ws : List (ℕ × ℕ)} {u n : ℕ}
    (h : loopU k alt T ws u n = true) {U : ℕ} (h1 : u ≤ U) (h2 : U < u + n) (h0 : U ≠ 0)
    (ha : alt = true → msk k U U (k - 1) / 2 ^ (k - 3) % 2 ≠ 0) :
    loopV k T U (msk k U U (k - 1)) ws = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loopU, Bool.and_eq_true, force_eq, force_eq] at h
    rcases Nat.lt_or_ge U (u + n) with h' | h'
    · exact ih h.2 h'
    · obtain rfl : U = u + n := by omega
      have : (Nat.beq (u + n) 0 ||
          (alt && Nat.beq (msk k (u + n) (u + n) (k - 1) / 2 ^ (k - 3) % 2) 0)) = false := by
        rw [Bool.or_eq_false_iff]
        constructor
        · rw [← Bool.not_eq_true, natBeq_iff]; exact h0
        · cases alt
          · rfl
          · rw [Bool.true_and, ← Bool.not_eq_true, natBeq_iff]; exact ha rfl
      rw [this] at h
      exact h.1

/-- What the computations give for a pair of words. -/
def Covered (A B : List Bool) : Prop :=
  ∃ a b c d t, C A A = P a ∧ C B B = P b ∧
    ((C A B = P c ∧ C B A = P d) ∨ (C A B = P d ∧ C B A = P c)) ∧ check A.length a b c d t = true

theorem mw_lt_pow (k : ℕ) (U V : List Bool) : mw k U V < 2 ^ (k - 1) := by
  rw [mw, msk_eq]; exact mskP_lt _ _

theorem covered_of_loop {k u n j : ℕ} {alt : Bool} {T : Tree} (hT : T.all (chk k) = true)
    (hl : loop k alt T u n = true) {A B : List Bool} (hk : 3 ≤ k) (hA : A.length = k)
    (hB : B.length = k) (h1 : u ≤ num A) (h2 : num A < u + n) (h0 : num A ≠ 0)
    (ha : alt = true → Overlap A A 2) (hj : FirstShift A B j) : Covered A B := by
  obtain ⟨ws, hw, -, hw'⟩ := words_sound _ _ _ _ hl
  have hV := hw' (num B) (hB ▸ num_lt B)
  have h3 := loopU_sound hw h1 h2 h0 fun h => by
    have h := (cmp_iff hA hA (by omega) (by omega)).2 (ha h)
    have hb := bits_mskP (cmp k (num A) (num A)) (k - 1) 1 (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    rw [show m + 3 - 1 - 1 - 1 = m + 3 - 1 - 2 by omega, h, ← msk_eq] at hb
    simp only [show m + 3 - 1 = m + 1 + 1 by omega, bits_succ, List.getD_cons_succ,
      List.getD_cons_zero, ite_true] at hb
    simp only [show m + 3 - 1 = m + 1 + 1 by omega, show m + 3 - 3 = m by omega]
    intro h'
    rw [h'] at hb
    exact absurd hb (by decide)
  have h4 := loopV_sound h3 hV (mw_lt hA hB hj)
  change look k T (mw k A A) (mw k B B) (mw k A B) (mw k B A) = true at h4
  have hk0 : 0 < k := by omega
  have hlt := mw_lt_pow k
  rw [look, force_eq, force_eq] at h4
  cases hc : Nat.blt (mw k A B) (mw k B A) <;> rw [hc] at h4
  · obtain ⟨t, ht⟩ := T.has_all h4 hT
    exact ⟨_, _, _, _, t, C_eq hk0 hA hA, C_eq hk0 hB hB, .inl ⟨C_eq hk0 hA hB, C_eq hk0 hB hA⟩,
      by
        rw [hA]; exact chk_key (hlt _ _) (hlt _ _) (hlt _ _) ht⟩
  · obtain ⟨t, ht⟩ := T.has_all h4 hT
    exact ⟨_, _, _, _, t, C_eq hk0 hA hA, C_eq hk0 hB hB, .inr ⟨C_eq hk0 hA hB, C_eq hk0 hB hA⟩,
      by
        rw [hA]; exact chk_key (hlt _ _) (hlt _ _) (hlt _ _) ht⟩

/-! ### Exchange of the two letters -/

theorem overlap_not (U V : List Bool) (i : ℕ) :
    Overlap (U.map not) (V.map not) i ↔ Overlap U V i := by
  have hi : Function.Injective (List.map not) :=
    List.map_injective_iff.2 (by intro a b; cases a <;> cases b <;> simp)
  rw [Overlap, Overlap, List.length_map, ← List.map_drop, ← List.map_take, hi.eq_iff]

theorem C_not (U V : List Bool) : C (U.map not) (V.map not) = C U V := by
  ext i; simp [C, ov, overlap_not]

theorem firstShift_not {A B : List Bool} {j : ℕ} (h : FirstShift A B j) :
    FirstShift (A.map not) (B.map not) j :=
  ⟨(overlap_not _ _ _).2 h.self, fun h' => h.other ((overlap_not _ _ _).1 h'), fun i hi => by
    rw [overlap_not, overlap_not]; exact h.before i hi⟩

theorem covered_not {A B : List Bool} (h : Covered (A.map not) (B.map not)) : Covered A B := by
  simpa only [Covered, C_not, List.length_map] using h

theorem num_eq_zero {l : List Bool} (h : num l = 0) : l = List.replicate l.length false := by
  refine num_inj (by simp) (h.trans ?_)
  generalize l.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, num, ← ih]; simp

/-- It suffices to go through the words that begin with the letter `false`. -/
theorem covered {k j : ℕ} {alt : Bool} {T : Tree} (hT : T.all (chk k) = true)
    (hl : ∀ U < 2 ^ (k - 1), ∃ u n, u ≤ U ∧ U < u + n ∧ loop k alt T u n = true)
    {A B : List Bool} (hk : 3 ≤ k) (hA : A.length = k) (hB : B.length = k)
    (hc : ¬ Constant A) (ha : alt = true → Overlap A A 2) (hj : FirstShift A B j) :
    Covered A B := by
  have main : ∀ {A B : List Bool}, A.length = k → B.length = k → ¬ Constant A →
      (alt = true → Overlap A A 2) → FirstShift A B j → A.head? = some false → Covered A B := by
    intro A B hA hB hc ha hj hh
    have hlt : num A < 2 ^ (k - 1) := by
      match A, hh with
      | b :: l, hh =>
        obtain rfl : b = false := by simpa using hh
        have := num_lt l
        rw [List.length_cons] at hA
        rw [num, show k - 1 = l.length by omega]; simpa using this
    obtain ⟨u, n, h1, h2, h3⟩ := hl _ hlt
    exact covered_of_loop hT h3 hk hA hB h1 h2 (fun h => hc ⟨false, num_eq_zero h⟩) ha hj
  match hh : A.head? with
  | none => rw [List.head?_eq_none_iff] at hh; simp [hh] at hA; omega
  | some false => exact main hA hB hc ha hj hh
  | some true =>
    refine covered_not (main (by simpa using hA) (by simpa using hB) ?_ ?_ (firstShift_not hj) ?_)
    · rintro ⟨b, hb⟩
      refine hc ⟨!b, ?_⟩
      have := congrArg (List.map not) hb
      simpa [show not ∘ not = id by funext b; simp] using this
    · intro h; exact (overlap_not _ _ _).2 (ha h)
    · simp [hh]

end

/-! ### Reading the table -/

open Lean Elab Term Meta in
/-- `short_table "k₁ t₁ k₂ t₂ ..."` is the search tree with the keys `k₁ < k₂ < ...` and the
certificates `t₁, t₂, ...`. The kernel sees the resulting term only. -/
elab "short_table " s:str : term => do
  let ns := (s.getString.split Char.isWhitespace).toStringList.filter (· ≠ "") |>.map String.toNat!
  let rec pairs : List ℕ → List (ℕ × ℕ)
    | a :: b :: l => (a, b) :: pairs l
    | _ => []
  let tab := (pairs ns).toArray
  let rec build (fuel lo hi : ℕ) : Expr :=
    match fuel with
    | 0 => mkApp2 (mkConst ``Tree.leaf) (mkRawNatLit tab[lo]!.1) (mkRawNatLit tab[lo]!.2)
    | fuel + 1 =>
      if hi ≤ lo + 1 then
        mkApp2 (mkConst ``Tree.leaf) (mkRawNatLit tab[lo]!.1) (mkRawNatLit tab[lo]!.2)
      else
        let mid := (lo + hi) / 2
        mkApp3 (mkConst ``Tree.node) (mkRawNatLit tab[mid]!.1) (build fuel lo mid)
          (build fuel mid hi)
  return build 64 0 tab.size

end Connected.AliceBob.Short
