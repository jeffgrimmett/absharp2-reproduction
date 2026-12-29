import Connected.AliceBob.Defs

/-!
# Short words, part 1: positivity of rational power series by computation

Polynomials are lists of integers, lowest degree first. For polynomials `D` (with `D(0) = 1`) and `N`
the checker `cert` establishes that every coefficient of `N / D` is non-negative, or positive. It
computes the first coefficients, and then uses a recurrence `S * (N / D) = polynomial`, where
`S = D * R`, to show that the ratio of consecutive coefficients stays at least `l / 64`.
The functions are written in continuation-passing style, with numbers forced to literals, and by
recursors, so that the kernel evaluates them quickly. Each is followed by its equations.
-/

namespace Connected.AliceBob.Short

open PowerSeries

noncomputable section

/-! ### Forcing numbers to literals -/

/-- `force n k = k n`; the kernel evaluates `n` before it passes it on. -/
def force {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k (Nat.succ m)) n

@[simp] theorem force_eq {β : Type} (n : ℕ) (k : ℕ → β) : force n k = k n := by
  cases n <;> rfl

def forceZ {β : Type} (z : ℤ) (k : ℤ → β) : β :=
  match z with
  | Int.ofNat n => force n fun n => k (Int.ofNat n)
  | Int.negSucc n => force n fun n => k (Int.negSucc n)

@[simp] theorem forceZ_eq {β : Type} (z : ℤ) (k : ℤ → β) : forceZ z k = k z := by
  cases z <;> simp [forceZ]

def forceL {β : Type} : List ℤ → (List ℤ → β) → β :=
  List.rec (fun k => k []) fun a _ ih k => forceZ a fun a => ih fun l => k (a :: l)

theorem forceL_cons {β : Type} (a : ℤ) (l : List ℤ) (k : List ℤ → β) :
    forceL (a :: l) k = forceZ a fun a => forceL l fun l => k (a :: l) := rfl

@[simp] theorem forceL_eq {β : Type} (l : List ℤ) (k : List ℤ → β) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [forceL_cons, forceZ_eq, ih]

/-! ### Polynomials as lists -/

/-- The power series with the given coefficients. -/
def P : List ℤ → ℚ⟦X⟧
  | [] => 0
  | a :: l => PowerSeries.C (a : ℚ) + X * P l

@[simp] theorem P_nil : P [] = 0 := rfl
theorem P_cons (a : ℤ) (l : List ℤ) : P (a :: l) = PowerSeries.C (a : ℚ) + X * P l := rfl

theorem P_one : P [1] = 1 := by simp [P_cons]

def addL : List ℤ → List ℤ → List ℤ :=
  List.rec (fun m => m) fun a l ih =>
    List.rec (a :: l) fun b m _ => Int.add a b :: ih m

theorem addL_nil (m : List ℤ) : addL [] m = m := rfl
theorem addL_cons_nil (a : ℤ) (l : List ℤ) : addL (a :: l) [] = a :: l := rfl
theorem addL_cons (a b : ℤ) (l m : List ℤ) : addL (a :: l) (b :: m) = (a + b) :: addL l m := rfl

theorem P_addL (l m : List ℤ) : P (addL l m) = P l + P m := by
  induction l generalizing m with
  | nil => simp [addL_nil]
  | cons a l ih =>
    cases m with
    | nil => simp [addL_cons_nil]
    | cons b m => simp only [addL_cons, P_cons, ih, Int.cast_add, map_add]; ring

def negL : List ℤ → List ℤ := List.rec [] fun a _ ih => Int.neg a :: ih

theorem negL_nil : negL [] = [] := rfl
theorem negL_cons (a : ℤ) (l : List ℤ) : negL (a :: l) = (-a) :: negL l := rfl

theorem P_negL (l : List ℤ) : P (negL l) = - P l := by
  induction l with
  | nil => simp [negL_nil]
  | cons a l ih => simp only [negL_cons, P_cons, ih, Int.cast_neg, map_neg]; ring

def smulL (c : ℤ) : List ℤ → List ℤ := List.rec [] fun a _ ih => Int.mul c a :: ih

theorem smulL_nil (c : ℤ) : smulL c [] = [] := rfl
theorem smulL_cons (c a : ℤ) (l : List ℤ) : smulL c (a :: l) = (c * a) :: smulL c l := rfl

theorem P_smulL (c : ℤ) (l : List ℤ) : P (smulL c l) = PowerSeries.C (c : ℚ) * P l := by
  induction l with
  | nil => simp [smulL_nil]
  | cons a l ih => simp only [smulL_cons, P_cons, ih, Int.cast_mul, map_mul]; ring

/-- `mulL l m = l * m`, skipping the zeros of `l`. -/
def mulL : List ℤ → List ℤ → List ℤ :=
  List.rec (fun _ => []) fun a _ ih m => Int.rec
    (fun n => Nat.rec (Int.ofNat 0 :: ih m)
      (fun n _ => addL (smulL (Int.ofNat (Nat.succ n)) m) (Int.ofNat 0 :: ih m)) n)
    (fun n => addL (smulL (Int.negSucc n) m) (Int.ofNat 0 :: ih m)) a

theorem mulL_nil (m : List ℤ) : mulL [] m = [] := rfl
theorem mulL_zero (l m : List ℤ) : mulL (Int.ofNat 0 :: l) m = 0 :: mulL l m := rfl
theorem mulL_pos (n : ℕ) (l m : List ℤ) : mulL (Int.ofNat (n + 1) :: l) m =
    addL (smulL (Int.ofNat (n + 1)) m) (0 :: mulL l m) := rfl
theorem mulL_neg (n : ℕ) (l m : List ℤ) : mulL (Int.negSucc n :: l) m =
    addL (smulL (Int.negSucc n) m) (0 :: mulL l m) := rfl

theorem P_zero_cons (l : List ℤ) : P (0 :: l) = X * P l := by simp [P_cons]

theorem P_mulL (l m : List ℤ) : P (mulL l m) = P l * P m := by
  induction l with
  | nil => simp [mulL_nil]
  | cons a l ih =>
    rcases a with (_ | n) | n
    · rw [mulL_zero, P_zero_cons, ih, P_cons]
      simp [mul_assoc]
    · rw [mulL_pos, P_addL, P_smulL, P_zero_cons, ih, P_cons]; ring
    · rw [mulL_neg, P_addL, P_smulL, P_zero_cons, ih, P_cons]; ring

def shiftL : ℕ → List ℤ → List ℤ
  | 0, l => l
  | n + 1, l => 0 :: shiftL n l

theorem P_shiftL (n : ℕ) (l : List ℤ) : P (shiftL n l) = X ^ n * P l := by
  induction n with
  | zero => simp [shiftL]
  | succ n ih => rw [shiftL, P_zero_cons, ih, pow_succ]; ring

/-- Put `a` in front, except for a zero in front of the empty list. -/
def consT (a : ℤ) : List ℤ → List ℤ
  | b :: t => a :: b :: t
  | [] =>
    match a with
    | Int.ofNat 0 => []
    | Int.ofNat (n + 1) => [Int.ofNat (n + 1)]
    | Int.negSucc n => [Int.negSucc n]

theorem P_consT (a : ℤ) (l : List ℤ) : P (consT a l) = P (a :: l) := by
  cases l with
  | cons b t => rfl
  | nil =>
    rcases a with (_ | n) | n
    · change (0 : ℚ⟦X⟧) = PowerSeries.C ((0 : ℤ) : ℚ) + X * 0
      simp
    · rfl
    · rfl

/-- Remove the zeros at the end. -/
def trim : List ℤ → List ℤ := List.rec [] fun a _ ih => consT a ih

theorem trim_cons (a : ℤ) (l : List ℤ) : trim (a :: l) = consT a (trim l) := rfl

theorem P_trim (l : List ℤ) : P (trim l) = P l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [trim_cons, P_consT, P_cons, ih, P_cons]

/-! ### Coefficients -/

/-- `∑ l_j y_j`. -/
def ldot : List ℤ → (ℕ → ℚ) → ℚ
  | [], _ => 0
  | a :: l, y => a * y 0 + ldot l fun j => y (j + 1)

/-- The coefficients of `f` from the `n`-th one down, continued by zeros. -/
def back (f : ℚ⟦X⟧) (n j : ℕ) : ℚ := if j ≤ n then coeff (n - j) f else 0

theorem ldot_congr (l : List ℤ) {y z : ℕ → ℚ} (h : ∀ j < l.length, y j = z j) :
    ldot l y = ldot l z := by
  induction l generalizing y z with
  | nil => rfl
  | cons a l ih =>
    simp only [ldot]
    rw [h 0 (by simp), ih fun j hj => h (j + 1) (by simpa using hj)]

theorem ldot_zero (l : List ℤ) : ldot l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ldot, ih]

theorem back_succ (f : ℚ⟦X⟧) (n j : ℕ) : back f (n + 1) (j + 1) = back f n j := by
  simp [back]

theorem coeff_P_mul (l : List ℤ) (f : ℚ⟦X⟧) (n : ℕ) : coeff n (P l * f) = ldot l (back f n) := by
  induction l generalizing n with
  | nil => simp [ldot]
  | cons a l ih =>
    rw [P_cons, add_mul, map_add, coeff_C_mul, mul_assoc, ldot]
    cases n with
    | zero =>
      have : (fun j => back f 0 (j + 1)) = fun _ => 0 := by funext j; simp [back]
      rw [this, ldot_zero]; simp [back]
    | succ n =>
      rw [coeff_succ_X_mul, ih]
      simp only [back_succ]
      have : coeff (n + 1) f = back f (n + 1) 0 := by simp [back]
      rw [this]

theorem coeff_P (l : List ℤ) (n : ℕ) : coeff n (P l) = (l.getD n 0 : ℤ) := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    rw [P_cons]
    cases n with
    | zero => simp
    | succ n => rw [map_add, coeff_succ_X_mul, ih, coeff_C]; simp

/-! ### The first coefficients of a quotient -/

/-- The integer `(p - n) - ∑ d_j s_j` as a difference of two natural numbers, passed to `k`. -/
def dot : List ℤ → List ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (fun _ p n k => k p n) fun c _ ih => List.rec (fun p n k => k p n) fun x s _ p n k =>
    Int.rec
      (fun a => Nat.rec (ih s p n k)
        (fun a _ => force (Nat.add n (Nat.mul (Nat.succ a) x)) fun n => ih s p n k) a)
      (fun a => force (Nat.add p (Nat.mul (Nat.succ a) x)) fun p => ih s p n k) c

theorem dot_nil (s : List ℕ) (p n : ℕ) (k : ℕ → ℕ → Bool) : dot [] s p n k = k p n := rfl
theorem dot_cons_nil (c : ℤ) (d : List ℤ) (p n : ℕ) (k : ℕ → ℕ → Bool) :
    dot (c :: d) [] p n k = k p n := rfl
theorem dot_zero (d : List ℤ) (x : ℕ) (s : List ℕ) (p n : ℕ) (k : ℕ → ℕ → Bool) :
    dot (Int.ofNat 0 :: d) (x :: s) p n k = dot d s p n k := rfl
theorem dot_pos (a : ℕ) (d : List ℤ) (x : ℕ) (s : List ℕ) (p n : ℕ) (k : ℕ → ℕ → Bool) :
    dot (Int.ofNat (a + 1) :: d) (x :: s) p n k = dot d s p (n + (a + 1) * x) k :=
  force_eq (n + (a + 1) * x) fun n => dot d s p n k
theorem dot_neg (a : ℕ) (d : List ℤ) (x : ℕ) (s : List ℕ) (p n : ℕ) (k : ℕ → ℕ → Bool) :
    dot (Int.negSucc a :: d) (x :: s) p n k = dot d s (p + (a + 1) * x) n k :=
  force_eq (p + (a + 1) * x) fun p => dot d s p n k

/-- The entries of a list, continued by zeros. -/
def ent (s : List ℕ) (j : ℕ) : ℚ := (s.getD j 0 : ℕ)

theorem dot_spec (d : List ℤ) (s : List ℕ) (p n : ℕ) (k : ℕ → ℕ → Bool) :
    ∃ p' n' : ℕ, dot d s p n k = k p' n' ∧ (p' : ℚ) - n' = p - n - ldot d (ent s) := by
  induction d generalizing s p n with
  | nil => exact ⟨p, n, dot_nil _ _ _ _, by simp [ldot]⟩
  | cons c d ih =>
    cases s with
    | nil =>
      refine ⟨p, n, dot_cons_nil _ _ _ _ _, ?_⟩
      have : ent [] = fun _ => 0 := by funext j; simp [ent]
      rw [this, ldot_zero]; ring
    | cons x s =>
      have e : (fun j => ent (x :: s) (j + 1)) = ent s := by funext j; simp [ent]
      have e0 : ent (x :: s) 0 = x := by simp [ent]
      rcases c with (_ | a) | a
      · obtain ⟨p', n', h, h'⟩ := ih s p n
        refine ⟨p', n', by rw [dot_zero, h], ?_⟩
        rw [h', ldot, e]; simp
      · obtain ⟨p', n', h, h'⟩ := ih s p (n + (a + 1) * x)
        refine ⟨p', n', by rw [dot_pos, h], ?_⟩
        rw [h', ldot, e, e0]; push_cast; simp; ring
      · obtain ⟨p', n', h, h'⟩ := ih s (p + (a + 1) * x) n
        refine ⟨p', n', by rw [dot_neg, h], ?_⟩
        rw [h', ldot, e, e0, Int.cast_negSucc]; push_cast; ring

/-- Put the next `N` coefficients of the quotient by `1 :: d` in front of `s`, and pass the result
to `k`; the answer is `false` when a coefficient is negative. -/
def gen (d : List ℤ) : ℕ → List ℤ → List ℕ → (List ℕ → Bool) → Bool :=
  Nat.rec (fun _ s k => k s) fun _ ih num s k => List.rec
    (dot d s 0 0 fun p n =>
      and (Nat.ble n p) (force (Nat.sub p n) fun v => ih [] (v :: s) k))
    (fun c num _ => dot d s c.toNat (Int.neg c).toNat fun p n =>
      and (Nat.ble n p) (force (Nat.sub p n) fun v => ih num (v :: s) k)) num

theorem gen_zero (d num : List ℤ) (s : List ℕ) (k : List ℕ → Bool) : gen d 0 num s k = k s := rfl
theorem gen_nil (d : List ℤ) (N : ℕ) (s : List ℕ) (k : List ℕ → Bool) : gen d (N + 1) [] s k =
    dot d s 0 0 fun p n => Nat.ble n p && force (p - n) fun v => gen d N [] (v :: s) k := rfl
theorem gen_cons (d : List ℤ) (N : ℕ) (c : ℤ) (num : List ℤ) (s : List ℕ) (k : List ℕ → Bool) :
    gen d (N + 1) (c :: num) s k = dot d s c.toNat (-c).toNat fun p n =>
      Nat.ble n p && force (p - n) fun v => gen d N num (v :: s) k := rfl

/-- `s` lists the first `n` coefficients of `f`, the last one first. -/
def Hist (f : ℚ⟦X⟧) (n : ℕ) (s : List ℕ) : Prop :=
  s.length = n ∧ ∀ j < n, ent s j = coeff (n - 1 - j) f

theorem Hist.back {f : ℚ⟦X⟧} {n : ℕ} {s : List ℕ} (h : Hist f n s) (j : ℕ) :
    ent s j = Short.back f n (j + 1) := by
  unfold Short.back
  split
  · rw [h.2 j (by omega)]; congr 2; omega
  · have := h.1; rw [ent, List.getD_eq_default _ _ (by omega)]; simp

theorem Hist.cons {f : ℚ⟦X⟧} {n v : ℕ} {s : List ℕ} (h : Hist f n s) (hv : (v : ℚ) = coeff n f) :
    Hist f (n + 1) (v :: s) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  cases j with
  | zero => simpa [ent] using hv
  | succ j =>
    have := h.2 j (by omega)
    simp only [ent, List.getD_cons_succ] at this ⊢
    rw [this]; congr 2; omega

theorem step {f : ℚ⟦X⟧} {d num : List ℤ} (hf : P (1 :: d) * f = P num) (n : ℕ) :
    coeff n f = (num.getD n 0 : ℤ) - ldot d (fun j => back f n (j + 1)) := by
  have := congrArg (coeff n) hf
  rw [coeff_P_mul, coeff_P, ldot] at this
  rw [← this]; simp [back]

theorem gen_sound {f : ℚ⟦X⟧} {d num : List ℤ} (hf : P (1 :: d) * f = P num) (N n : ℕ)
    (nm : List ℤ) (hnm : ∀ j, nm.getD j 0 = num.getD (n + j) 0) (s : List ℕ) (hs : Hist f n s)
    (k : List ℕ → Bool) (h : gen d N nm s k = true) : ∃ s', Hist f (n + N) s' ∧ k s' = true := by
  induction N generalizing n nm s with
  | zero => exact ⟨s, hs, h⟩
  | succ N ih =>
    have key : ∀ p n' : ℕ, (p : ℚ) - n' = (num.getD n 0 : ℤ) - ldot d (ent s) → n' ≤ p →
        Hist f (n + 1) ((p - n') :: s) := by
      intro p n' h1 h2
      refine hs.cons ?_
      rw [step hf, Nat.cast_sub h2, h1]
      congr 2; funext j; exact hs.back j
    have hN : n + (N + 1) = n + 1 + N := by omega
    rw [hN]
    cases nm with
    | nil =>
      obtain ⟨p, n', e, e'⟩ := dot_spec d s 0 0 fun p n =>
        Nat.ble n p && force (p - n) fun v => gen d N [] (v :: s) k
      rw [gen_nil, e, Bool.and_eq_true, force_eq] at h
      have h0 := hnm 0
      simp only [List.getD_nil, add_zero] at h0
      refine ih (n + 1) [] (fun j => ?_) _ (key p n' (by rw [e', ← h0]; simp)
        (Nat.le_of_ble_eq_true h.1)) h.2
      have := hnm (j + 1)
      rw [show n + 1 + j = n + (j + 1) by omega, ← this]; simp
    | cons c nm =>
      obtain ⟨p, n', e, e'⟩ := dot_spec d s c.toNat (-c).toNat fun p n =>
        Nat.ble n p && force (p - n) fun v => gen d N nm (v :: s) k
      rw [gen_cons, e, Bool.and_eq_true, force_eq] at h
      have h0 := hnm 0
      simp only [List.getD_cons_zero, add_zero] at h0
      have hc : ((c.toNat : ℚ)) - (-c).toNat = (c : ℚ) := by
        have := Int.toNat_sub_toNat_neg c
        exact_mod_cast this
      refine ih (n + 1) nm (fun j => ?_) _ (key p n' (by rw [e', hc, ← h0])
        (Nat.le_of_ble_eq_true h.1)) h.2
      have := hnm (j + 1)
      rw [show n + 1 + j = n + (j + 1) by omega, ← this]; simp

/-! ### The ratio certificate -/

/-- An upper bound for `2 ^ 16 * ∑ t_j y_j / y_0` when the ratios `y_j / y_(j+1)` are at least
`l / 64`. -/
def bnd (l : ℕ) : List ℤ → ℕ :=
  List.rec 0 fun v _ ih => Nat.add (Nat.mul 65536 v.toNat)
    (Nat.div (Nat.add (Nat.mul 64 ih) (Nat.sub l 1)) l)

theorem bnd_nil (l : ℕ) : bnd l [] = 0 := rfl
theorem bnd_cons (l : ℕ) (v : ℤ) (t : List ℤ) :
    bnd l (v :: t) = 65536 * v.toNat + (64 * bnd l t + (l - 1)) / l := rfl

theorem bnd_sound {l : ℕ} (hl : 0 < l) (t : List ℤ) (y : ℕ → ℚ) (h0 : ∀ j < t.length, 0 ≤ y j)
    (h : ∀ j, j + 1 < t.length → (l : ℚ) * y (j + 1) ≤ 64 * y j) :
    65536 * ldot t y ≤ bnd l t * y 0 := by
  induction t generalizing y with
  | nil => simp [ldot, bnd_nil]
  | cons v t ih =>
    have hy0 := h0 0 (by simp)
    have hv : (v : ℚ) * y 0 ≤ (v.toNat : ℚ) * y 0 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Int.self_le_toNat v) hy0
    have hc : (64 * bnd l t : ℚ) ≤ l * ((64 * bnd l t + (l - 1)) / l : ℕ) := by
      have h1 := Nat.div_add_mod (64 * bnd l t + (l - 1)) l
      have h2 := Nat.mod_lt (64 * bnd l t + (l - 1)) hl
      have : 64 * bnd l t ≤ l * ((64 * bnd l t + (l - 1)) / l) := by omega
      exact_mod_cast this
    have hl' : (0 : ℚ) < l := by exact_mod_cast hl
    have key : 65536 * ldot t (fun j => y (j + 1)) ≤
        ((64 * bnd l t + (l - 1)) / l : ℕ) * y 0 := by
      cases t with
      | nil => simp only [ldot, mul_zero]; positivity
      | cons a t =>
        have h1 := ih (fun j => y (j + 1)) (fun j hj => h0 (j + 1) (by simpa using hj))
          (fun j hj => h (j + 1) (by simpa using hj))
        have h2 := h 0 (by simp)
        refine h1.trans ?_
        rw [← mul_le_mul_iff_right₀ hl']
        calc (l : ℚ) * (bnd l (a :: t) * y (0 + 1)) = bnd l (a :: t) * (l * y (0 + 1)) := by ring
          _ ≤ bnd l (a :: t) * (64 * y 0) := by gcongr
          _ = (64 * bnd l (a :: t)) * y 0 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hc hy0
          _ = _ := by ring
    rw [ldot, bnd_cons]
    push_cast at key hc ⊢
    nlinarith

/-- The recurrence `S` keeps the ratio at least `l / 64`. -/
def closing (l : ℕ) : List ℤ → Bool
  | s₀ :: s₁ :: t => Nat.blt 0 l && decide (1 ≤ s₀) &&
      decide (l * (s₀ * 65536) ≤ 64 * (-s₁ * 65536 - bnd l (0 :: t)))
  | _ => false

/-- The first `W` ratios of `s` are at least `l / 64`. -/
def win (l : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (fun _ => true) fun _ ih => List.rec false fun x s _ => List.rec false
    (fun y _ _ => and (Nat.ble (Nat.mul l y) (Nat.mul 64 x)) (ih s)) s

theorem win_cons (l W x y : ℕ) (s : List ℕ) : win l (W + 1) (x :: y :: s) =
    (Nat.ble (l * y) (64 * x) && win l W (y :: s)) := rfl

theorem win_sound (l W : ℕ) (s : List ℕ) (h : win l W s = true) :
    ∀ j < W, j + 1 < s.length ∧ (l : ℚ) * ent s (j + 1) ≤ 64 * ent s j := by
  induction W generalizing s with
  | zero => intro j hj; omega
  | succ W ih =>
    match s, h with
    | [], h => exact absurd (show false = true from h) (by simp)
    | [_], h => exact absurd (show false = true from h) (by simp)
    | x :: y :: s, h =>
      rw [win_cons, Bool.and_eq_true] at h
      intro j hj
      cases j with
      | zero =>
        refine ⟨by simp, ?_⟩
        have := Nat.le_of_ble_eq_true h.1
        simp only [ent, List.getD_cons_succ, List.getD_cons_zero]
        exact_mod_cast this
      | succ j =>
        have := ih (y :: s) h.2 j (by omega)
        refine ⟨by simpa using this.1, ?_⟩
        simpa [ent] using this.2

theorem ratio_step {f : ℚ⟦X⟧} {S nR : List ℤ} (hf : P S * f = P nR) {l : ℕ}
    (hS : closing l S = true) {n : ℕ} (hn : nR.length ≤ n + 1) (hnS : S.length ≤ n + 2)
    (h0 : ∀ i ≤ n, 0 ≤ coeff i f)
    (h : ∀ i < n, n < i + S.length → (l : ℚ) * coeff i f ≤ 64 * coeff (i + 1) f) :
    (l : ℚ) * coeff n f ≤ 64 * coeff (n + 1) f := by
  match S, hS with
  | s₀ :: s₁ :: t, hS =>
    simp only [closing, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at hS
    obtain ⟨⟨hl, hs⟩, hc⟩ := hS
    have e := congrArg (coeff (n + 1)) hf
    rw [coeff_P_mul, coeff_P, List.getD_eq_default _ _ hn, ldot, ldot] at e
    simp only [List.length_cons] at hnS h
    have b := bnd_sound hl (0 :: t) (back f n)
      (fun j hj => by
        have : j ≤ n := by simp at hj; omega
        rw [back, ite_eq_left this]; exact h0 _ (by omega))
      (fun j hj => by
        have : j + 1 ≤ n := by simp at hj; omega
        rw [back, back, ite_eq_left this, ite_eq_left (by omega)]
        have := h (n - (j + 1)) (by omega) (by simp at hj; omega)
        rwa [show n - (j + 1) + 1 = n - j by omega] at this)
    rw [ldot] at b
    simp only [back_succ] at e b
    have b0 : back f (n + 1) 0 = coeff (n + 1) f := by simp [back]
    have b1 : back f (n + 1) (0 + 1) = coeff n f := by rw [back_succ]; simp [back]
    have b2 : back f n 0 = coeff n f := by simp [back]
    have e2 : (fun j => back f (n + 1) (j + 1 + 1)) = fun j => back f n (j + 1) := by
      funext j; rw [back_succ]
    simp only [b0, b2, Int.cast_zero, zero_mul, zero_add] at e b
    have hc' : (l : ℚ) * (s₀ * 65536) ≤ 64 * (-s₁ * 65536 - bnd l (0 :: t)) := by exact_mod_cast hc
    have hs' : (1 : ℚ) ≤ s₀ := by exact_mod_cast hs
    have hx := h0 n le_rfl
    set L := ldot t (fun j => back f n (j + 1)) with hL
    set x := coeff n f
    set z := coeff (n + 1) f
    have hm := mul_le_mul_of_nonneg_right hc' hx
    have : (s₀ : ℚ) * (l * x) ≤ s₀ * (64 * z) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)

/-- `z - ∑ d_j s_j`, used by `genZ` only. -/
def dotZ : List ℤ → List ℤ → ℤ → (ℤ → List ℤ) → List ℤ :=
  List.rec (fun _ z k => k z) fun c _ ih => List.rec (fun z k => k z) fun x s _ z k =>
    Int.rec
      (fun a => Nat.rec (ih s z k)
        (fun a _ => forceZ (Int.sub z (Int.mul (Int.ofNat (Nat.succ a)) x)) fun z => ih s z k) a)
      (fun a => forceZ (Int.add z (Int.mul (Int.ofNat (Nat.succ a)) x)) fun z => ih s z k) c

/-- The next `N` coefficients of a quotient by `1 :: d`, the last one first. Nothing is proved about
this list. -/
def genZ (d : List ℤ) : ℕ → List ℤ → List ℤ → List ℤ :=
  Nat.rec (fun _ s => s) fun _ ih num s =>
    dotZ d s (num.headD (Int.ofNat 0)) fun z => ih num.tail (z :: s)

/-- The multiplier `R` for the parameters `p` and `M`: the coefficients of `(64 - p t) / D` up to
`t ^ M`, or `1` if `p = 0`. -/
def mkR (d : List ℤ) (p M : ℕ) : List ℤ :=
  Nat.rec [Int.ofNat 1]
    (fun p _ => (genZ d (Nat.succ M) [Int.ofNat 64, Int.negSucc p] []).reverse) p

def allPos : List ℕ → Bool := List.rec true fun x _ ih => and (Nat.blt 0 x) ih

theorem allPos_cons (x : ℕ) (s : List ℕ) : allPos (x :: s) = (Nat.blt 0 x && allPos s) := rfl

theorem allPos_sound (s : List ℕ) (h : allPos s = true) : ∀ j < s.length, 0 < ent s j := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [allPos_cons, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa [ent] using h.1
    | succ j => simpa [ent] using ih h.2 j (by simpa using hj)

/-- The coefficients of `num / (1 :: d)` are non-negative, shown by `N` coefficients and the
recurrence `S` (of length `lS`), where `S = (1 :: d) * R`. The list of coefficients is passed on. -/
def cert (d num : List ℤ) (lR lS l N : ℕ) (k : List ℕ → Bool) : Bool :=
  Nat.ble (num.length + lR) (N + 1) && Nat.ble 1 N && gen d N num [] fun s => win l (lS - 1) s && k s

theorem length_addL (l m : List ℤ) : (addL l m).length = max l.length m.length := by
  induction l generalizing m with
  | nil => simp [addL_nil]
  | cons a l ih => cases m <;> simp [addL_cons_nil, addL_cons, ih]

theorem length_smulL (c : ℤ) (l : List ℤ) : (smulL c l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [smulL_cons, ih]

theorem length_mulL (l m : List ℤ) (hm : m ≠ []) : (mulL l m).length ≤ l.length + m.length - 1 := by
  have : 0 < m.length := List.length_pos_iff.2 hm
  induction l with
  | nil => simp [mulL_nil]
  | cons a l ih =>
    rcases a with (_ | n) | n
    · rw [mulL_zero]; simp; omega
    · rw [mulL_pos]; simp [length_addL, length_smulL]; omega
    · rw [mulL_neg]; simp [length_addL, length_smulL]; omega

theorem cert_sound {f : ℚ⟦X⟧} {d num R S : List ℤ} (hf : P (1 :: d) * f = P num) {l N : ℕ}
    (hR : R ≠ []) (hSR : P S = P (1 :: d) * P R) (hS : closing l S = true) (k : List ℕ → Bool)
    (h : cert d num R.length S.length l N k = true) :
    Nonneg f ∧ ∃ s, Hist f N s ∧ k s = true ∧ (allPos s = true → Pos f) := by
  simp only [cert, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  obtain ⟨s, hs, h4⟩ := gen_sound hf N 0 num (by simp) [] ⟨rfl, by simp⟩ _ h3
  rw [zero_add] at hs
  rw [Bool.and_eq_true] at h4
  have hw := win_sound l _ s h4.1
  have hl : 0 < l := by
    match S, hS with
    | s₀ :: s₁ :: t, hS =>
      simp only [closing, Bool.and_eq_true, Nat.blt_eq] at hS
      exact hS.1.1
  have hfS : P S * f = P (mulL num R) := by
    rw [hSR, P_mulL, ← hf]; ring
  have hlen : (mulL num R).length ≤ N := by
    have := length_mulL num R hR; omega
  have hSN : S.length ≤ N + 1 := by
    rcases Nat.eq_zero_or_pos (S.length - 1) with h | h
    · omega
    · have := (hw (S.length - 1 - 1) (by omega)).1
      rw [hs.1] at this; omega
  have hnn : ∀ i < N, 0 ≤ coeff i f := by
    intro i hi
    have := hs.2 (N - 1 - i) (by omega)
    rw [show N - 1 - (N - 1 - i) = i by omega] at this
    rw [← this]; simp [ent]
  have main : ∀ n, N ≤ n + 1 → (∀ i ≤ n, 0 ≤ coeff i f) ∧
      (∀ i < n, N < i + 1 + S.length → (l : ℚ) * coeff i f ≤ 64 * coeff (i + 1) f) := by
    intro n hn
    induction n, (show N - 1 ≤ n by omega) using Nat.le_induction with
    | base =>
      refine ⟨fun i hi => hnn i (by omega), fun i hi hi' => ?_⟩
      have := (hw (N - 2 - i) (by omega)).2
      rw [hs.2 _ (by omega), hs.2 _ (by omega)] at this
      rwa [show N - 1 - (N - 2 - i + 1) = i by omega,
        show N - 1 - (N - 2 - i) = i + 1 by omega] at this
    | succ n hn' ih =>
      obtain ⟨i1, i2⟩ := ih (by omega)
      have r := ratio_step hfS hS (n := n) (by omega) (by omega) i1
        (fun i hi hi' => i2 i hi (by omega))
      have hz : 0 ≤ coeff (n + 1) f := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℚ) l) (i1 n le_rfl)
        linarith
      refine ⟨fun i hi => ?_, fun i hi hi' => ?_⟩
      · rcases Nat.lt_or_ge n i with h | h
        · rwa [show i = n + 1 by omega]
        · exact i1 i h
      · rcases Nat.lt_or_ge i n with h | h
        · exact i2 i h hi'
        · rwa [show i = n by omega]
  refine ⟨fun n => (main (n + N) (by omega)).1 n (by omega), s, hs, h4.2, fun hp n => ?_⟩
  have hpos : ∀ i < N, 0 < coeff i f := by
    intro i hi
    have := hs.2 (N - 1 - i) (by omega)
    rw [show N - 1 - (N - 1 - i) = i by omega] at this
    rw [← this]; exact allPos_sound s hp _ (by rw [hs.1]; omega)
  induction n with
  | zero => exact hpos 0 (by omega)
  | succ n ih =>
    rcases Nat.lt_or_ge (n + 1) N with h | h
    · exact hpos _ h
    · have hS2 : 2 ≤ S.length := by
        match S, hS with
        | s₀ :: s₁ :: t, hS => simp
      have := (main (n + 1) (by omega)).2 n (by omega) (by omega)
      have hl' : (0 : ℚ) < l := by exact_mod_cast hl
      have := mul_pos hl' ih
      linarith

end

end Connected.AliceBob.Short
