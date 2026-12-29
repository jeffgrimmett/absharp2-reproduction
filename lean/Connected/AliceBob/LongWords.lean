import Connected.AliceBob.Defs

/-!
# Long words: the combinatorics of overlaps

Words of length `k` are read as functions on `ℕ`, of which only the values below `k` matter.
-/

namespace Connected.AliceBob.Long

/-- `Overlap` for functions. -/
def O (k : ℕ) (f g : ℕ → Bool) (i : ℕ) : Prop := 1 ≤ i ∧ i < k ∧ ∀ x, x + i < k → f (x + i) = g x

/-- `f` is constant below `k`. -/
def Cst (k : ℕ) (f : ℕ → Bool) : Prop := ∀ x, x < k → f x = f 0

theorem overlap_iff {U V : List Bool} (h : U.length = V.length) (i : ℕ) :
    Overlap U V i ↔ O U.length (fun x => U.getD x false) (fun x => V.getD x false) i := by
  unfold Overlap O
  refine and_congr_right fun _ => and_congr_right fun hi => ?_
  constructor
  · intro e x hx
    have := congrArg (fun l : List Bool => l.getD x false) e
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take] at this ⊢
    rw [ite_eq_left (by omega)] at this
    rw [Nat.add_comm x i]; exact this
  · intro e
    refine List.ext_getElem (by simp; omega) fun x h1 h2 => ?_
    simp only [List.length_drop] at h1
    have := e x (by omega)
    dsimp only at this
    simp only [List.getElem_drop, List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    rw [← this]; congr 1; omega

theorem constant_of_cst {U : List Bool} (h : Cst U.length fun x => U.getD x false) : Constant U := by
  refine ⟨U.getD 0 false, List.ext_getElem (by simp) fun x h1 h2 => ?_⟩
  have := h x h1
  dsimp only at this
  simp only [List.getElem_replicate]
  rw [← this, List.getD_eq_getElem _ _ h1]

variable {k : ℕ} {f g : ℕ → Bool}

theorem O.sub {p q : ℕ} (hp : O k f f p) (hq : O k f f q) (h : p < q) (hk : p + q ≤ k) :
    O k f f (q - p) := by
  refine ⟨by omega, by have := hq.2.1; omega, fun x hx => ?_⟩
  by_cases hxq : x + q < k
  · have h1 := hq.2.2 x hxq
    have h2 := hp.2.2 (x + (q - p)) (by omega)
    rw [show x + (q - p) + p = x + q by omega] at h2
    rw [← h2, h1]
  · have h1 := hq.2.2 (x - p) (by omega)
    have h2 := hp.2.2 (x - p) (by omega)
    rw [show x - p + p = x by omega] at h2
    rw [show x - p + q = x + (q - p) by omega] at h1
    rw [h1, h2]

theorem O.cst (h : O k f f 1) : Cst k f := by
  intro x
  induction x with
  | zero => exact fun _ => rfl
  | succ x ih => exact fun hx => (h.2.2 x hx).trans (ih (by omega))

theorem O.comp {i h : ℕ} (hi : O k f g i) (hh : O k g f h) (hk : i + h < k) : O k f f (i + h) := by
  refine ⟨by have := hi.1; omega, hk, fun x hx => ?_⟩
  rw [show x + (i + h) = x + h + i by omega, hi.2.2 _ (by omega), hh.2.2 _ (by omega)]

theorem no45 (h1 : ¬ O k f f 1) (hk : 9 ≤ k) (h4 : O k f f 4) : ¬ O k f f 5 :=
  fun h => h1 (h4.sub h (by omega) (by omega))

theorem no46 (h2 : ¬ O k f f 2) (hk : 10 ≤ k) (h4 : O k f f 4) : ¬ O k f f 6 :=
  fun h => h2 (h4.sub h (by omega) (by omega))

theorem no3 (h1 : ¬ O k f f 1) (h2 : ¬ O k f f 2) (hk : 10 ≤ k) (h3 : O k f f 3) :
    ¬ O k f f 4 ∧ ¬ O k f f 5 ∧ ¬ O k f f 7 ∧ ¬ O k f f 8 := by
  have h4 : ¬ O k f f 4 := fun h => h1 (h3.sub h (by omega) (by omega))
  have h5 : ¬ O k f f 5 := fun h => h2 (h3.sub h (by omega) (by omega))
  refine ⟨h4, h5, fun h => h4 (h3.sub h (by omega) (by omega)), fun h => ?_⟩
  rcases Nat.lt_or_ge 10 k with hk' | hk'
  · exact h5 (h3.sub h (by omega) (by omega))
  obtain rfl : k = 10 := by omega
  refine h1 ⟨le_refl _, by omega, fun x hx => ?_⟩
  have a := h3.2.2
  have b := h.2.2
  have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega)
  have a3 := a 3 (by omega); have a4 := a 4 (by omega); have a5 := a 5 (by omega)
  have a6 := a 6 (by omega); have b0 := b 0 (by omega); have b1 := b 1 (by omega)
  norm_num at a0 a1 a2 a3 a4 a5 a6 b0 b1
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
  all_goals norm_num; simp_all

/-- A word of period two has no odd period. -/
theorem alt_odd (h1 : ¬ O k f f 1) (h2 : O k f f 2) {m : ℕ} (hm : 2 * m + 3 ≤ k) :
    ¬ O k f f (2 * m + 1) := by
  induction m with
  | zero => exact h1
  | succ m ih =>
    exact fun h => ih (by omega) (by simpa [mul_add] using h2.sub h (by omega) (by omega))

theorem O.two (h : O k f f 2) (x m : ℕ) (hx : x + 2 * m < k) : f (x + 2 * m) = f x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih (by omega), show x + 2 * (m + 1) = x + 2 * m + 2 by omega]
    exact h.2.2 _ (by omega)

/-- Alternating words have the same self-overlaps. -/
theorem alt_same {j : ℕ} (hc : ¬ Cst k f) (hf : O k f f 2) (hg : O k g g 2) (hj : O k f f j) :
    O k g g j := by
  refine ⟨hj.1, hj.2.1, fun x hx => ?_⟩
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · exact hg.two x m hx
  · refine absurd (fun x hx => ?_) hc
    have h0 := hj.2.2 0 (by have := hj.2.1; omega)
    rw [show 0 + (2 * m + 1) = 1 + 2 * m by omega, hf.two 1 m (by have := hj.2.1; omega)] at h0
    rcases Nat.even_or_odd' x with ⟨r, rfl | rfl⟩
    · simpa using hf.two 0 r (by omega)
    · rw [← h0, show 2 * r + 1 = 1 + 2 * r by omega]; exact hf.two 1 r (by omega)

theorem alt_other {i h : ℕ} (h2 : O k f f 2) (hg : ¬ O k g g 2) (hi : O k f g i) (hh : O k g f h) :
    k ≤ i + h + 1 := by
  by_contra hlt
  refine hg ⟨by omega, h2.2.1, fun x hx => ?_⟩
  by_cases hx2 : x + 2 + i < k
  · rw [← hi.2.2 _ hx2, ← hi.2.2 x (by omega), show x + 2 + i = x + i + 2 by omega]
    exact h2.2.2 _ (by omega)
  · have e1 := hh.2.2 (x - h) (by omega)
    have e2 := hh.2.2 (x - h + 2) (by omega)
    rw [show x - h + h = x by omega] at e1
    rw [show x - h + 2 + h = x + 2 by omega] at e2
    rw [e1, e2]; exact h2.2.2 _ (by omega)

/-- The two common strings are not both constant. -/
theorem not_both {i h : ℕ} (hc : ¬ Cst k f) (hi : O k f g i) (hi' : O k f g (i + 1))
    (hh : O k g f h) (hh' : O k g f (h + 1)) : k ≤ i + h := by
  by_contra hlt
  have hlt : i + h < k := by omega
  have hn := (hi.comp hh hlt).2.2
  have up : ∀ y, i ≤ y → y + 1 < k → f (y + 1) = f y := by
    intro y hy hyk
    have e1 := hi.2.2 (y - i) (by omega)
    have e2 := hi'.2.2 (y - i) (by omega)
    rw [show y - i + i = y by omega] at e1
    rw [show y - i + (i + 1) = y + 1 by omega] at e2
    rw [e1, e2]
  have lo : ∀ y, y + 1 + h < k → f (y + 1) = f y := by
    intro y hy
    rw [← hh.2.2 _ hy, ← hh'.2.2 y (by omega), show y + 1 + h = y + (h + 1) by omega]
  refine hc (O.cst ⟨le_refl _, by have := hi'.2.1; omega, fun y hy => ?_⟩)
  by_cases h1 : i ≤ y
  · exact up y h1 hy
  · exact lo y (by omega)

/-- A first overlap at shift one whose common string is constant. -/
theorem not_one {h : ℕ} (hc : ¬ Cst k f) (hi : O k f g 1) (hi' : O k f g 2) (hh : O k g f h) :
    k ≤ 1 + h := by
  by_contra hlt
  have hlt : 1 + h < k := by omega
  have hn := (hi.comp hh hlt).2.2 0 (by omega)
  have up : ∀ y, 1 + y < k → f (1 + y) = f 1 := by
    intro y
    induction y with
    | zero => exact fun _ => rfl
    | succ y ih =>
      intro hy
      rw [← ih (by omega)]
      have e1 := hi.2.2 y (by omega)
      have e2 := hi'.2.2 y (by omega)
      rw [show 1 + (y + 1) = y + 2 by omega, show 1 + y = y + 1 by omega, e1, e2]
  have h0 : f 1 = f 0 := by rw [← hn, Nat.zero_add, up h hlt]
  refine hc fun x hx => ?_
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · rfl
  · rw [← h0, ← up (x - 1) (by omega)]; congr 1; omega

/-- A common period `3` cannot occur when the least cross-overlaps are at shifts of sum six. -/
theorem no36 {i h : ℕ} (hne : ∃ x, x < k ∧ f x ≠ g x) (hk : 9 ≤ k)
    (hi : O k f g i) (hh : O k g f h) (hs : i + h = 6)
    (mi : ∀ j < i, ¬ O k f g j) (mh : ∀ j < h, ¬ O k g f j) (h3 : O k f f 3) : False := by
  have pf := h3.2.2
  have pg : ∀ x, x + 3 < k → g (x + 3) = g x := by
    intro x hx
    by_cases hx2 : x + 3 + i < k
    · rw [← hi.2.2 _ hx2, ← hi.2.2 x (by omega), show x + 3 + i = x + i + 3 by omega]
      exact pf _ (by omega)
    · have e1 := hh.2.2 (x - h) (by omega)
      have e2 := hh.2.2 (x - h + 3) (by omega)
      rw [show x - h + h = x by omega] at e1
      rw [show x - h + 3 + h = x + 3 by omega] at e2
      rw [e1, e2]; exact pf _ (by omega)
  have key : ∀ (u v : ℕ → Bool) (j : ℕ), 3 ≤ j → j ≤ 6 → (∀ x, x + 3 < k → u (x + 3) = u x) →
      (∀ x, x + 3 < k → v (x + 3) = v x) → (∀ x, x + j < k → u (x + j) = v x) →
      ∀ x, x + (j - 3) < k → u (x + (j - 3)) = v x := by
    intro u v j hj hj6 pu pv hu x hx
    by_cases hxj : x + j < k
    · rw [← hu x hxj, ← pu _ (by omega)]; congr 1; omega
    · have e1 := pv (x - 3) (by omega)
      have e2 := hu (x - 3) (by omega)
      rw [show x - 3 + 3 = x by omega] at e1
      rw [e1, ← e2]; congr 1; omega
  have hi1 := hi.1
  have hh1 := hh.1
  obtain ⟨x, hx, hfg⟩ := hne
  rcases Nat.lt_trichotomy i 3 with h' | h' | h'
  · exact mh (h - 3) (by omega) ⟨by omega, by omega, key g f h (by omega) (by omega) pg pf hh.2.2⟩
  · subst h'
    exact hfg (key f g 3 (by omega) (by omega) pf pg hi.2.2 x (by omega))
  · exact mi (i - 3) (by omega) ⟨by omega, by omega, key f g i (by omega) (by omega) pf pg hi.2.2⟩

/-- When the least cross-overlaps are at shifts `i`, `h` with `i + h ≤ k / 2`, both words are
segments of one string of least period `i + h`, which determines the overlaps. -/
theorem periodic {i h : ℕ} (hne : ∃ x, x < k ∧ f x ≠ g x)
    (hi : O k f g i) (hh : O k g f h) (hk : 2 * (i + h) ≤ k)
    (mi : ∀ j < i, ¬ O k f g j) (mh : ∀ j < h, ¬ O k g f j) {x : ℕ} (hx1 : 1 ≤ x)
    (hx : x + (i + h) ≤ k) :
    (O k f f x ↔ i + h ∣ x) ∧ (O k g g x ↔ i + h ∣ x) ∧
    (O k f g x ↔ i ≤ x ∧ i + h ∣ x - i) ∧ (O k g f x ↔ h ≤ x ∧ i + h ∣ x - h) := by
  have hi1 := hi.1
  have hh1 := hh.1
  obtain ⟨n, hn⟩ : ∃ n, n = i + h := ⟨_, rfl⟩
  rw [← hn] at hk hx ⊢
  have red : ∀ u : ℕ → Bool, (∀ x, x + n < k → u (x + n) = u x) → ∀ x, x < k → u x = u (x % n) := by
    intro u hu x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hxk
      by_cases hxn : x < n
      · rw [Nat.mod_eq_of_lt hxn]
      · rw [Nat.mod_eq_sub_mod (by omega), ← ih (x - n) (by omega) (by omega),
          ← hu (x - n) (by omega)]
        congr 1; omega
  have pf := (hi.comp hh (by omega)).2.2
  have pg := (hh.comp hi (by omega)).2.2
  rw [← hn] at pf
  rw [Nat.add_comm h i, ← hn] at pg
  set α : ℤ → Bool := fun y => f (y % n).toNat with hα
  have hnz : (n : ℤ) ≠ 0 := by omega
  have αmod : ∀ y z : ℤ, y % n = z % n → α y = α z := fun y z e => by simp only [hα, e]
  have αnat : ∀ x : ℕ, x < k → f x = α x := by
    intro x hx
    rw [red f pf x hx, hα]
    norm_cast
  have αg : ∀ x : ℕ, x < k → g x = α (x + i) := by
    intro x hx
    have hxn := Nat.mod_lt x (show 0 < n by omega)
    rw [red g pg x hx, ← hi.2.2 (x % n) (by omega), αnat _ (by omega)]
    refine αmod _ _ ?_
    push_cast
    rw [Int.emod_add_emod]
  have gen : ∀ (u v : ℕ → Bool) (p q : ℤ), (∀ x : ℕ, x < k → u x = α (x + p)) →
      (∀ x : ℕ, x < k → v x = α (x + q)) → ∀ x, 1 ≤ x → x + n ≤ k →
      (O k u v x ↔ ∀ y : ℤ, α (y + (x + p - q)) = α y) := by
    intro u v p q hu hv x hx1 hx
    constructor
    · rintro ⟨-, -, e⟩ y
      have h0 := Int.emod_nonneg (y - q) hnz
      have h1 := Int.emod_lt_of_pos (y - q) (show (0 : ℤ) < n by omega)
      obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
      have e1 := e r (by omega)
      rw [hu _ (by omega), hv _ (by omega)] at e1
      have e2 : ((r : ℤ)) % n = (y - q) % n := by rw [← hr, Int.emod_emod_of_dvd _ (dvd_refl _)]
      have e3 : (n : ℤ) ∣ r - (y - q) := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 e2)
      rw [αmod (y + (x + p - q)) ((r + x : ℕ) + p), e1, αmod (r + q) y]
      · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd
          (by rwa [show (r : ℤ) + q - y = r - (y - q) by ring]))
      · refine (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ?_)).symm
        push_cast
        rwa [show (r : ℤ) + x + p - (y + (x + p - q)) = r - (y - q) by ring]
    · intro e
      refine ⟨hx1, by omega, fun y hy => ?_⟩
      rw [hu _ hy, hv _ (by omega), ← e (y + q)]
      congr 1; push_cast; ring
  have αg0 : ∀ x : ℕ, x < k → f x = α (x + 0) := fun x hx => by rw [add_zero]; exact αnat x hx
  have small : ∀ r : ℤ, 0 < r → r < n → ¬ ∀ y : ℤ, α (y + r) = α y := by
    intro r hr0 hrn hr
    rcases lt_trichotomy r (i : ℤ) with h' | h' | h'
    · refine mi (i - r.toNat) (by omega) ((gen f g 0 i αg0 αg _ (by omega) (by omega)).2 fun y => ?_)
      rw [← hr]; congr 1; omega
    · obtain ⟨x, hx, hfg⟩ := hne
      exact hfg (by rw [αnat x hx, αg x hx, ← h', hr])
    · refine mh (r.toNat - i) (by omega) ((gen g f i 0 αg αg0 _ (by omega) (by omega)).2 fun y => ?_)
      rw [← hr y]; congr 1; omega
  have per : ∀ r : ℤ, (∀ y : ℤ, α (y + r) = α y) ↔ (n : ℤ) ∣ r := by
    intro r
    constructor
    · intro hr
      by_contra hnd
      have h0 := Int.emod_nonneg r hnz
      have h1 := Int.emod_lt_of_pos r (show (0 : ℤ) < n by omega)
      refine small (r % n) (lt_of_le_of_ne h0 fun e => hnd (Int.dvd_of_emod_eq_zero e.symm)) h1
        fun y => ?_
      rw [← hr y]
      exact αmod _ _ (by rw [Int.add_emod_emod])
    · intro hr y
      exact αmod _ _ (by rw [Int.add_emod, Int.emod_eq_zero_of_dvd hr, add_zero, Int.emod_emod_of_dvd _ (dvd_refl _)])
  have cr : ∀ (j : ℕ) (z : ℤ), ((n : ℤ) ∣ z ↔ (n : ℤ) ∣ (x : ℤ) - j) → (j ≤ x) →
      ((n : ℤ) ∣ z ↔ n ∣ x - j) := by
    intro j z hz hj
    rw [hz, ← Int.natCast_dvd_natCast, Nat.cast_sub hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gen f f 0 0 αg0 αg0 x hx1 hx, per, add_zero, sub_zero, Int.natCast_dvd_natCast]
  · rw [gen g g i i αg αg x hx1 hx, per, add_sub_cancel_right, Int.natCast_dvd_natCast]
  · by_cases hj : i ≤ x
    · rw [gen f g 0 i αg0 αg x hx1 hx, per, cr i _ (by rw [add_zero]) hj]
      simp [hj]
    · exact iff_of_false (mi x (by omega)) fun e => hj e.1
  · by_cases hj : h ≤ x
    · rw [gen g f i 0 αg αg0 x hx1 hx, per, cr h _ ?_ hj]
      · simp [hj]
      · rw [show (x : ℤ) + i - 0 = x - h + n by omega]
        exact dvd_add_self_right
    · exact iff_of_false (mh x (by omega)) fun e => hj e.1

end Connected.AliceBob.Long
