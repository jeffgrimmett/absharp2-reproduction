import Connected.AliceBob.GFCount

/-!
# The numbers quoted for `HH` vs `HT`

The recurrence of the paper: condition on the next bit, given Bob's lead `d` and the last toss.
Here heads is `false` and tails is `true`.
-/

namespace Connected.AliceBob

namespace Example

/-- Bob's lead. -/
def lead (x : List Bool) : ℤ := occ [false, true] x - occ [false, false] x

/-- The sum of `f` (final lead) over the continuations of `r` tosses, given the last toss and
the current lead. -/
def walk (f : ℤ → ℤ) : ℕ → Bool → ℤ → ℤ
  | 0, _, d => f d
  | r + 1, false, d => walk f r false (d - 1) + walk f r true (d + 1)
  | r + 1, true, d => walk f r false d + walk f r true d

/-- The strings of length `n + 1`, by their first letter. -/
theorem sum_cons (n : ℕ) (f : List Bool → ℤ) :
    ∑ x ∈ strings (n + 1), f x = ∑ y ∈ strings n, f (false :: y) + ∑ y ∈ strings n, f (true :: y) := by
  have inj : ∀ b : Bool, Function.Injective (fun y : List Bool => b :: y) := fun b x y h => by
    simpa using h
  rw [← Finset.sum_image (f := f) (fun x _ y _ h => inj false h),
    ← Finset.sum_image (f := f) (fun x _ y _ h => inj true h), ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_union, Finset.mem_image, GF.mem_strings]
    constructor
    · intro hx
      rcases x with _ | ⟨b, x⟩
      · simp at hx
      · have : x.length = n := by simpa using hx
        cases b
        · exact Or.inl ⟨x, this, rfl⟩
        · exact Or.inr ⟨x, this, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [hy]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 h2
    simp at hz

theorem occ_two (x : List Bool) (a b c d : Bool) :
    occ [a, b] (x ++ [c] ++ [d]) = occ [a, b] (x ++ [c]) + if a = c ∧ b = d then 1 else 0 := by
  have e : ([a, b] <:+ x ++ [c] ++ [d]) ↔ (a = c ∧ b = d) := by
    rw [show x ++ [c] ++ [d] = x ++ [c, d] by simp]
    constructor
    · intro h
      have := (List.suffix_of_suffix_length_le h (List.suffix_append x [c, d]) (by simp)).eq_of_length
        (by simp)
      simpa using this
    · rintro ⟨rfl, rfl⟩; exact List.suffix_append _ _
  rw [GF.occ_snoc (by simp)]
  simp only [e]

theorem lead_step (x : List Bool) (c d : Bool) : lead (x ++ [c] ++ [d]) =
    lead (x ++ [c]) + (if c = false then (if d = true then 1 else -1) else 0) := by
  simp only [lead, occ_two]
  cases c <;> cases d <;> simp <;> ring

theorem walk_eq (f : ℤ → ℤ) (r : ℕ) : ∀ (x : List Bool) (c : Bool),
    ∑ y ∈ strings r, f (lead (x ++ [c] ++ y)) = walk f r c (lead (x ++ [c])) := by
  induction r with
  | zero => intro x c; simp [strings, walk]
  | succ r ih =>
    intro x c
    rw [sum_cons]
    have e : ∀ d : Bool, ∑ y ∈ strings r, f (lead (x ++ [c] ++ d :: y))
        = walk f r d (lead (x ++ [c] ++ [d])) := fun d => by
      rw [← ih (x ++ [c]) d]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    rw [e, e, lead_step, lead_step]
    cases c <;> simp [walk, sub_eq_add_neg]

/-- One step on lists of consecutive values. -/
def step (p : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (List.zipWith (· + ·) p.1 (p.2.drop 2), List.zipWith (· + ·) (p.1.drop 1) (p.2.drop 1))

/-- The values at the leads `-N + r, ..., N - r` after `r` steps. -/
def table (f : ℤ → ℤ) (N : ℕ) : ℕ → List ℤ × List ℤ
  | 0 => let l := (List.range (2 * N + 1)).map fun i : ℕ => f ((i : ℤ) - N); (l, l)
  | r + 1 => step (table f N r)

theorem table_get (f : ℤ → ℤ) (N r : ℕ) (hr : r ≤ N) :
    (∀ i < 2 * (N - r) + 1, (table f N r).1[i]? =
      some (walk f r false ((i : ℤ) - (N - r : ℕ)))) ∧
    (∀ i < 2 * (N - r) + 1, (table f N r).2[i]? =
      some (walk f r true ((i : ℤ) - (N - r : ℕ)))) := by
  induction r with
  | zero =>
    constructor <;> intro i h <;> simp only [Nat.sub_zero] at h ⊢ <;>
      simp only [table, List.getElem?_map, walk] <;> simp [h]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e1 : ∀ i : ℕ, (i : ℤ) - (N - r : ℕ) = i - (N - (r + 1) : ℕ) - 1 := fun i => by omega
    have e2 : ∀ i : ℕ, ((2 + i : ℕ) : ℤ) - (N - r : ℕ) = i - (N - (r + 1) : ℕ) + 1 :=
      fun i => by omega
    have e3 : ∀ i : ℕ, ((1 + i : ℕ) : ℤ) - (N - r : ℕ) = i - (N - (r + 1) : ℕ) := fun i => by omega
    constructor <;> intro i h <;>
      simp only [table, step, List.getElem?_zipWith, List.getElem?_drop, walk]
    · rw [h1 i (by omega), h2 (2 + i) (by omega), e1, e2]
    · rw [h1 (1 + i) (by omega), h2 (1 + i) (by omega), e3]

/-- The sum of `f` (final lead) over all strings of length `n + 1`. -/
theorem sum_eq (f : ℤ → ℤ) (n : ℕ) : ∑ x ∈ strings (n + 1), f (lead x)
    = (table f n n).1.headD 0 + (table f n n).2.headD 0 := by
  have h0 : ∀ c, lead [c] = 0 := by decide
  have e : ∀ c : Bool, ∑ y ∈ strings n, f (lead (c :: y)) = walk f n c 0 := fun c => by
    have := walk_eq f n [] c
    simpa [h0] using this
  obtain ⟨h1, h2⟩ := table_get f n n le_rfl
  have h1 := h1 0 (by omega)
  have h2 := h2 0 (by omega)
  simp only [Nat.sub_self, Nat.cast_zero, sub_zero] at h1 h2
  rw [sum_cons, e, e, List.headD_eq_head?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.head?_eq_getElem?, h1, h2]
  rfl

/-- The indicator that Bob leads. -/
def bobLeads (d : ℤ) : ℤ := if 0 < d then 1 else 0
/-- The indicator that Alice leads. -/
def aliceLeads (d : ℤ) : ℤ := if d < 0 then 1 else 0

theorem cntB_eq (n : ℕ) : (cntB [false, false] [false, true] (n + 1) : ℤ)
    = (table bobLeads n n).1.headD 0 + (table bobLeads n n).2.headD 0 := by
  rw [← sum_eq, cntB, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bobLeads, lead, sub_pos, Nat.cast_lt]

theorem cntA_eq (n : ℕ) : (cntA [false, false] [false, true] (n + 1) : ℤ)
    = (table aliceLeads n n).1.headD 0 + (table aliceLeads n n).2.headD 0 := by
  rw [← sum_eq, cntA, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [aliceLeads, lead, sub_neg, Nat.cast_lt]

end Example

open Example

/-- The table of Section 2.3 for `00` vs `01`. -/
theorem table_values : (List.map (fun n => (cntB [false, false] [false, true] n : ℤ)
    - cntA [false, false] [false, true] n) [3, 4, 5, 6, 7, 8]) = [1, 2, 3, 7, 14, 24] := by
  have e : ∀ n, (cntB [false, false] [false, true] (n + 1) : ℤ) - cntA [false, false] [false, true]
      (n + 1) = (table bobLeads n n).1.headD 0 + (table bobLeads n n).2.headD 0
        - ((table aliceLeads n n).1.headD 0 + (table aliceLeads n n).2.headD 0) := fun n => by
    rw [cntB_eq, cntA_eq]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_nil, e 2, e 3, e 4, e 5, e 6, e 7]
  decide +kernel

/-- The counts for 100 tosses, as the recurrence gives them. -/
theorem hundred : ∃ x y : ℤ, (cntA [false, false] [false, true] 100 : ℤ) = x ∧
    (cntB [false, false] [false, true] 100 : ℤ) = y ∧
    y - x = 35738289179539587978601128016 ∧
    45764 * 2 ^ 100 < 100000 * x ∧ 100000 * x < 45765 * 2 ^ 100 ∧
    48583 * 2 ^ 100 < 100000 * y ∧ 100000 * y < 48584 * 2 ^ 100 := by
  refine ⟨_, _, cntA_eq 99, cntB_eq 99, ?_⟩
  decide +kernel

theorem win_of {c : ℕ} {x : ℤ} (h : (c : ℤ) = x) : (c : ℚ) / 2 ^ 100 = x / 2 ^ 100 := by
  rw [← h]; simp

/-- The difference for 100 tosses. -/
theorem delta_hundred : winB [false, false] [false, true] 100 - winA [false, false] [false, true] 100
    = 35738289179539587978601128016 / 2 ^ 100 := by
  obtain ⟨x, y, hx, hy, h, -⟩ := hundred
  have h' : (y : ℚ) - x = 35738289179539587978601128016 := by exact_mod_cast h
  rw [winA, winB, win_of hx, win_of hy, ← sub_div, h']

/-- The two winning probabilities for 100 tosses, to five places. -/
theorem win_hundred :
    45764 / 100000 < winA [false, false] [false, true] 100 ∧
    winA [false, false] [false, true] 100 < 45765 / 100000 ∧
    48583 / 100000 < winB [false, false] [false, true] 100 ∧
    winB [false, false] [false, true] 100 < 48584 / 100000 := by
  obtain ⟨x, y, hx, hy, -, h1, h2, h3, h4⟩ := hundred
  rw [winA, winB, win_of hx, win_of hy]
  have h1 : (45764 : ℚ) * 2 ^ 100 < 100000 * x := by exact_mod_cast h1
  have h2 : (100000 : ℚ) * x < 45765 * 2 ^ 100 := by exact_mod_cast h2
  have h3 : (48583 : ℚ) * 2 ^ 100 < 100000 * y := by exact_mod_cast h3
  have h4 : (100000 : ℚ) * y < 48584 * 2 ^ 100 := by exact_mod_cast h4
  have p : (0 : ℚ) < 2 ^ 100 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

end Connected.AliceBob
