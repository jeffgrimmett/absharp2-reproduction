import Connected.AliceBob.Defs

/-!
# Alice and Bob: counts of strings that avoid both words

Lower bounds for the number `lin A B n` of linear strings, and the number `circ A B m` of circular
strings, that contain neither `A` nor `B` (Section 7 of the paper).
-/

namespace Connected.AliceBob.Logs

theorem mem_strings {n : ℕ} {x : List Bool} : x ∈ strings n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [strings]
  | succ n ih =>
    simp only [strings, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [ih.1 hy]
    · intro h
      have hne : x ≠ [] := by rintro rfl; simp at h
      have h1 : x.dropLast.length = n := by simp [h]
      have h2 := List.dropLast_append_getLast hne
      cases hb : x.getLast hne
      · left; exact ⟨_, ih.2 h1, by rw [← hb]; exact h2⟩
      · right; exact ⟨_, ih.2 h1, by rw [← hb]; exact h2⟩

theorem append_inj_card (b : Bool) (S : Finset (List Bool)) :
    (S.image (fun x => x ++ [b])).card = S.card :=
  Finset.card_image_of_injective _ (List.append_left_injective [b])

theorem disj (S T : Finset (List Bool)) :
    Disjoint (S.image (fun x => x ++ [false])) (T.image (fun x => x ++ [true])) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_image] at hx hy
  obtain ⟨a, _, rfl⟩ := hx
  obtain ⟨b, _, h⟩ := hy
  have := (List.append_inj' h rfl).2
  simp at this

theorem card_strings (n : ℕ) : (strings n).card = 2 ^ n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings, Finset.card_union_of_disjoint (disj _ _), append_inj_card, append_inj_card, ih]
    ring

/-- `x` contains neither word. -/
def Avoids (A B x : List Bool) : Prop :=
  ∀ y U z, x = y ++ U ++ z → U ≠ A ∧ U ≠ B

open Classical in
/-- The linear strings of length `n` that contain neither word. -/
noncomputable def linS (A B : List Bool) (n : ℕ) : Finset (List Bool) :=
  (strings n).filter (Avoids A B)

/-- The number of linear strings of length `n` that contain neither word. -/
noncomputable def lin (A B : List Bool) (n : ℕ) : ℕ := (linS A B n).card

theorem mem_linS {A B x : List Bool} {n : ℕ} : x ∈ linS A B n ↔ x.length = n ∧ Avoids A B x := by
  classical
  simp [linS, mem_strings]

theorem Avoids.mid {A B x y z : List Bool} (h : Avoids A B (y ++ x ++ z)) : Avoids A B x := by
  intro p U q e
  exact h (y ++ p) U (q ++ z) (by simp [e])

theorem lin_short {A B : List Bool} (hl : A.length = B.length) {n : ℕ} (hn : n < A.length) :
    lin A B n = 2 ^ n := by
  rw [lin, ← card_strings]
  congr 1
  ext x
  rw [mem_linS, mem_strings]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro y U z e
  have : x.length = y.length + U.length + z.length := by
    rw [e, List.length_append, List.length_append]
  constructor <;> rintro rfl <;> omega

theorem lin_rec {A B : List Bool} (hl : A.length = B.length) {n : ℕ} (hn : A.length ≤ n + 1) :
    2 * lin A B n ≤ lin A B (n + 1) + 2 * lin A B (n + 1 - A.length) := by
  classical
  have key : (linS A B n).image (fun x => x ++ [false]) ∪ (linS A B n).image (fun x => x ++ [true])
      ⊆ linS A B (n + 1) ∪ ((linS A B (n + 1 - A.length)).image (fun x => x ++ A) ∪
        (linS A B (n + 1 - A.length)).image (fun x => x ++ B)) := by
    intro w hw
    have hw' : ∃ x b, x ∈ linS A B n ∧ x ++ [b] = w := by
      simp only [Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨x, h, e⟩ | ⟨x, h, e⟩
      exacts [⟨x, _, h, e⟩, ⟨x, _, h, e⟩]
    obtain ⟨x, b, hx, rfl⟩ := hw'
    rw [mem_linS] at hx
    by_cases hav : Avoids A B (x ++ [b])
    · exact Finset.mem_union_left _ (mem_linS.2 ⟨by simp [hx.1], hav⟩)
    · refine Finset.mem_union_right _ ?_
      unfold Avoids at hav
      push Not at hav
      obtain ⟨y, U, z, e, hU⟩ := hav
      have hU : U = A ∨ U = B := by tauto
      have hz : z = [] := by
        rcases List.eq_nil_or_concat z with h | ⟨z', c, h⟩
        · exact h
        · exfalso
          subst h
          have e' : x ++ [b] = (y ++ U ++ z') ++ [c] := by simpa using e
          have := hx.2 y U z' (List.append_inj' e' rfl).1
          tauto
      subst hz
      rw [List.append_nil] at e
      have hUl : U.length = A.length := by rcases hU with h | h <;> rw [h]; exact hl.symm
      have hlen : y.length = n + 1 - A.length := by
        have := congrArg List.length e
        simp [hx.1, hUl] at this
        omega
      have hy : y ∈ linS A B (n + 1 - A.length) := by
        refine mem_linS.2 ⟨hlen, ?_⟩
        -- `y` is a prefix of `x`
        rcases List.eq_nil_or_concat U with h | ⟨U', c, h⟩
        · exfalso
          subst h
          have := hx.2 x [] [] (by simp)
          tauto
        · subst h
          have e' : x ++ [b] = (y ++ U') ++ [c] := by simpa using e
          have e2 := (List.append_inj' e' rfl).1
          have h3 := hx.2
          rw [e2] at h3
          exact Avoids.mid (y := []) (z := U') (by simpa using h3)
      rcases hU with h | h
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨y, hy, by rw [e, h]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, hy, by rw [e, h]⟩)
  have h1 := Finset.card_le_card key
  rw [Finset.card_union_of_disjoint (disj _ _), append_inj_card, append_inj_card] at h1
  have h2 := Finset.card_union_le (linS A B (n + 1))
    ((linS A B (n + 1 - A.length)).image (fun x => x ++ A) ∪
        (linS A B (n + 1 - A.length)).image (fun x => x ++ B))
  have h3 := Finset.card_union_le ((linS A B (n + 1 - A.length)).image (fun x => x ++ A))
    ((linS A B (n + 1 - A.length)).image (fun x => x ++ B))
  have h4 := Finset.card_image_le (s := linS A B (n + 1 - A.length)) (f := fun x => x ++ A)
  have h5 := Finset.card_image_le (s := linS A B (n + 1 - A.length)) (f := fun x => x ++ B)
  unfold lin
  omega

theorem cyc_length (x : List Bool) (i k : ℕ) : (cyc x i k).length = k := by simp [cyc]

theorem cyc_get (x : List Bool) (i k r : ℕ) (hr : r < k) :
    (cyc x i k)[r]? = some (x.getD ((i + r) % x.length) false) := by
  simp [cyc, hr]

theorem getD_of_cyc {x U : List Bool} {i k : ℕ} (h : cyc x i k = U) {r : ℕ} (hr : r < k) :
    x.getD ((i + r) % x.length) false = U.getD r false := by
  have := cyc_get x i k r hr
  rw [h] at this
  simp [List.getD, this]

theorem ext_getD {x y : List Bool} (hl : x.length = y.length)
    (h : ∀ r < x.length, x.getD r false = y.getD r false) : x = y := by
  apply List.ext_getElem hl
  intro r h1 h2
  have := h r h1
  simpa [List.getD, h1, h2] using this

/-- A linear block that does not cross the join is a linear occurrence. -/
theorem cyc_linear {x : List Bool} {i k : ℕ} (h : i + k ≤ x.length) :
    cyc x i k = (x.drop i).take k := by
  apply ext_getD
  · simp [cyc_length]; omega
  · intro r hr
    rw [cyc_length] at hr
    rw [← getD_of_cyc rfl hr, Nat.mod_eq_of_lt (by omega)]
    simp [List.getD, hr]

/-- A string with a word across the join is determined by the block outside that word. -/
theorem across {x U : List Bool} {k e : ℕ} (hU : U.length = k) (hk : k ≤ x.length)
    (he : 1 ≤ e) (he' : e < k) (h : cyc x (x.length - e) k = U) :
    x = U.drop e ++ (x.drop (k - e)).take (x.length - k) ++ U.take e := by
  apply ext_getD
  · simp; omega
  · intro r hr
    rcases lt_or_ge r (k - e) with h1 | h1
    · have := getD_of_cyc h (r := e + r) (by omega)
      rw [show x.length - e + (e + r) = r + x.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hr] at this
      rw [this, List.append_assoc]
      simp only [List.getD]
      rw [List.getElem?_append_left (by simp; omega)]
      simp
    · rcases lt_or_ge r (x.length - e) with h2 | h2
      · simp only [List.getD]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        rw [List.getElem?_take, ite_eq_left (by simp; omega)]
        simp only [List.length_drop, List.getElem?_drop, hU]
        congr 2; omega
      · have := getD_of_cyc h (r := r - (x.length - e)) (by omega)
        rw [show x.length - e + (r - (x.length - e)) = r by omega, Nat.mod_eq_of_lt hr] at this
        rw [this]
        simp only [List.getD]
        rw [List.getElem?_append_right (by simp; omega)]
        rw [List.getElem?_take, ite_eq_left (by simp; omega)]
        congr 2; simp; omega

theorem circ_long {A B : List Bool} (hl : A.length = B.length) (hk : 1 ≤ A.length) {m : ℕ}
    (hm : A.length ≤ m) :
    lin A B m ≤ circ A B m + 2 * (A.length - 1) * lin A B (m - A.length) := by
  classical
  set k := A.length with hkd
  let f : List Bool × ℕ → List Bool → List Bool := fun p y => p.1.drop p.2 ++ y ++ p.1.take p.2
  let I : Finset (List Bool × ℕ) := ({A, B} : Finset (List Bool)) ×ˢ Finset.Ico 1 k
  have key : linS A B m ⊆ ((strings m).filter fun x => ∀ i < m, cyc x i k ≠ A ∧ cyc x i k ≠ B) ∪
      I.biUnion (fun p => (linS A B (m - k)).image (f p)) := by
    intro x hx
    obtain ⟨hxl, hxa⟩ := mem_linS.1 hx
    by_cases hc : ∀ i < m, cyc x i k ≠ A ∧ cyc x i k ≠ B
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_strings.2 hxl, hc⟩)
    · refine Finset.mem_union_right _ ?_
      push Not at hc
      obtain ⟨i, him, hi⟩ := hc
      obtain ⟨U, hU, hUc⟩ : ∃ U, (U = A ∨ U = B) ∧ cyc x i k = U := ⟨_, by tauto, rfl⟩
      have hUl : U.length = k := by rcases hU with h | h <;> rw [h]; exact hl.symm
      have hcross : m < i + k := by
        by_contra hcon
        have h1 := cyc_linear (x := x) (i := i) (k := k) (by omega)
        have h2 := hxa (x.take i) ((x.drop i).take k) ((x.drop i).drop k) (by simp)
        rw [← h1, hUc] at h2
        tauto
      have h3 := across (x := x) (U := U) (k := k) (e := m - i) hUl (by omega) (by omega) (by omega)
        (by rw [hxl, show m - (m - i) = i by omega]; exact hUc)
      refine Finset.mem_biUnion.2 ⟨(U, m - i), ?_, Finset.mem_image.2
        ⟨(x.drop (k - (m - i))).take (x.length - k), mem_linS.2 ⟨by simp; omega, ?_⟩, h3.symm⟩⟩
      · simp only [I, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
        exact ⟨hU, by omega, by omega⟩
      · rw [h3] at hxa
        have := hxa.mid
        exact this
  have h1 := (Finset.card_le_card key).trans (Finset.card_union_le _ _)
  have h2 : (I.biUnion (fun p => (linS A B (m - k)).image (f p))).card ≤
      I.card * lin A B (m - k) :=
    Finset.card_biUnion_le_card_mul _ _ _ fun p _ => Finset.card_image_le
  have h3 : I.card ≤ 2 * (k - 1) := by
    simp only [I, Finset.card_product, Nat.card_Ico]
    exact Nat.mul_le_mul_right _ Finset.card_le_two
  have h4 := Nat.mul_le_mul_right (lin A B (m - k)) h3
  have h5 : circ A B m = ((strings m).filter fun x => ∀ i < m, cyc x i k ≠ A ∧ cyc x i k ≠ B).card :=
    rfl
  unfold lin at *
  omega

/-- The word `U` occurs at `i` on a circle of length `m < k` only if `m` is a period of `U`. -/
theorem overlap_of_cyc {x U : List Bool} {i : ℕ} (hx : 1 ≤ x.length) (hm : x.length < U.length)
    (h : cyc x i U.length = U) : Overlap U U x.length := by
  refine ⟨hx, hm, ?_⟩
  apply ext_getD
  · simp
  · intro r hr
    simp only [List.length_drop] at hr
    have h1 := getD_of_cyc h (r := r) (by omega)
    have h2 := getD_of_cyc h (r := x.length + r) (by omega)
    rw [show i + (x.length + r) = i + r + x.length by omega, Nat.add_mod_right, h1] at h2
    simp only [List.getD] at h2 ⊢
    rw [List.getElem?_drop, List.getElem?_take, ite_eq_left (by omega), h2]

theorem determined {x U : List Bool} {i : ℕ} (hi : i < x.length) (hm : x.length ≤ U.length)
    (h : cyc x i U.length = U) :
    x = (List.range x.length).map fun r => U.getD ((r + (x.length - i)) % x.length) false := by
  apply ext_getD
  · simp
  · intro r hr
    have hlt : (r + (x.length - i)) % x.length < x.length := Nat.mod_lt _ (by omega)
    have h1 := getD_of_cyc h (r := (r + (x.length - i)) % x.length) (by omega)
    have h2 : (i + (r + (x.length - i)) % x.length) % x.length = r := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i + (r + (x.length - i)) = r + x.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hr]
    rw [h2] at h1
    rw [h1]
    simp [List.getD, hr]

theorem circ_short {A B : List Bool} (hl : A.length = B.length) {m : ℕ} (hm : 1 ≤ m)
    (hmk : m < A.length) :
    2 ^ m ≤ circ A B m + ((if Overlap A A m then m else 0) + if Overlap B B m then m else 0) := by
  classical
  let g : List Bool → ℕ → List Bool := fun U i =>
    (List.range m).map fun r => U.getD ((r + (m - i)) % m) false
  let S : List Bool → Finset (List Bool) := fun U =>
    if Overlap U U m then (Finset.range m).image (g U) else ∅
  have hS : ∀ U, (S U).card ≤ if Overlap U U m then m else 0 := by
    intro U
    simp only [S]
    split_ifs
    · exact Finset.card_image_le.trans (by simp)
    · simp
  have key : strings m ⊆ ((strings m).filter fun x => ∀ i < m,
      cyc x i A.length ≠ A ∧ cyc x i A.length ≠ B) ∪ (S A ∪ S B) := by
    intro x hx
    have hxl := mem_strings.1 hx
    by_cases hc : ∀ i < m, cyc x i A.length ≠ A ∧ cyc x i A.length ≠ B
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hc⟩)
    · refine Finset.mem_union_right _ ?_
      push Not at hc
      obtain ⟨i, him, hi⟩ := hc
      have aux : ∀ U : List Bool, U.length = A.length → cyc x i A.length = U → x ∈ S U := by
        intro U hU h
        rw [← hU] at h
        have h1 := overlap_of_cyc (by omega) (by omega) h
        have h2 := determined (by omega) (by omega) h
        rw [hxl] at h1 h2
        simp only [S, ite_eq_left h1]
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 him, h2.symm⟩
      by_cases h : cyc x i A.length = A
      · exact Finset.mem_union_left _ (aux A rfl h)
      · exact Finset.mem_union_right _ (aux B hl.symm (hi h))
  have h1 := (Finset.card_le_card key).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (S A) (S B)
  have h3 := hS A
  have h4 := hS B
  rw [card_strings] at h1
  unfold circ
  omega

theorem cyc_replicate (b : Bool) {m : ℕ} (hm : 1 ≤ m) (i k : ℕ) :
    cyc (List.replicate m b) i k = List.replicate k b := by
  apply ext_getD
  · simp [cyc_length]
  · intro r hr
    rw [cyc_length] at hr
    rw [← getD_of_cyc rfl hr]
    have : (i + r) % m < m := Nat.mod_lt _ hm
    simp [List.getD, hr, this]

theorem const_mem {A B : List Bool} (hl : A.length = B.length) {m : ℕ} (hm : 1 ≤ m) (b : Bool)
    (hA : A ≠ List.replicate A.length b) (hB : B ≠ List.replicate B.length b) :
    List.replicate m b ∈ (strings m).filter fun x => ∀ i < m,
      cyc x i A.length ≠ A ∧ cyc x i A.length ≠ B := by
  refine Finset.mem_filter.2 ⟨mem_strings.2 (by simp), fun i _ => ?_⟩
  rw [cyc_replicate b hm]
  exact ⟨fun h => hA h.symm, fun h => hB (by rw [← hl]; exact h.symm)⟩

theorem circ_pos {A B : List Bool} (hl : A.length = B.length) {m : ℕ} (hm : 1 ≤ m) (b : Bool)
    (hA : A ≠ List.replicate A.length b) (hB : B ≠ List.replicate B.length b) :
    1 ≤ circ A B m := Finset.card_pos.2 ⟨_, const_mem hl hm b hA hB⟩

theorem circ_two {A B : List Bool} (hl : A.length = B.length) {m : ℕ} (hm : 1 ≤ m)
    (hA : ¬ Constant A) (hB : ¬ Constant B) : 2 ≤ circ A B m := by
  have h := fun b => const_mem hl hm b (fun h => hA ⟨b, h⟩) (fun h => hB ⟨b, h⟩)
  refine Finset.one_lt_card.2 ⟨_, h false, _, h true, fun e => ?_⟩
  have := congrArg (fun l => l.getD 0 false) e
  simp [List.getD, show 0 < m by omega] at this

end Connected.AliceBob.Logs
