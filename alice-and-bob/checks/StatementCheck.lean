import Connected.AliceBob.Paper

/-! Theorems 2.1 and 2.2 restated in the terms of Lean's library alone, and derived from
`Connected.AliceBob.Paper`. Nothing from the project occurs in the statement of `restated`, so to
know what has been proved it is enough to read that statement. `check_spec.py` compiles this file.

* A word is a list of bits, and `U <+: V` says that `U` is an initial segment of `V`.
* `occ U x` is the number of places at which `U` can be read in `x`, overlaps included.
* `win U V n` is the probability that `U` occurs more often than `V` in `n` fair bits.
* `U.drop i <+: U` says that `U` overlaps itself at shift `i`; `idx U` is the index of `U`.
* Alice has `A` and Bob has `B`; when the indices differ, `A` is the word with the larger one.
* The last part says that `2 k - 1` is the least threshold that serves all pairs of length `k`.
  In particular there are such pairs for every `k ≥ 2`. -/

theorem restated (occ : List Bool → List Bool → ℕ)
    (hocc : ∀ U x, occ U x = Nat.card {i : ℕ // U <+: x.drop i})
    (win : List Bool → List Bool → ℕ → ℚ)
    (hwin : ∀ U V n, win U V n =
      Nat.card {x : List Bool // x.length = n ∧ occ V x < occ U x} / 2 ^ n)
    (idx : List Bool → ℚ)
    (hidx : ∀ U, idx U = ∑ i ∈ Finset.Ico 1 U.length, if U.drop i <+: U then (1 / 2) ^ i else 0) :
    (∀ A B : List Bool, A.length = B.length → 2 ≤ A.length → A ≠ B →
      (idx A = idx B → ∀ n, win A B n = win B A n ∧ win B A n < 1 / 2) ∧
      (idx B < idx A → ∃ j, 1 ≤ j ∧ j < A.length ∧ A.drop j <+: A ∧ ¬ B.drop j <+: B ∧
        (∀ i, 1 ≤ i → i < j → (A.drop i <+: A ↔ B.drop i <+: B)) ∧
        (∀ n < A.length + j, win A B n = win B A n ∧ win B A n < 1 / 2) ∧
        win B A (A.length + j) - win A B (A.length + j) = 1 / 2 ^ (A.length + j) ∧
        ∀ n ≥ A.length + j, 1 / 2 ^ n ≤ win B A n - win A B n ∧ win B A n < 1 / 2)) ∧
    ∀ k ≥ 2, ∀ N, (∀ A B : List Bool, A.length = k → B.length = k → idx B < idx A →
      ∀ n ≥ N, win A B n < win B A n) ↔ 2 * k - 1 ≤ N := by
  have mem : ∀ n (x : List Bool), x ∈ Connected.AliceBob.strings n ↔ x.length = n := by
    intro n
    induction n with
    | zero => intro x; simp [Connected.AliceBob.strings]
    | succ n ih =>
      intro x
      simp only [Connected.AliceBob.strings, Finset.mem_union, Finset.mem_image, ih]
      constructor
      · rintro (⟨y, h, rfl⟩ | ⟨y, h, rfl⟩) <;> simp [h]
      · intro h
        have hx : x ≠ [] := by rintro rfl; simp at h
        have e := List.dropLast_append_getLast hx
        have l : x.dropLast.length = n := by simp [h]
        cases hb : x.getLast hx <;> rw [hb] at e
        · exact .inl ⟨_, l, e⟩
        · exact .inr ⟨_, l, e⟩
  have ho : ∀ U x : List Bool, 1 ≤ U.length → occ U x = Connected.AliceBob.occ U x := by
    intro U x hU
    rw [hocc, Connected.AliceBob.occ, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_range, List.prefix_iff_eq_take]
    constructor
    · intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_drop] at this
      exact ⟨by omega, h.symm, by omega⟩
    · exact fun h => h.2.1.symm
  have hw : ∀ (U V : List Bool) (n : ℕ), 1 ≤ U.length → 1 ≤ V.length → win U V n =
      ((Connected.AliceBob.strings n).filter
        (fun x => Connected.AliceBob.occ V x < Connected.AliceBob.occ U x)).card / 2 ^ n := by
    intro U V n hU hV
    rw [hwin, ← Nat.card_eq_finsetCard]
    congr 2
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [Finset.mem_filter, mem, ho U x hU, ho V x hV]
  have hov : ∀ (U : List Bool) (i : ℕ), 1 ≤ i → i < U.length →
      (Connected.AliceBob.Overlap U U i ↔ U.drop i <+: U) := by
    intro U i h1 h2
    rw [Connected.AliceBob.Overlap, List.prefix_iff_eq_take, List.length_drop]
    exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩
  have hi : ∀ U : List Bool, idx U = Connected.AliceBob.index U := by
    intro U
    rw [hidx, Connected.AliceBob.index]
    refine Finset.sum_subset_zero_on_sdiff (fun i h => ?_) (fun i h => ?_) (fun i h => ?_)
    · rw [Finset.mem_Ico] at h; exact Finset.mem_range.2 h.2
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at h
      have : ¬ Connected.AliceBob.Overlap U U i := fun o => h.2 ⟨o.1, o.2.1⟩
      simp [Connected.AliceBob.ov, this]
    · rw [Finset.mem_Ico] at h
      simp only [Connected.AliceBob.ov, hov U i h.1 h.2]
      split <;> simp
  refine ⟨fun A B len two ne => ?_, fun k hk N => ?_⟩
  · have a : ∀ n, win A B n = Connected.AliceBob.winA A B n := fun n =>
      hw A B n (by omega) (by omega)
    have b : ∀ n, win B A n = Connected.AliceBob.winB A B n := fun n =>
      hw B A n (by omega) (by omega)
    have P : Connected.AliceBob.Pair A B := ⟨len, two, ne⟩
    obtain ⟨-, m2, m3, -⟩ := Connected.AliceBob.Paper.main P
    simp only [a, b, hi]
    refine ⟨fun h => Connected.AliceBob.Paper.half_a P (m2.1 h), fun h => ?_⟩
    obtain ⟨j, J, -, e, l⟩ := m3 h
    obtain ⟨j', J', u, v⟩ := Connected.AliceBob.Paper.half_b P h
    have hj : j' = j := by
      rcases lt_trichotomy j j' with q | q | q
      · exact absurd ((J'.before j q).1 J.self) J.other
      · exact q.symm
      · exact absurd ((J.before j' q).1 J'.self) J'.other
    subst hj
    have j1 := J.self.1
    have j2 := J.self.2.1
    refine ⟨j', j1, j2, (hov A j' j1 j2).1 J.self,
      fun h => J.other ((hov B j' j1 (by omega)).2 h), fun i h1 h2 => ?_, u, e,
      fun n hn => ⟨l n hn, (v n hn).2⟩⟩
    rw [← hov A i h1 (by omega), ← hov B i h1 (by omega)]
    exact J.before i h2
  · rw [← Connected.AliceBob.least_threshold hk N]
    refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun hA =>
      forall_congr' fun hB => ?_
    rw [hi, hi]
    refine imp_congr_right fun _ => forall_congr' fun n => imp_congr_right fun _ => ?_
    rw [hw A B n (by omega) (by omega), hw B A n (by omega) (by omega)]
    rfl
