import Connected.AliceBob.ShortDataA
import Connected.AliceBob.ShortDataB
import Connected.AliceBob.ShortDataC

/-!
# Short words, part 4: the loops over all pairs

For words of length `k ≤ 9`, and for alternating words of length 10 and 11, the overlaps of every pair
to be considered are in the table.
-/

namespace Connected.AliceBob.Short

set_option maxRecDepth 100000

theorem loop3 : loop 3 false tab3 0 4 = true := by decide +kernel

theorem loop4 : loop 4 false tab4 0 8 = true := by decide +kernel

theorem loop5 : loop 5 false tab5 0 16 = true := by decide +kernel

theorem loop6 : loop 6 false tab6 0 32 = true := by decide +kernel

theorem loop7 : loop 7 false tab7 0 64 = true := by decide +kernel

theorem loop8_0 : loop 8 false tab8 0 32 = true := by decide +kernel

theorem loop8_1 : loop 8 false tab8 32 32 = true := by decide +kernel

theorem loop8_2 : loop 8 false tab8 64 32 = true := by decide +kernel

theorem loop8_3 : loop 8 false tab8 96 32 = true := by decide +kernel

theorem loop9_0 : loop 9 false tab9 0 32 = true := by decide +kernel

theorem loop9_1 : loop 9 false tab9 32 32 = true := by decide +kernel

theorem loop9_2 : loop 9 false tab9 64 32 = true := by decide +kernel

theorem loop9_3 : loop 9 false tab9 96 32 = true := by decide +kernel

theorem loop9_4 : loop 9 false tab9 128 32 = true := by decide +kernel

theorem loop9_5 : loop 9 false tab9 160 32 = true := by decide +kernel

theorem loop9_6 : loop 9 false tab9 192 32 = true := by decide +kernel

theorem loop9_7 : loop 9 false tab9 224 32 = true := by decide +kernel

theorem loop10 : loop 10 true tab10 0 512 = true := by decide +kernel

theorem loop11 : loop 11 true tab11 0 1024 = true := by decide +kernel

/-- The computations cover all pairs in question. -/
theorem covered_short {A B : List Bool} {j : ℕ} (h : Pair A B) (hj : FirstShift A B j)
    (hA : ¬ Constant A) (hk : A.length ≤ 9 ∨ (A.length ≤ 11 ∧ Overlap A A 2)) (h3 : 3 ≤ A.length) :
    Covered A B := by
  have hB : ∀ {k}, A.length = k → B.length = k := fun e => h.len ▸ e
  have hk' : A.length ≤ 9 ∨ ((A.length = 10 ∨ A.length = 11) ∧ Overlap A A 2) := by
    rcases hk with hk | ⟨hk, ho⟩
    · exact .inl hk
    · rcases Nat.lt_or_ge 9 A.length with h | h
      · exact .inr ⟨by omega, ho⟩
      · exact .inl h
  have fls : ∀ {p : Prop}, false = true → p := fun h => absurd h (by simp)
  rcases hk' with hk | ⟨hk | hk, ho⟩
  · obtain hk | hk | hk | hk | hk | hk | hk : A.length = 3 ∨ A.length = 4 ∨ A.length = 5 ∨
        A.length = 6 ∨ A.length = 7 ∨ A.length = 8 ∨ A.length = 9 := by omega
    · exact covered ok3 (fun U hU => ⟨0, 4, U.zero_le, by omega, loop3⟩)
        (by norm_num) hk (hB hk) hA fls hj
    · exact covered ok4 (fun U hU => ⟨0, 8, U.zero_le, by omega, loop4⟩)
        (by norm_num) hk (hB hk) hA fls hj
    · exact covered ok5 (fun U hU => ⟨0, 16, U.zero_le, by omega, loop5⟩)
        (by norm_num) hk (hB hk) hA fls hj
    · exact covered ok6 (fun U hU => ⟨0, 32, U.zero_le, by omega, loop6⟩)
        (by norm_num) hk (hB hk) hA fls hj
    · exact covered ok7 (fun U hU => ⟨0, 64, U.zero_le, by omega, loop7⟩)
        (by norm_num) hk (hB hk) hA fls hj
    · refine covered ok8 (fun U hU => ?_) (by norm_num) hk (hB hk) hA fls hj
      norm_num at hU
      rcases Nat.lt_or_ge U 32 with h | h0
      · exact ⟨0, 32, by omega, by omega, loop8_0⟩
      rcases Nat.lt_or_ge U 64 with h | h1
      · exact ⟨32, 32, by omega, by omega, loop8_1⟩
      rcases Nat.lt_or_ge U 96 with h | h2
      · exact ⟨64, 32, by omega, by omega, loop8_2⟩
      exact ⟨96, 32, by omega, by omega, loop8_3⟩
    · refine covered ok9 (fun U hU => ?_) (by norm_num) hk (hB hk) hA fls hj
      norm_num at hU
      rcases Nat.lt_or_ge U 32 with h | h0
      · exact ⟨0, 32, by omega, by omega, loop9_0⟩
      rcases Nat.lt_or_ge U 64 with h | h1
      · exact ⟨32, 32, by omega, by omega, loop9_1⟩
      rcases Nat.lt_or_ge U 96 with h | h2
      · exact ⟨64, 32, by omega, by omega, loop9_2⟩
      rcases Nat.lt_or_ge U 128 with h | h3
      · exact ⟨96, 32, by omega, by omega, loop9_3⟩
      rcases Nat.lt_or_ge U 160 with h | h4
      · exact ⟨128, 32, by omega, by omega, loop9_4⟩
      rcases Nat.lt_or_ge U 192 with h | h5
      · exact ⟨160, 32, by omega, by omega, loop9_5⟩
      rcases Nat.lt_or_ge U 224 with h | h6
      · exact ⟨192, 32, by omega, by omega, loop9_6⟩
      exact ⟨224, 32, by omega, by omega, loop9_7⟩
  · exact covered ok10 (fun U hU => ⟨0, 512, U.zero_le, by omega, loop10⟩)
      (by norm_num) hk (hB hk) hA (fun _ => ho) hj
  · exact covered ok11 (fun U hU => ⟨0, 1024, U.zero_le, by omega, loop11⟩)
      (by norm_num) hk (hB hk) hA (fun _ => ho) hj

end Connected.AliceBob.Short
