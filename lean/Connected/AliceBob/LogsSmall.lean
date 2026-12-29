import Connected.AliceBob.LogsWords

/-!
# Alice and Bob: words of length at most four

The finite list of pairs of non-constant words of length two, three and four is examined by the
kernel. For all but four of them the partial sums of the coefficients of `F` and of `E` are
non-negative; those four share the same overlap polynomials up to the order of the two
cross-overlaps.
-/

namespace Connected.AliceBob.Logs

/-- The coefficient of an overlap polynomial, as an integer. -/
def oz (U V : List Bool) (i : ℕ) : ℤ := if Overlap U V i then 1 else 0

theorem ov_eq (U V : List Bool) (i : ℕ) : ov U V i = (oz U V i : ℚ) := by
  unfold ov oz; split_ifs <;> simp

/-- The coefficients of `E`. -/
def Ez (A B : List Bool) (i : ℕ) : ℤ :=
  (if i = 0 then 1 else 0) + oz A A i + oz B B i - oz A B i - oz B A i

instance : DecidablePred Constant := fun U => by unfold Constant; infer_instance

/-- The partial sums of the coefficients of `F` and `E` are non-negative. -/
def Good (A B : List Bool) (j : ℕ) : Prop :=
  (∀ n < A.length, 0 ≤ ∑ i ∈ Finset.range (n + 1), Ez A B i) ∧
  (∀ n < A.length, 0 ≤ ∑ i ∈ Finset.range (n + 1), (oz A A (j + i) - oz B B (j + i)))

/-- The coefficients of `U` on `0, 1, 2, 3` are the given ones. -/
def Is (U V : List Bool) (a1 a2 a3 : ℤ) : Prop := oz U V 1 = a1 ∧ oz U V 2 = a2 ∧ oz U V 3 = a3

/-- The exceptional overlap polynomials. -/
def Exc (A B : List Bool) (j : ℕ) : Prop :=
  A.length = 4 ∧ j = 3 ∧ Is A A 0 0 1 ∧ Is B B 0 0 0 ∧
    ((Is A B 0 1 0 ∧ Is B A 0 1 1) ∨ (Is A B 0 1 1 ∧ Is B A 0 1 0))

instance (A B : List Bool) (j : ℕ) : Decidable (Good A B j) := by unfold Good; infer_instance
instance (U V : List Bool) (a b c : ℤ) : Decidable (Is U V a b c) := by unfold Is; infer_instance
instance (A B : List Bool) (j : ℕ) : Decidable (Exc A B j) := by unfold Exc; infer_instance

/-- The assertion to be examined for each pair. -/
def Claim (A B : List Bool) : Prop :=
  ∀ j < A.length, Constant A ∨ Constant B ∨ ¬ Overlap A A j ∨ Overlap B B j ∨
    (∃ i < j, ¬ (Overlap A A i ↔ Overlap B B i)) ∨ Good A B j ∨ Exc A B j

instance (A B : List Bool) : Decidable (Claim A B) := by unfold Claim; infer_instance

theorem claim2 : ∀ a b c d : Bool, Claim [a, b] [c, d] := by decide +kernel

theorem claim3 : ∀ a b c d e f : Bool, Claim [a, b, c] [d, e, f] := by decide +kernel

theorem claim4 : ∀ a b c d e f g h : Bool, Claim [a, b, c, d] [e, f, g, h] := by decide +kernel

theorem small_cases {A B : List Bool} (h : Pair A B) {j : ℕ} (hj : FirstShift A B j)
    (hA : ¬ Constant A) (hB : ¬ Constant B) (hk : A.length ≤ 4) : Good A B j ∨ Exc A B j := by
  have key : Claim A B := by
    have h2 := h.two
    have hl := h.len
    match A, B, hk, h2, hl with
    | [a, b], [c, d], _, _, _ => exact claim2 a b c d
    | [a, b, c], [d, e, f], _, _, _ => exact claim3 a b c d e f
    | [a, b, c, d], [e, f, g, h], _, _, _ => exact claim4 a b c d e f g h
  rcases key j hj.self.2.1 with h1 | h1 | h1 | h1 | ⟨i, hi, h1⟩ | h1
  · exact absurd h1 hA
  · exact absurd h1 hB
  · exact absurd hj.self h1
  · exact absurd h1 hj.other
  · exact absurd (hj.before i hi) h1
  · exact h1

end Connected.AliceBob.Logs
