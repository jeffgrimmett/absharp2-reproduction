import Mathlib.Data.Nat.Basic

namespace AbSectionFive
def matchesAt (x y : ℕ → Bool) (k i : ℕ) : Prop :=
  ∀ r, 1 ≤ r → r + i ≤ k → x (r + i) = y r

def rev (k : ℕ) (x : ℕ → Bool) (r : ℕ) := x (k + 1 - r)

theorem periods {x y : ℕ → Bool} {k i h : ℕ}
    (a : matchesAt x y k i) (b : matchesAt y x k h) :
    matchesAt x x k (i+h) ∧ matchesAt y y k (i+h) := by
  constructor
  · intro r hr hk
    rw [show r + (i+h) = r+h+i by omega, a (r+h) (by omega) (by omega), b r hr (by omega)]
  · intro r hr hk
    rw [← Nat.add_assoc, b (r+i) (by omega) (by omega), a r hr (by omega)]

theorem reversal (x y : ℕ → Bool) (k i : ℕ) :
    matchesAt (rev k x) (rev k y) k i ↔ matchesAt y x k i := by
  constructor <;> intro a r hr hk
  · have e := a (k+1-(r+i)) (by omega) (by omega)
    unfold rev at e
    rw [show k+1-(k+1-(r+i)+i) = r by omega,
        show k+1-(k+1-(r+i)) = r+i by omega] at e
    exact e.symm
  · unfold rev
    have e := a (k+1-(r+i)) (by omega) (by omega)
    rw [show k+1-(r+i)+i = k+1-r by omega] at e
    exact e.symm

theorem complement (x y : ℕ → Bool) (k i : ℕ) :
    matchesAt (fun r => !(x r)) (fun r => !(y r)) k i ↔ matchesAt x y k i := by
  unfold matchesAt
  simp

#print axioms complement
#print axioms periods
#print axioms reversal
end AbSectionFive
