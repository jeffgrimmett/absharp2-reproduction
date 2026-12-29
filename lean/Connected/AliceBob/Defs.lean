import Mathlib

/-!
# Alice and Bob: definitions

Two words `A`, `B` of the same length `k` in the alphabet `Bool`, and strings of `n` fair bits.
The definitions down to `winB` are those needed to state the theorems. The rest are the overlap
polynomials of the paper, as power series over `ℚ`.
-/

namespace Connected.AliceBob

open PowerSeries

/-- The strings of length `n`. -/
def strings : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (strings n).image (fun x => x ++ [false]) ∪ (strings n).image (fun x => x ++ [true])

/-- The number of (possibly overlapping) occurrences of `U` in `x`: the number of starting places
at which `U` can be read. -/
def occ (U x : List Bool) : ℕ :=
  ((Finset.range (x.length + 1)).filter (fun i => (x.drop i).take U.length = U ∧
    i + U.length ≤ x.length)).card

/-- The number of strings of length `n` in which `A` occurs more often than `B`. -/
def cntA (A B : List Bool) (n : ℕ) : ℕ := ((strings n).filter (fun x => occ B x < occ A x)).card

/-- The number of strings of length `n` in which `B` occurs more often than `A`. -/
def cntB (A B : List Bool) (n : ℕ) : ℕ := ((strings n).filter (fun x => occ A x < occ B x)).card

/-- Alice's winning probability. -/
def winA (A B : List Bool) (n : ℕ) : ℚ := cntA A B n / 2 ^ n

/-- Bob's winning probability. -/
def winB (A B : List Bool) (n : ℕ) : ℚ := cntB A B n / 2 ^ n

/-- The last `k - i` letters of `U` are the first `k - i` letters of `V`, where `1 ≤ i < k`. -/
def Overlap (U V : List Bool) (i : ℕ) : Prop :=
  1 ≤ i ∧ i < U.length ∧ U.drop i = V.take (U.length - i)

instance (U V : List Bool) (i : ℕ) : Decidable (Overlap U V i) := by
  unfold Overlap; infer_instance

/-- The coefficient of `t ^ i` in `C(U, V)`. -/
def ov (U V : List Bool) (i : ℕ) : ℚ := if Overlap U V i then 1 else 0

/-- The index `C(U, U)(1/2)`. -/
def index (U : List Bool) : ℚ := ∑ i ∈ Finset.range U.length, ov U U i / 2 ^ i

/-- The overlap polynomial `C(U, V)`. -/
noncomputable def C (U V : List Bool) : ℚ⟦X⟧ := PowerSeries.mk (ov U V)

/-- `s = 1 - 2t`. -/
noncomputable def s : ℚ⟦X⟧ := 1 - 2 * X

section
variable (A B : List Bool)

/-- `w = t ^ k`. -/
noncomputable def w : ℚ⟦X⟧ := X ^ A.length

/-- `E = 1 + a + b - c - d`. -/
noncomputable def E : ℚ⟦X⟧ := 1 + C A A + C B B - C A B - C B A

/-- `Z = s ((1 + a)(1 + b) - c d) + w (1 + E)`. -/
noncomputable def Z : ℚ⟦X⟧ :=
  s * ((1 + C A A) * (1 + C B B) - C A B * C B A) + w A * (1 + E A B)

/-- `ξ = a + a b - c d`. -/
noncomputable def xi : ℚ⟦X⟧ := C A A + C A A * C B B - C A B * C B A

/-- `κ = 1 - a + b`. -/
noncomputable def kap : ℚ⟦X⟧ := 1 - C A A + C B B

/-- `Z p = s ξ + w E`. -/
noncomputable def Zp : ℚ⟦X⟧ := s * xi A B + w A * E A B

/-- `Z q = s (b + a b - c d) + w E`. -/
noncomputable def Zq : ℚ⟦X⟧ := s * xi B A + w A * E A B

/-- The series of `2 ^ n W_A(n)`. -/
noncomputable def serA : ℚ⟦X⟧ := PowerSeries.mk fun n => (cntA A B n : ℚ)

/-- The series of `2 ^ n W_B(n)`. -/
noncomputable def serB : ℚ⟦X⟧ := PowerSeries.mk fun n => (cntB A B n : ℚ)

end

/-- Every coefficient is non-negative. -/
def Nonneg (f : ℚ⟦X⟧) : Prop := ∀ n, 0 ≤ coeff n f

/-- Every coefficient is strictly positive. -/
def Pos (f : ℚ⟦X⟧) : Prop := ∀ n, 0 < coeff n f

/-- A word that repeats one letter. -/
def Constant (U : List Bool) : Prop := ∃ b, U = List.replicate U.length b

/-- The `k` letters read from place `i` on when `x` is written round a circle. -/
def cyc (x : List Bool) (i k : ℕ) : List Bool :=
  (List.range k).map fun r => x.getD ((i + r) % x.length) false

/-- `T_m`: the number of circular strings of length `m`, with a fixed origin, whose periodic
repetition contains neither `A` nor `B`. -/
def circ (A B : List Bool) (m : ℕ) : ℕ :=
  ((strings m).filter fun x => ∀ i < m, cyc x i A.length ≠ A ∧ cyc x i A.length ≠ B).card

/-- The hypotheses on a pair of words: distinct, and of the same length, which is at least two. -/
structure Pair (A B : List Bool) : Prop where
  len : A.length = B.length
  two : 2 ≤ A.length
  ne : A ≠ B

/-- `j` is the first shift at which the self-overlaps differ, and `A` overlaps itself there. -/
structure FirstShift (A B : List Bool) (j : ℕ) : Prop where
  self : Overlap A A j
  other : ¬ Overlap B B j
  before : ∀ i < j, (Overlap A A i ↔ Overlap B B i)

end Connected.AliceBob
