import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Scalar bounds and polynomial identities used in AbComparison.tex.
   These declarations do not assume any results about the coin game. -/
namespace AbComparisonBounds

theorem shiftOne :
    let x := (8 : ℚ)/15
    1/x ≤ 2 - (2-1/2)*x^4 ∧
    x^2+x^4/(1-x) < 1/2 ∧
    x+x^2/(1-x^2)+x^6 < 1 ∧
    x+x^2/2+x^3+x^4 < 1 ∧
    x+x^2/2+x^4+x^4/(1-x) < 1 ∧
    x+x^2/2+x^3/2+x^5+x^4/(1-x) < 1 := by norm_num

theorem shiftTwo :
    let x := (6 : ℚ)/11
    1/x ≤ 2 - (2-1/4)*x^4 ∧
    1/x ≤ 28/15 ∧ x^2+x^4/(1-x) < 1/2 ∧
    x^2+x^4+x^3/(1-x)+x^3 < 1 ∧
    x^3*(1+x) < x^2 ∧
    2*x^2+x^4/(1-x)+3/4*x^3*(1+x) < 1 ∧
    2*x^2+x^4+x^5+x^3*(1+x) < 1 ∧
    2*x^2+(1-(2-x^2)/4)*x^2+2*x^4 < 1 ∧
    x^2+x^4*(1+x)+(1-(2-x^2)/4)*x^2+2*x^4/(1-x) < 1 ∧
    3*x^2 < 1 := by norm_num

theorem later :
    let x := (5 : ℚ)/9
    1/x ≤ 2 - 2*x^4 ∧
    0 < 1-2*x+1/4 ∧ 0 < 1-2*x^2 ∧
    x^3/(1-x) < x^2/(1-x^2) ∧ x^2/(1-x^2) < 1/2 ∧
    x^2/(1-x^2)+2*x^3+2*x^4 < 1 ∧
    x^2/(1-x^2)+x^3+2*x^4+2*x^5+2*x^6 < 1 ∧
    x^2/(1-x^2)+2*x^3+x^4+2*x^5 < 1 := by norm_num

theorem split {T : Type*} [CommRing T] (a b d e u : T) :
    let c := u+e
    let l := 2-u
    let E := 1+a+b-c-d
    let xi := a+a*b-c*d
    let L := 1-a+b+2*xi
    l*L-2*E = u*(1-a-b)+2*e*(1-l*d)+2*d*(1-u)^2+2*l*a*b ∧
    E-l*xi = (1-u)*(1-a)-e+b*(1-l*a)-d*(1-u)^2+l*d*e := by
  dsimp
  constructor <;> ring

theorem lengthFour {T : Type*} [CommRing T] (t : T) :
    (1-t)*(1-t^3)*(1-t-t^2) = 1-2*t+2*t^4-t^6 ∧
    (1-t)^2*(1-t^2)*(1-2*t^3-t^4-2*t^5+t^8)
      - (1-2*t+2*t^4-(2+4*t)*t^8) = t^9*(4+2*t^2-t^3) ∧
    1-2*t^2-2*t^3+2*t^4+3*t^5-t^6-t^7 =
      (1-t-t^2)*(1+t-t^3)+t^4+2*t^5-t^6-t^7 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

#print axioms shiftOne
#print axioms shiftTwo
#print axioms later
#print axioms split
#print axioms lengthFour
end AbComparisonBounds
