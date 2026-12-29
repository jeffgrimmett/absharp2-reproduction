import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The coefficient comparison used in the Alice--Bob square-root asymptotic.
This verifies the rescaling of the leading constant; it does not formalize
analytic continuation or singularity analysis.
-/

namespace AbAsymptotic

theorem leading_constant_rescaling (x e r theta : ℝ)
    (hx : 0 < x) (he : 0 < e) (hr : 0 < r) :
    x * theta / (2 * Real.sqrt (x * e) * Real.sqrt r) =
      Real.sqrt x * theta / (2 * Real.sqrt (e * r)) := by
  rw [Real.sqrt_mul (le_of_lt hx) e, Real.sqrt_mul (le_of_lt he) r]
  field_simp
  simp only [pow_two]
  have hroot : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
  calc
    x * theta = theta * x := mul_comm _ _
    _ = theta * (Real.sqrt x * Real.sqrt x) := congrArg (fun z : ℝ => theta * z) hroot.symm

#print axioms leading_constant_rescaling

end AbAsymptotic
