import AbSeven
import AbSevenSeries
import AbLocal

namespace Connected.AliceBob.Seven
open Filter Topology AbLocal
noncomputable section

lemma chooseSign (x u d p q k b : ℝ) (hx : 0 < x) (hu : 0 < u) (hd : 0 < d)
    (hp : 0 < p) (hb : 0 ≤ b)
    (hl : x * Real.sqrt (x^2*k^2 + 4*p) < x^2+p+q)
    (he : (2*u*d - x^2*(x^2*k^2+4*p)*b)^2 = ((x^2+p+q)*b)^2 * (x^2*(x^2*k^2+4*p))) :
    b = 2*u*d / ((x^2+p+q+x*Real.sqrt (x^2*k^2+4*p))*Real.sqrt (x^2*k^2+4*p)) / x := by
  let r := Real.sqrt (x^2*k^2+4*p)
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < x*r := mul_pos hx hr
  have ht2 : x^2*(x^2*k^2+4*p) = (x*r)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [ht2, ← mul_pow] at he
  have hg : 0 < x^2+p+q := ht.trans hl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · change b = 2*u*d / ((x^2+p+q+x*r)*r) / x
    rw [eq_div_iff hx.ne', eq_div_iff (by positivity)]
    linear_combination -he
  · have hh : 0 ≤ (x^2+p+q - x*r)*b*(x*r) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) hb) ht.le
    have hh' : 0 < 2*u*d := by positivity
    linarith

lemma cp_half (A B : List Bool) : (cp A B).eval (1/2) = (atHalf A B : ℝ) := by
  simp [cp, Polynomial.eval_finsetSum, atHalf,  div_eq_mul_inv]

variable {A B : List Bool}

theorem u_pos (h : Pair A B) (hi : index B < index A) : 0 < (uP A B).eval (1/2) := by
  simp only [uP, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_one, cp_half]
  apply mul_pos (by positivity)
  exact_mod_cast endpoint h hi

theorem signedRemainder (h : Pair A B) (hi : index B < index A) :
    ∃ L : ℝ, Tendsto (fun x : ℝ => signed A B ((1-x^2)/2) -
      ((index A : ℝ) - index B) / (2 * Real.sqrt ((uP A B).eval (1/2))) / x)
      (𝓝[>] 0) (𝓝 L) := by
  let U := atRoot (uP A B)
  let D := atRoot (dP A B)
  let K := atRoot (kP A B)
  let P := fun x : ℝ => x^2 * atRoot (fP A B) x + U x
  let Q := fun x : ℝ => x^2 * atRoot (fP B A) x + U x
  have ud := u_pos h hi
  have dd : (dP A B).eval (1/2) = (index A : ℝ) - index B := by
    rw [dP, Polynomial.eval_sub, cp_half, cp_half]; rfl
  have pos : 0 < U 0 := by simpa [U, atRoot] using ud
  have dp : 0 < D 0 := by
    have : 0 < (index A : ℝ) - index B := sub_pos.mpr (by exact_mod_cast hi)
    unfold D atRoot
    rw [zero_pow (by decide : 2 ≠ 0), sub_zero, dd]
    exact this
  have pp : 0 < P 0 := by simpa [P] using pos
  have qp : 0 < Q 0 := by simpa [Q] using pos
  have cu : Continuous U := by unfold U atRoot; fun_prop
  have cd : Continuous D := by unfold D atRoot; fun_prop
  have ck : Continuous K := by unfold K atRoot; fun_prop
  have cp' : Continuous P := by unfold P atRoot; fun_prop
  have cq : Continuous Q := by unfold Q atRoot; fun_prop
  let gap := fun x : ℝ => x^2 + P x + Q x - x * Real.sqrt (x^2*K x^2 + 4*P x)
  have cg : Continuous gap := by unfold gap; fun_prop
  have gp : 0 < gap 0 := by simpa [gap] using add_pos pp qp
  have near {f : ℝ → ℝ} (cf : Continuous f) (pf : 0 < f 0) :
      ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f x :=
    (cf.continuousWithinAt : ContinuousWithinAt f (Set.Ioi 0) 0).eventually (lt_mem_nhds pf)
  obtain ⟨L, lim⟩ := polynomialRemainder (uP A B) (dP A B) (fP A B) (fP B A) (kP A B) ud
  rw [dd] at lim
  refine ⟨L, (lim.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_⟩
  filter_upwards [near cu pos, near cd dp, near cp' pp, near cg gp,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with x hu hd hp hg hx hx'
  change 0 < x at hx
  change x < 1 at hx'
  have ht : 0 ≤ (1-x^2)/2 := by nlinarith
  have ht' : (1-x^2)/2 < 1/2 := by nlinarith
  have hv := evaluated h hi ht ht'
  dsimp only at hv
  rw [show 1-2*((1-x^2)/2) = x^2 by ring] at hv
  exact congrArg (fun z => z - ((index A : ℝ) - index B) /
    (2 * Real.sqrt ((uP A B).eval (1/2))) / x)
    (chooseSign x (U x) (D x) (P x) (Q x) (K x) _ hx hu hd hp
      (signed_sum h hi ht ht').2 (sub_pos.mp hg) hv).symm

/-- The signed generating function with its singular term subtracted. -/
theorem atHalfLimit (h : Pair A B) (hi : index B < index A) :
    ∃ L : ℝ, Tendsto (fun t : ℝ => signed A B t -
      ((index A : ℝ) - index B) / (2 * Real.sqrt ((uP A B).eval (1/2))) /
        Real.sqrt (1-2*t)) (𝓝[<] (1/2)) (𝓝 L) := by
  obtain ⟨L, hl⟩ := signedRemainder h hi
  have ht : Tendsto (fun t : ℝ => Real.sqrt (1-2*t)) (𝓝[<] (1/2)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => Real.sqrt (1-2*t)) := by fun_prop
      simpa using (hc.continuousWithinAt : ContinuousWithinAt _ (Set.Iio (1/2)) (1/2 : ℝ)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t < 1/2 at ht
      exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨L, (hl.comp ht).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t hlt
  change t < 1/2 at hlt
  simp only [Function.comp_apply, Real.sq_sqrt (show 0 ≤ 1-2*t by linarith),
    show (1-(1-2*t))/2 = t by ring]

end
end Connected.AliceBob.Seven
