import AbSharp2

namespace Connected.AliceBob.Seven
open PowerSeries
noncomputable section
variable {A B : List Bool} {t a b : ℝ} {f g : ℚ⟦X⟧}

def val (t : ℝ) (f : ℚ⟦X⟧) (n : ℕ) := ((coeff n f : ℚ) : ℝ) * t^n
def Eval (t : ℝ) (f : ℚ⟦X⟧) (a : ℝ) := HasSum (val t f) a

lemma Eval.add (ha : Eval t f a) (hb : Eval t g b) : Eval t (f+g) (a+b) := by
  unfold Eval at *
  convert HasSum.add ha hb using 1
  ext n
  simp [val, add_mul]

lemma Eval.sub (ha : Eval t f a) (hb : Eval t g b) : Eval t (f-g) (a-b) := by
  unfold Eval at *
  convert HasSum.sub ha hb using 1
  ext n
  simp [val, sub_mul]

lemma Eval.mul (ha : Eval t f a) (hb : Eval t g b) : Eval t (f*g) (a*b) := by
  have ha' := (show HasSum _ _ from ha).summable
  have hb' := (show HasSum _ _ from hb).summable
  have hm := summable_mul_of_summable_norm ha'.norm hb'.norm
  have e : val t (f*g) = fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      val t f ij.1 * val t g ij.2 := by
    funext n
    simp only [val, coeff_mul, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
    ring
  unfold Eval at *
  rw [e, ← ha.tsum_eq, ← hb.tsum_eq, ha'.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb' hm]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hm).hasSum

lemma Eval.pow (ha : Eval t f a) (n : ℕ) : Eval t (f^n) (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    unfold Eval
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    ext i
    by_cases h : i = 0 <;> simp [val, coeff_one, h]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul ha

lemma evalX (t : ℝ) : Eval t X t := by
  unfold Eval
  convert hasSum_ite_eq (1 : ℕ) t using 1
  ext i
  by_cases h : i = 1 <;> simp [val, coeff_X, h]

lemma evalOne (t : ℝ) : Eval t 1 1 := by simpa using (evalX t).pow 0
lemma evalTwo (t : ℝ) : Eval t 2 2 := by
  have h := (evalOne t).add (evalOne t)
  norm_num at h
  exact h
lemma evalFour (t : ℝ) : Eval t 4 4 := by
  have h := (evalTwo t).add (evalTwo t)
  norm_num at h
  exact h

def cp (A B : List Bool) : Polynomial ℝ :=
  ∑ i ∈ Finset.range A.length, Polynomial.C (ov A B i : ℝ) * Polynomial.X^i

lemma evalC (t : ℝ) (A B : List Bool) : Eval t (C A B) ((cp A B).eval t) := by
  have hf : ∀ i ∉ Finset.range A.length, val t (C A B) i = 0 := by
    intro i hi
    have hn : ¬ Overlap A B i := fun h => hi (Finset.mem_range.mpr h.2.1)
    simp [val, C, coeff_mk, ov, hn]
  unfold Eval
  convert hasSum_sum_of_ne_finset_zero hf using 1
  · simp [cp, Polynomial.eval_finsetSum, val, C, coeff_mk]
  · infer_instance

abbrev diff (A B : List Bool) := serB A B - serA A B
def signed (A B : List Bool) (t : ℝ) := ∑' n, val t (diff A B) n

theorem signed_sum (h : Pair A B) (hi : index B < index A) (ht : 0 ≤ t) (ht' : t < 1/2) :
    Eval t (diff A B) (signed A B t) ∧ 0 ≤ signed A B t := by
  obtain ⟨j,hj⟩ := exists_first h hi
  obtain ⟨e, -, gt⟩ := counts h hj
  have hb (n : ℕ) : cntA A B n ≤ cntB A B n := by
    rcases lt_or_ge n (A.length+j) with hn | hn
    · exact (e n hn).le
    · exact (gt n hn).le
  have pos (n : ℕ) : 0 ≤ val t (diff A B) n := by
    rw [val, diff, coeff_cnt, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hb n)) (pow_nonneg ht n)
  have summ : Summable (val t (diff A B)) := by
    apply Summable.of_nonneg_of_le pos _ (summable_geometric_of_lt_one
      (show 0 ≤ 2*t by positivity) (by linarith))
    intro n
    have hh : cntB A B n ≤ 2^n := by
      rw [← card_strings, cntB]
      exact Finset.card_filter_le _ _
    rw [val, diff, coeff_cnt, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
    have : (cntB A B n : ℝ) ≤ 2^n := by exact_mod_cast hh
    exact le_trans (sub_le_self _ (by positivity)) this
  exact ⟨summ.hasSum, tsum_nonneg pos⟩

/-- Eliminate the formal root before evaluating the signed series. -/
theorem eliminated (h : Pair A B) :
    let F := s * (s * kap A B ^ 2 + 4 * Zp A B)
    let L := s + Zp A B + Zq A B
    (2 * w A * E A B * (C A A - C B B) - F * diff A B)^2 =
      (L * diff A B)^2 * F := by
  intro F L
  obtain ⟨φ, ψ, g, G, hl, hb⟩ := signedRoot h
  let T := s * (φ + ψ - 1)
  have ht : T^2 = F := by
    unfold F T
    rw [← G.quad, G.φψ]
    unfold kap
    ring
  have he : 2 * w A * E A B * (C A A - C B B) - F * diff A B =
      (L * diff A B) * T := by
    rw [← ht]
    have h1 : L + T = 2*s*φ*ψ := hl.symm
    have h2 : T * g = 1 := G.gρ
    unfold diff
    linear_combination -(serB A B - serA A B) * T * h1 - 2 * T * hb -
      2 * w A * E A B * (C A A - C B B) * h2
  rw [he, mul_pow, ht]

def uP (A B : List Bool) : Polynomial ℝ :=
  Polynomial.X^A.length * (1 + cp A A + cp B B - cp A B - cp B A)

def dP (A B : List Bool) := cp A A - cp B B
def kP (A B : List Bool) := 1 - cp A A + cp B B
def fP (A B : List Bool) := cp A A + cp A A * cp B B - cp A B * cp B A

lemma upEval (t : ℝ) (A B : List Bool) :
    Eval t (w A * E A B) ((uP A B).eval t) := by
  simp only [uP, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_one]
  exact ((evalX t).pow _).mul (((((evalOne t).add (evalC t A A)).add
    (evalC t B B)).sub (evalC t A B)).sub (evalC t B A))

lemma fpEval (t : ℝ) (A B : List Bool) : Eval t (xi A B) ((fP A B).eval t) := by
  simp only [fP, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul]
  exact ((evalC t A A).add ((evalC t A A).mul (evalC t B B))).sub
    ((evalC t A B).mul (evalC t B A))

theorem evaluated (h : Pair A B) (hi : index B < index A) (ht : 0 ≤ t) (ht' : t < 1/2) :
    let S := 1 - 2*t
    let P := S * (fP A B).eval t + (uP A B).eval t
    let Q := S * (fP B A).eval t + (uP A B).eval t
    let F := S * (S * (kP A B).eval t ^ 2 + 4 * P)
    let L := S + P + Q
    (2 * (uP A B).eval t * (dP A B).eval t - F * signed A B t)^2 =
      (L * signed A B t)^2 * F := by
  intro S P Q F L
  have hs : Eval t s S := (evalOne t).sub ((evalTwo t).mul (evalX t))
  have hk : Eval t (kap A B) ((kP A B).eval t) := by
    simp only [kP, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_sub]
    exact ((evalOne t).sub (evalC t A A)).add (evalC t B B)
  have hd : Eval t (C A A - C B B) ((dP A B).eval t) := by
    rw [dP, Polynomial.eval_sub]
    exact (evalC t A A).sub (evalC t B B)
  have hu := upEval t A B
  have hp : Eval t (Zp A B) P := (hs.mul (fpEval t A B)).add hu
  have hq : Eval t (Zq A B) Q := (hs.mul (fpEval t B A)).add hu
  have hf := hs.mul ((hs.mul (hk.pow 2)).add ((evalFour t).mul hp))
  have hl := (hs.add hp).add hq
  have hb := (signed_sum h hi ht ht').1
  have lhs := ((((evalTwo t).mul hu).mul hd).sub (hf.mul hb)).pow 2
  rw [← mul_assoc (2 : ℚ⟦X⟧), eliminated h] at lhs
  exact HasSum.unique lhs (((hl.mul hb).pow 2).mul hf)

end
end Connected.AliceBob.Seven
