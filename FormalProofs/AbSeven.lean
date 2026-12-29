import AbSharp2

namespace Connected.AliceBob.Seven
open PowerSeries
noncomputable section
variable {A B : List Bool}

def mass (f : ℚ⟦X⟧) (n : ℕ) := ∑ i ∈ Finset.range n, coeff i f / 2^i

def atHalf (A B : List Bool) := ∑ i ∈ Finset.range A.length, ov A B i / 2^i

theorem shift (f : ℚ⟦X⟧) (n : ℕ) : mass (X*f) (n+1) = mass f n / 2 := by
  unfold mass
  rw [Finset.sum_range_succ', Finset.sum_div]
  simp only [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X,
    zero_mul, zero_div, add_zero, pow_succ]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem incr {f : ℚ⟦X⟧} (hf : Nonneg f) (n : ℕ) : mass f n ≤ mass f (n+1) := by
  unfold mass
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (div_nonneg (hf n) (by positivity))

theorem posMass {f : ℚ⟦X⟧} (hf : Nonneg f) (hc : constantCoeff f = 1)
    {k : ℕ} (hk : 1 ≤ k) : 0 < mass f k := by
  have hm : Monotone (mass f) := monotone_nat_of_le_succ (incr hf)
  apply lt_of_lt_of_le _ (hm hk)
  simp [mass, coeff_zero_eq_constantCoeff_apply, hc]

theorem massSub (f g : ℚ⟦X⟧) (n : ℕ) : mass (f-g) n = mass f n - mass g n := by
  simp [mass, sub_div, Finset.sum_sub_distrib]

theorem fromFib (f : ℚ⟦X⟧) (hf : Nonneg f) (hc : constantCoeff f = 1)
    (n : ℕ) : 0 < mass ((1-X-X^2)*f) (n+2) := by
  rw [sub_mul, sub_mul, one_mul, sq, mul_assoc, massSub, massSub, shift, shift, shift]
  linarith [incr hf n, incr hf (n+1), posMass hf hc (k := n+2) (by omega)]

def small (A B : List Bool) : Prop :=
  index B < index A → 0 < 1 + index A + index B - atHalf A B - atHalf B A

instance (A B : List Bool) : Decidable (small A B) := by unfold small; infer_instance

set_option maxHeartbeats 2000000 in
theorem tiny (h : Pair A B) (hk : A.length ≤ 4) : small A B := by
  have h2 := h.two
  have hl := h.len
  match A, B, hk, h2, hl with
  | [a,b], [c,d], _, _, _ =>
    exact (by decide +kernel : ∀ a b c d : Bool, small [a,b] [c,d]) a b c d
  | [a,b,c], [d,e,f], _, _, _ =>
    exact (by decide +kernel : ∀ a b c d e f : Bool, small [a,b,c] [d,e,f]) a b c d e f
  | [a,b,c,d], [e,f,g,h], _, _, _ =>
    exact (by decide +kernel : ∀ a b c d e f g h : Bool, small [a,b,c,d] [e,f,g,h]) a b c d e f g h

theorem endpoint (h : Pair A B) (hi : index B < index A) :
    0 < 1 + index A + index B - atHalf A B - atHalf B A := by
  by_cases hk : A.length ≤ 4
  · exact tiny h hk hi
  have eq : mass (E A B) A.length = 1 + index A + index B - atHalf A B - atHalf B A := by
    have one : mass 1 A.length = 1 := by
      have h2 := h.two
      simp [mass, coeff_one, ite_div, show 0 < A.length by omega]
    have plus (f g : ℚ⟦X⟧) : mass (f+g) A.length = mass f A.length + mass g A.length := by
      simp [mass, add_div, Finset.sum_add_distrib]
    rw [E, massSub, massSub, plus, plus, one]
    simp only [mass, C, coeff_mk, atHalf, index, h.len]
  rw [← eq]
  have hc : constantCoeff (E A B) = 1 := by simp [E, constC]
  by_cases ha : Constant A
  · exact posMass (Paper.constant_a h hi ha).2.1 hc (by omega)
  obtain ⟨j,hj⟩ := exists_first h hi
  have hf := fib h hj ha (not_constant_right h hj) (by omega)
  let d : ℚ⟦X⟧ := 1-X-X^2
  have hd : constantCoeff d = 1 := by simp [d]
  have he : constantCoeff (E A B * d⁻¹) = 1 := by simp [hc, hd]
  have key := fromFib _ hf he (A.length - 2)
  change 0 < mass (d * (E A B * d⁻¹)) _ at key
  rwa [mul_left_comm, PowerSeries.mul_inv_cancel _ (by rw [hd]; norm_num), mul_one,
    Nat.sub_add_cancel h.two] at key

theorem longBound (h : Pair A B) (hi : index B < index A)
    (hk : 10 ≤ A.length) (halt : Overlap A A 2 → 12 ≤ A.length) (n : ℕ) :
    winB A B n < 1/2 := by
  obtain ⟨j,hj⟩ := exists_first h hi
  apply winB_lt_half
  by_cases ha : Constant A
  · exact const h hj ha n
  exact long h hj ha (not_constant_right h hj) hk halt n

end
end Connected.AliceBob.Seven
