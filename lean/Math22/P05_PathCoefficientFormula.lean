import Math22.P05_TreeCumulants
import Mathlib.NumberTheory.ZetaValues

/-! # The Bernoulli formula for the path integral in §3.2 -/

namespace Math22.P05

open Polynomial MeasureTheory

private noncomputable def scaledBernoulliDifference (n : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ n / n.factorial) *
    (((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).comp (C (2⁻¹ : ℝ) * (X + 1)) -
     ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).comp (C (2⁻¹ : ℝ) * X))

private theorem scaledBernoulliDifference_eval (n : ℕ) (x : ℝ) :
    (scaledBernoulliDifference n).eval x = (2 : ℝ) ^ n / n.factorial *
      (bernoulliFun n (2⁻¹ * (x + 1)) - bernoulliFun n (2⁻¹ * x)) := by
  simp [scaledBernoulliDifference, bernoulliFun, eval_comp]

private theorem scaledBernoulliDifference_one : scaledBernoulliDifference 1 = 1 := by
  apply Polynomial.funext
  intro x
  rw [scaledBernoulliDifference_eval]
  norm_num
  ring

private theorem scaledBernoulliDifference_derivative (n : ℕ) : (scaledBernoulliDifference (n + 1)).derivative = scaledBernoulliDifference n := by
  have hscale : (2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) * 2⁻¹ * ((n : ℝ) + 1) =
      (2 : ℝ) ^ n / n.factorial := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  have hbern : ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℝ)).derivative =
      C ((n : ℝ) + 1) * (Polynomial.bernoulli n).map (algebraMap ℚ ℝ) := by
    rw [derivative_map, Polynomial.derivative_bernoulli_add_one, Polynomial.map_mul]
    congr 1
    simp [C_add]
  simp only [scaledBernoulliDifference, derivative_C_mul, map_sub, derivative_comp, derivative_add,
    derivative_X, derivative_one, add_zero, mul_one, hbern, C_mul_comp]
  rw [mul_sub]
  simp only [← mul_assoc, ← C_mul]
  rw [hscale, mul_sub]

private theorem G_eq_bernoulliDifference (m : ℕ) :
    G m = C ((-2 : ℝ) ^ m) * scaledBernoulliDifference (2 * m + 1) := by
  induction m with
  | zero => simp [G_zero, scaledBernoulliDifference_one]
  | succ m ih =>
    let P : ℝ[X] := C ((-2 : ℝ) ^ (m + 1)) * scaledBernoulliDifference (2 * (m + 1) + 1)
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 := by omega
    have hP : P.derivative.derivative = (-2 : ℝ) • G m := by
      rw [ih, smul_eq_C_mul]
      simp only [P, hidx, derivative_C_mul, scaledBernoulliDifference_derivative,
        pow_succ', ← C_mul, ← mul_assoc]
    have hzero : (bernoulli (2 * (m + 1) + 1) : ℝ) = 0 := by
      rw [_root_.bernoulli_eq_zero_of_odd
        (show Odd (2 * (m + 1) + 1) from ⟨m + 1, by omega⟩) (by omega), Rat.cast_zero]
    have h0 : P.eval 0 = 0 := by
      simp only [P, eval_mul, eval_C, scaledBernoulliDifference_eval]
      rw [zero_add, mul_one, mul_zero, bernoulliFun_eval_half_eq_zero, bernoulliFun_eval_zero,
        hzero, sub_self, mul_zero, mul_zero]
    have h1 : P.eval 1 = 0 := by
      simp only [P, eval_mul, eval_C, scaledBernoulliDifference_eval]
      have h := bernoulliFun_endpoints_eq_of_ne_one (k := 2 * (m + 1) + 1) (by omega)
      rw [show (2⁻¹ : ℝ) * (1 + 1) = 1 by norm_num, mul_one, h,
        bernoulliFun_eval_half_eq_zero, bernoulliFun_eval_zero, hzero, sub_self, mul_zero, mul_zero]
    change G (m + 1) = P
    apply sub_eq_zero.mp
    apply poly_bvp_unique
    · rw [map_sub, map_sub, G_second_deriv, hP, sub_self]
    · rw [eval_sub, G_eval_zero, h0, sub_self]
    · rw [eval_sub, G_eval_one, h1, sub_self]

private theorem scaledBernoulliDifference_endpoints {n : ℕ} (hn : n ≠ 1) :
    (scaledBernoulliDifference n).eval 1 - (scaledBernoulliDifference n).eval 0 =
      4 * ((2 : ℝ) ^ n - 1) * (bernoulli n : ℝ) / (n.factorial : ℝ) := by
  rw [scaledBernoulliDifference_eval, scaledBernoulliDifference_eval]
  rw [show (2⁻¹ : ℝ) * (1 + 1) = 1 by norm_num, mul_one, zero_add, mul_one, mul_zero]
  rw [bernoulliFun_endpoints_eq_of_ne_one hn, bernoulliFun_eval_half, bernoulliFun_eval_zero]
  have htwo : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [htwo, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  ring

/-- The path integral in §3.2 has the closed Bernoulli form. -/
theorem P_val_eq_bernoulli {e : ℕ} (he : 2 ≤ e) :
    P_val e = (2 : ℝ) ^ e * ((2 : ℝ) ^ (2 * e) - 1) * |(bernoulli (2 * e) : ℝ)| := by
  have hidx : 2 * (e - 1) + 1 + 1 = 2 * e := by omega
  have hsum : 1 + (e - 2) = e - 1 := by omega
  have hfac : ((2 * e).factorial : ℝ) = (2 * (e : ℝ)) * ((2 * e - 1).factorial : ℝ) := by
    have hnat : (2 * e).factorial = (2 * e) * (2 * e - 1).factorial := by
      conv_lhs => rw [show 2 * e = (2 * e - 1) + 1 by omega]
      rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * e)]
    exact_mod_cast hnat
  have hI := integral_poly_deriv (scaledBernoulliDifference ((2 * (e - 1) + 1) + 1)) 0 1
  rw [scaledBernoulliDifference_derivative, hidx, scaledBernoulliDifference_endpoints (by omega)] at hI
  have hsigned : P_val e = 2 * (-2 : ℝ) ^ (e - 1) * ((2 : ℝ) ^ (2 * e) - 1) *
      (bernoulli (2 * e) : ℝ) := by
    rw [P_val, G_prod_integral_eq, hsum, G_eq_bernoulliDifference]
    simp only [eval_mul, eval_C]
    rw [intervalIntegral.integral_const_mul, hI, hfac]
    field_simp [show (e : ℝ) ≠ 0 by exact_mod_cast (show e ≠ 0 by omega),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * e - 1))]
    ring
  have habs := congrArg abs hsigned
  have hnonneg : 0 ≤ (2 : ℝ) ^ (2 * e) - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  rw [abs_of_pos (P_val_pos he), abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg hnonneg] at habs
  norm_num at habs
  have hpow : (2 : ℝ) ^ e = 2 * (2 : ℝ) ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
  exact hpow ▸ habs

end Math22.P05
