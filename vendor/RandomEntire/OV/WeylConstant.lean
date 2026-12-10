module

public import OV.WeylChamberMeasure

/-! # Explicit normalization of the decreasing-chamber Weyl formula -/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace OV.MatrixModel

theorem weylConstant_eq_product (N : ℕ) :
    weylConstant N = ∏ k ∈ Finset.range N,
      (ENNReal.ofReal Real.pi)^k * ENNReal.ofReal (1 / (k.factorial : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [weylConstant_succ, Finset.prod_range_succ, ih]


theorem weylConstant_eq (N : ℕ) :
    weylConstant N = ENNReal.ofReal
      (Real.pi ^ (N * (N - 1) / 2) / (∏ k ∈ Finset.range N, (k.factorial : ℝ))) := by
  rw [weylConstant_eq_product]
  have hk (k : ℕ) : (ENNReal.ofReal Real.pi)^k * ENNReal.ofReal (1 / (k.factorial : ℝ)) =
      ENNReal.ofReal (Real.pi^k / (k.factorial : ℝ)) := by
    have hF : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [ENNReal.ofReal_div_of_pos hF, ENNReal.ofReal_div_of_pos hF,
      ENNReal.ofReal_pow Real.pi_pos.le, ENNReal.ofReal_one, div_eq_mul_inv, one_mul]
    rfl
  simp_rw [hk]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => div_nonneg (pow_nonneg Real.pi_pos.le _) (by positivity)),
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]

end OV.MatrixModel
