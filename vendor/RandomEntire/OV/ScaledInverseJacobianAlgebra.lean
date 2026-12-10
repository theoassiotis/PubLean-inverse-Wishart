module

public import OV.HermitianInverseSpectrum

/-! # The exact Hermitian inverse Jacobian factor from Weyl coordinates -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital OV.Ensembles

theorem card_strictUpper_succ (N : ℕ) :
    Fintype.card (StrictUpperIndex (N + 1)) = Fintype.card (StrictUpperIndex N) + N := by
  have h := Fintype.card_congr (strictUpperSuccEquiv N)
  simpa using h.symm

theorem hermitian_entry_dimension (N : ℕ) :
    N + 2 * Fintype.card (StrictUpperIndex N) = N * N := by
  induction N with
  | zero =>
    have : IsEmpty (StrictUpperIndex 0) := ⟨fun p => Fin.elim0 p.val.1⟩
    simp
  | succ N ih =>
    rw [card_strictUpper_succ]
    nlinarith

theorem indexPairs_card_eq (N : ℕ) : (indexPairs N).card = Fintype.card (StrictUpperIndex N) := by
  simp [StrictUpperIndex, indexPairs, Fintype.card_subtype]

theorem abs_det_vandermonde_scale {N : ℕ} (x : Fin N → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    |(Matrix.vandermonde (fun i => c * x i)).det| =
      c ^ (indexPairs N).card * |(Matrix.vandermonde x).det| := by
  rw [abs_det_vandermonde, abs_det_vandermonde]
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem abs_det_vandermonde_scaledReciprocal {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    |(Matrix.vandermonde (scaledReciprocalReverse x)).det| =
      (2 : ℝ) ^ (indexPairs N).card * |(Matrix.vandermonde x).det| / (∏ i, x i ^ (N - 1)) := by
  have he : scaledReciprocalReverse x = fun i => (2 : ℝ) * reciprocalReverse x i := by
    funext i
    rfl
  rw [he, abs_det_vandermonde_scale _ _ (by norm_num), abs_det_vandermonde_reciprocalReverse x hx]
  ring

/-- This is precisely |det D(H -> 2 H^-1)| on the N^2 real entry coordinates. -/
noncomputable def inverseJacobian {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (2 : ℝ) ^ (N * N) / (∏ i, x i) ^ (2 * N)

theorem inverseJacobian_pos {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    0 < inverseJacobian x := by
  exact div_pos (by positivity) (pow_pos (Finset.prod_pos (fun i _ => hx i)) _)


theorem inverseJacobian_weyl {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    |(Matrix.vandermonde (scaledReciprocalReverse x)).det| ^ 2 *
      ((2 : ℝ)^N * ∏ i, ((x i)^2)⁻¹) =
      inverseJacobian x * |(Matrix.vandermonde x).det| ^ 2 := by
  have hp : 0 < ∏ i, x i := Finset.prod_pos (fun i _ => hx i)
  have hj : ∏ i, ((x i)^2)⁻¹ = ((∏ i, x i)^2)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← Finset.prod_pow]
  rw [abs_det_vandermonde_scaledReciprocal x hx, hj]
  simp_rw [Finset.prod_pow]
  unfold inverseJacobian
  by_cases hn : N = 0
  · subst N
    simp [indexPairs]
  have hn1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hn
  have hdim : 2 * (indexPairs N).card + N = N * N := by
    rw [indexPairs_card_eq]
    linarith [hermitian_entry_dimension N]
  have hexp : (N - 1) * 2 + 2 = 2 * N := by omega
  rw [div_pow, mul_pow, ← pow_mul, div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = ((2 : ℝ)^((indexPairs N).card * 2) * (2 : ℝ)^N) *
        |(Matrix.vandermonde x).det|^2 * (((∏ i, x i)^((N - 1) * 2))⁻¹ * ((∏ i, x i)^2)⁻¹) := by ring
    _ = _ := by
      rw [← pow_add, ← mul_inv, ← pow_add, hexp]
      rw [Nat.mul_comm (indexPairs N).card 2, hdim]
      ring

end OV.MatrixModel
