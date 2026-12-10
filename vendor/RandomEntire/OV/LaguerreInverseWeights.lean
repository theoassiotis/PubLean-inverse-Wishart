module

public import OV.ScaledInverseDensityTransport

/-! # The literal Laguerre and inverse-Laguerre weights at the source scale -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Ensembles

open OV.MatrixModel OV.Orbital

noncomputable def laguerreProduct (η : ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ i, (x i)^η * Real.exp (-x i)

noncomputable def inverseLaguerreProduct (η : ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ i, (x i)^(-η - 2 * (N : ℝ)) * Real.exp (-2 / x i)

theorem measurable_laguerreProduct (η : ℝ) (N : ℕ) : Measurable (@laguerreProduct η N) := by
  unfold laguerreProduct
  fun_prop

theorem measurable_inverseLaguerreProduct (η : ℝ) (N : ℕ) : Measurable (@inverseLaguerreProduct η N) := by
  unfold inverseLaguerreProduct
  fun_prop

theorem inverseJacobian_eq_rpow {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    inverseJacobian x = (2 : ℝ)^((N : ℝ)*(N : ℝ)) * (∏ i, x i)^(-2 * (N : ℝ)) := by
  have hp : 0 ≤ ∏ i, x i := (Finset.prod_pos (fun i _ => hx i)).le
  rw [inverseJacobian, div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) (N * N),
    ← Real.rpow_natCast (∏ i, x i) (2 * N), ← Real.rpow_neg hp]
  congr 2 <;> push_cast <;> ring

theorem inverseLaguerreProduct_scaledReciprocal {N : ℕ} (η : ℝ) (x : Fin N → ℝ)
    (hx : ∀ i, 0 < x i) :
    inverseJacobian x * inverseLaguerreProduct η (scaledReciprocalReverse x) =
      (2 : ℝ)^(-(N : ℝ)*(η + (N : ℝ))) * laguerreProduct η x := by
  let p : ℝ := -η - 2 * (N : ℝ)
  have hp (t : ℝ) (ht : 0 < t) :
      (2 / t)^p * Real.exp (-2 / (2 / t)) = (2 : ℝ)^p * (t^(-p) * Real.exp (-t)) := by
    have he : -2 / (2 / t) = -t := by field_simp
    rw [he, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    ring
  have hrev : inverseLaguerreProduct η (scaledReciprocalReverse x) =
      ∏ i, (2 / x i)^p * Real.exp (-2 / (2 / x i)) := by
    unfold inverseLaguerreProduct scaledReciprocalReverse
    exact Equiv.prod_comp Fin.revPerm (fun i => (2 / x i)^p * Real.exp (-2 / (2 / x i)))
  have hP : 0 < ∏ i, x i := Finset.prod_pos (fun i _ => hx i)
  rw [hrev]
  simp_rw [hp _ (hx _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_mul_distrib, ← rpow_finset_prod _ _ (fun i _ => (hx i).le) (-p),
    inverseJacobian_eq_rpow x hx,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  unfold laguerreProduct
  rw [Finset.prod_mul_distrib, ← rpow_finset_prod _ _ (fun i _ => (hx i).le) η]
  calc
    _ = ((2 : ℝ)^((N : ℝ)*(N : ℝ)) * (2 : ℝ)^(p * (N : ℝ))) *
        ((∏ i, x i)^(-2*(N : ℝ)) * (∏ i, x i)^(-p)) * ∏ i, Real.exp (-x i) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add hP]
      have h2 : (N : ℝ)*(N : ℝ) + p*(N : ℝ) = -(N : ℝ)*(η+(N : ℝ)) := by dsimp [p]; ring
      have hPexp : -2*(N : ℝ) + -p = η := by dsimp [p]; ring
      rw [h2, hPexp]
      ring

end OV.Ensembles
