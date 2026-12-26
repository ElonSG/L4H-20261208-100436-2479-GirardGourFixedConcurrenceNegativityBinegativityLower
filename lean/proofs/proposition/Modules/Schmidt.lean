import LocalUnitary
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators
namespace GirardGour2479

private abbrev Q := GirardGourQubitPair
private abbrev M := GirardGourTwoQubitMatrix
private abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U₂ := Matrix.unitaryGroup (Fin 2) ℂ

theorem odd_schmidt {ψ : Q → ℂ} (hnorm : ∑ x, ‖ψ x‖^2 = 1)
    (hdet : (reshape ψ).det ≠ 0) :
    ∃ (U V : U₂) (u v : ℝ), 0 < u ∧ 0 < v ∧ u^2+v^2 = 1 ∧
      (tensor U V : M) *ᵥ ψ = oddVector u v := by
  let X := reshape ψ
  let A := X * star X
  have hA : A.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  let W := hA.isHermitian.eigenvectorUnitary
  let eigen := hA.isHermitian.eigenvalues
  have heigen_pos (i : Fin 2) : 0 < eigen i := by
    have hn := hA.eigenvalues_nonneg i
    have hX : IsUnit X := (Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hAdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp (hX.mul hX.star)).ne_zero
    rw [hA.isHermitian.det_eq_prod_eigenvalues] at hAdet
    have hne : (eigen i : ℂ) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hAdet) i (Finset.mem_univ _)
    exact lt_of_le_of_ne hn (fun h => hne (by simp [← h]))
  let q := fun i => √(eigen i)
  have hq (i : Fin 2) : 0 < q i := Real.sqrt_pos.2 (heigen_pos i)
  have hq_sq (i : Fin 2) : q i ^ 2 = eigen i := Real.sq_sqrt (heigen_pos i).le
  let D := Matrix.diagonal (fun i : Fin 2 => (q i : ℂ))
  let E := Matrix.diagonal (fun i : Fin 2 => (↑(q i) : ℂ)⁻¹)
  have hE : star E = E := by
    simp [E, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, star_inv₀]
  have hDE : D * E = 1 := by
    dsimp only [D, E]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext i
    exact mul_inv_cancel₀ (by exact_mod_cast (hq i).ne')
  have hdiag : star (W : QMat) * A * (W : QMat) = D * D := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    have hs := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hs
    rw [hs]
    congr 1
    funext i
    have h := congrArg (fun r : ℝ => (r : ℂ)) (hq_sq i)
    push_cast at h
    change (eigen i : ℂ) = (q i : ℂ) * (q i : ℂ)
    simpa only [pow_two] using h.symm
  let R := E * (star (W : QMat) * X)
  have hR : R ∈ U₂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (E * (star (W : QMat) * X)) * star (E * (star (W : QMat) * X)) = 1
    have hstar : star (E * (star (W : QMat) * X)) = (star X * (W : QMat)) * E := by
      rw [star_mul, star_mul, star_star, hE]
    have hc : E * D = 1 := by
      dsimp only [E, D]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
      funext i
      exact inv_mul_cancel₀ (by exact_mod_cast (hq i).ne')
    rw [hstar]
    calc
      E * (star (W : QMat) * X) * (star X * (W : QMat) * E) =
        E * (star (W : QMat) * A * (W : QMat)) * E := by
          simp only [A, mul_assoc]
      _ = (E * D) * (D * E) := by rw [hdiag]; simp only [mul_assoc]
      _ = 1 := by rw [hc, hDE, mul_one]
  let S : QMat := !![0,1; -1,0]
  have hS : S ∈ U₂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply]
  let V : U₂ := UnitaryGroup.transpose (⟨star R * S, mul_mem (star (⟨R,hR⟩ : U₂)).property hS⟩ : U₂)
  have hV : (V : QMat)ᵀ = star R * S := Matrix.transpose_transpose _
  have hunit : q 0 ^ 2 + q 1 ^ 2 = 1 := by
    rw [hq_sq, hq_sq]
    have ht := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    simp only [Complex.add_re, Fin.sum_univ_two] at ht
    change A.trace.re = eigen 0 + eigen 1 at ht
    rw [← ht]
    rw [show A.trace.re = ∑ i : Q, ‖ψ i‖^2 from ?_]
    · exact hnorm
    simp [A, X, reshape, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply,
      Fintype.sum_prod_type]
  refine ⟨star W, V, q 0, q 1, hq 0, hq 1, hunit, ?_⟩
  have hDW : D * R = star (W : QMat) * X := by simp [R, ← mul_assoc, hDE]
  have hm : reshape ((tensor (star W) V : M) *ᵥ ψ) = D * S := by
    rw [tensor_reshape, hV]
    change (star (W : QMat) * X) * (star R * S) = _
    rw [← hDW, mul_assoc, ← mul_assoc R (star R) S,
      Matrix.mem_unitaryGroup_iff.mp hR, one_mul]
  have ho : reshape (oddVector (q 0) (q 1)) = D*S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reshape, oddVector, D, S, Matrix.diagonal_mul, Matrix.of_apply]
  funext p
  obtain ⟨i,j⟩ := p
  exact congrArg (fun Y : QMat => Y i j) (hm.trans ho.symm)

theorem negative_eigenvector_entangled {ρ : M} (hρ : ρ.PosSemidef) {ψ : Q → ℂ}
    (hunit : ∑ x, ‖ψ x‖^2 = 1) {l : ℝ} (hl : l < 0)
    (heig : girardGourPartialTranspose ρ *ᵥ ψ = (l : ℂ) • ψ) :
    (reshape ψ).det ≠ 0 := by
  intro hz
  have hz' : ψ (0,0) * ψ (1,1) - ψ (0,1) * ψ (1,0) = 0 := by
    simpa [reshape, Matrix.det_fin_two] using hz
  obtain ⟨s,t,hst⟩ := product_of_det_zero ψ hz'
  have hem : ψ = fun p => s p.1 * t p.2 := funext hst
  have hnon : 0 ≤ (star ψ ⬝ᵥ (girardGourPartialTranspose ρ *ᵥ ψ)).re := by
    rw [hem, partialTranspose_product_expectation]
    exact (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg _)).1
  rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hnon
  have hnorm : (star ψ ⬝ᵥ ψ).re = 1 := by
    rw [dotProduct, Complex.re_sum, ← hunit]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  rw [hnorm, mul_one] at hnon
  exact hl.not_ge hnon

end GirardGour2479

