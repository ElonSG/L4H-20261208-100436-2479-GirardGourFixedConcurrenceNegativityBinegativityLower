import Target
import Scalar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators
namespace GirardGour2479

private abbrev Q := GirardGourQubitPair
private abbrev M := GirardGourTwoQubitMatrix

theorem partialTranspose_hermitian {ρ : M} (hρ : ρ.IsHermitian) :
    (girardGourPartialTranspose ρ).IsHermitian := by
  ext ⟨i,j⟩ ⟨k,l⟩
  exact congrFun (congrFun hρ (i,l)) (k,j)

theorem partialTranspose_product_expectation (ρ : M) (a b : Fin 2 → ℂ) :
    star (fun p : Q => a p.1 * b p.2) ⬝ᵥ
        (girardGourPartialTranspose ρ *ᵥ (fun p : Q => a p.1 * b p.2)) =
      star (fun p : Q => a p.1 * star (b p.2)) ⬝ᵥ
        (ρ *ᵥ (fun p : Q => a p.1 * star (b p.2))) := by
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_mul', star_star,
    girardGourPartialTranspose, Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  ring

theorem product_of_det_zero (v : Q → ℂ)
    (h : v (0,0) * v (1,1) - v (0,1) * v (1,0) = 0) :
    ∃ a b : Fin 2 → ℂ, ∀ p : Q, v p = a p.1 * b p.2 := by
  by_cases h00 : v (0,0) = 0
  · by_cases h01 : v (0,1) = 0
    · refine ⟨![0,1], ![v (1,0),v (1,1)], ?_⟩
      rintro ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [h00,h01]
    · have h10 : v (1,0) = 0 := by
        have hz : v (0,1) * v (1,0) = 0 := by linear_combination -h + v (1,1)*h00
        exact (mul_eq_zero.mp hz).resolve_left h01
      refine ⟨![v (0,1),v (1,1)], ![0,1], ?_⟩
      rintro ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [h00,h10]
  · refine ⟨![1, v (1,0)/v (0,0)], ![v (0,0),v (0,1)], ?_⟩
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [div_mul_cancel₀ _ h00]
    rw [div_mul_eq_mul_div, eq_div_iff h00]
    linear_combination h

private noncomputable def determinant (v : Q → ℂ) : ℂ :=
  v (0,0) * v (1,1) - v (0,1) * v (1,0)

private theorem det_combination_zero (v w : Q → ℂ) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ determinant (fun p => a * v p + b * w p) = 0 := by
  by_cases hw : determinant w = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by simpa using hw⟩
  let k := v (0,0)*w (1,1)+w (0,0)*v (1,1)-v (0,1)*w (1,0)-w (0,1)*v (1,0)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (k^2 - 4*determinant w*determinant v) (by norm_num : 0 < 2)
  let t := (-k+r)/(2*determinant w)
  refine ⟨1, t, Or.inl one_ne_zero, ?_⟩
  have hz : determinant w * t^2 + k*t + determinant v = 0 := by
    dsimp only [t]
    field_simp
    linear_combination hr
  unfold determinant at hz ⊢
  dsimp only [k] at hz
  linear_combination hz

theorem partialTranspose_unique_negative {ρ : M} (hρ : ρ.PosSemidef)
    (hA := partialTranspose_hermitian hρ.isHermitian) {i j : Q}
    (hi : hA.eigenvalues i < 0) (hj : hA.eigenvalues j < 0) : i = j := by
  classical
  by_contra hij
  let U := hA.eigenvectorUnitary
  let v : Q → ℂ := fun p => (U : M) p i
  let w : Q → ℂ := fun p => (U : M) p j
  obtain ⟨a, b, hab, hd⟩ := det_combination_zero v w
  let y : Q → ℂ := fun p => a*v p + b*w p
  obtain ⟨s, t, hy⟩ := product_of_det_zero y hd
  have hnonneg : 0 ≤ star y ⬝ᵥ (girardGourPartialTranspose ρ *ᵥ y) := by
    have he : y = fun p => s p.1 * t p.2 := funext hy
    rw [he, partialTranspose_product_expectation]
    exact hρ.dotProduct_mulVec_nonneg _
  have hinner (k l : Q) : star (fun p => (U : M) p k) ⬝ᵥ
      (fun p => (U : M) p l) = if k = l then 1 else 0 := by
    have h := congrArg (fun A : M => A k l) (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, dotProduct, Pi.star_apply] using h
  have hv : girardGourPartialTranspose ρ *ᵥ v = (hA.eigenvalues i : ℂ) • v := by
    simpa only [v, U, Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.smul_def, Complex.real_smul, smul_eq_mul] using
      hA.mulVec_eigenvectorBasis i
  have hw : girardGourPartialTranspose ρ *ᵥ w = (hA.eigenvalues j : ℂ) • w := by
    simpa only [w, U, Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.smul_def, Complex.real_smul, smul_eq_mul] using
      hA.mulVec_eigenvectorBasis j
  have hy' : y = a • v + b • w := rfl
  have hs : star y ⬝ᵥ (girardGourPartialTranspose ρ *ᵥ y) =
      (star a * a) * (hA.eigenvalues i : ℂ) + (star b * b) * (hA.eigenvalues j : ℂ) := by
    rw [hy', mulVec_add, mulVec_smul, mulVec_smul, hv, hw, star_add, star_smul, star_smul]
    simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      hinner, v, w, hij, Ne.symm hij, smul_eq_mul, mul_assoc]
    ring
  have ha : (star a * a).re = ‖a‖^2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  have hb : (star b * b).re = ‖b‖^2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  have hnon := (Complex.nonneg_iff.mp hnonneg).1
  have hm (x : ℂ) (r : ℝ) : (x * (r : ℂ)).re = x.re*r := by simp [Complex.mul_re]
  simp only [hs, Complex.add_re, hm, ha, hb] at hnon
  rcases hab with ha' | hb'
  · have hneg := mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr ha') 2) hi
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖b‖) hj.le
    linarith
  · have hneg := mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hb') 2) hj
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖a‖) hi.le
    linarith

private theorem negativePart_of_unique {A : M} (hA : A.IsHermitian) {i : Q}
    (hi : hA.eigenvalues i < 0) (hother : ∀ j, j ≠ i → 0 ≤ hA.eigenvalues j) :
    let ψ : Q → ℂ := fun x => (hA.eigenvectorUnitary : M) x i
    A⁻ = (-hA.eigenvalues i) • vecMulVec ψ (star ψ) := by
  classical
  dsimp only
  rw [CFC.negPart_def, cfcₙ_eq_cfc (hf0 := by simp), hA.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  let U := hA.eigenvectorUnitary
  have hd (j : Q) : (hA.eigenvalues j)⁻ = if j = i then -hA.eigenvalues i else 0 := by
    by_cases hji : j = i
    · subst j
      simp [_root_.negPart_def, max_eq_left (by linarith : 0 ≤ -hA.eigenvalues i)]
    · simp [hji, _root_.negPart_def, max_eq_right (by linarith [hother j hji] : -hA.eigenvalues j ≤ 0)]
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Function.comp_apply, hd, Matrix.star_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul]
  let r := -hA.eigenvalues i
  change (∑ j : Q, (U : M) x j * ((if j = i then r else 0 : ℝ) : ℂ) * star ((U : M) y j)) = _
  have hterm (j : Q) : (U : M) x j * ((if j = i then r else 0 : ℝ) : ℂ) * star ((U : M) y j) =
      if j = i then (U : M) x j * (r : ℂ) * star ((U : M) y j) else 0 := by
    split <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, r, U, Complex.ofReal_neg]
  ring

/-- In an entangled two-qubit state the negative part of the partial transpose is rank one. -/
theorem partialTranspose_negative_rank_one {ρ : M} (hρ : ρ.PosSemidef)
    (hn : 0 < girardGourNegativity ρ) :
    ∃ ψ : Q → ℂ, (∑ x, ‖ψ x‖^2 = 1) ∧
      girardGourPartialTranspose ρ *ᵥ ψ = (-(girardGourNegativity ρ / 2) : ℂ) • ψ ∧
      (girardGourPartialTranspose ρ)⁻ =
        (girardGourNegativity ρ / 2) • vecMulVec ψ (star ψ) := by
  classical
  let A := girardGourPartialTranspose ρ
  have hA : A.IsHermitian := partialTranspose_hermitian hρ.isHermitian
  have hneg : ∃ i, hA.eigenvalues i < 0 := by
    by_contra! h
    have hpsd := hA.posSemidef_iff_eigenvalues_nonneg.mpr h
    have hzero := (CFC.negPart_eq_zero_iff A hA.isSelfAdjoint).mpr
      (Matrix.nonneg_iff_posSemidef.mpr hpsd)
    change 0 < 2 * (A⁻).trace.re at hn
    simp [hzero] at hn
  obtain ⟨i, hi⟩ := hneg
  have ho (j : Q) (hne : j ≠ i) : 0 ≤ hA.eigenvalues j :=
    le_of_not_gt fun hj => hne (partialTranspose_unique_negative hρ hA hj hi)
  let U := hA.eigenvectorUnitary
  let ψ : Q → ℂ := fun x => (U : M) x i
  have hψ : ∑ x, ‖ψ x‖^2 = 1 := by
    have he := congrArg (fun B : M => (B i i).re) (Unitary.coe_star_mul_self U)
    have hre (z : ℂ) : (star z * z).re = ‖z‖^2 := by
      simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
    simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Pi.star_apply,
      hre, Matrix.one_apply_eq, Complex.one_re, ψ] using he
  have hpart : A⁻ = (-hA.eigenvalues i) • vecMulVec ψ (star ψ) :=
    negativePart_of_unique hA hi ho
  have htrace : (vecMulVec ψ (star ψ)).trace.re = 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct, Complex.re_sum, ← hψ]
    apply Finset.sum_congr rfl
    intro x _
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  have hnum : girardGourNegativity ρ / 2 = -hA.eigenvalues i := by
    change 2 * (A⁻).trace.re / 2 = _
    rw [hpart, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, htrace, mul_one]
    ring
  refine ⟨ψ, hψ, ?_, ?_⟩
  · have hcast : ((girardGourNegativity ρ / 2 : ℝ) : ℂ) = (girardGourNegativity ρ : ℂ) / 2 := by
      simp [Complex.ofReal_div]
    rw [← hcast, hnum, Complex.ofReal_neg, neg_neg]
    simpa only [ψ, U, Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.smul_def,
      Complex.real_smul, smul_eq_mul] using hA.mulVec_eigenvectorBasis i
  · rw [hnum]
    exact hpart

end GirardGour2479

