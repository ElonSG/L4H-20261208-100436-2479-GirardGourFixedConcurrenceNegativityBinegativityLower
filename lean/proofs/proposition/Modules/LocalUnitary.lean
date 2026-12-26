import SchmidtBlock
import Mathlib.LinearAlgebra.Matrix.Vec

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Kronecker
namespace GirardGour2479

private abbrev Q := GirardGourQubitPair
private abbrev M := GirardGourTwoQubitMatrix
private abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U₂ := Matrix.unitaryGroup (Fin 2) ℂ
private abbrev U₄ := Matrix.unitaryGroup Q ℂ

def tensor (U V : U₂) : U₄ :=
  ⟨(U : QMat) ⊗ₖ (V : QMat), Matrix.kronecker_mem_unitary U.property V.property⟩

def conjugate (U : U₄) (A : M) : M := (U : M) * A * star (U : M)

theorem conjugate_trace (U : U₄) (A : M) : (conjugate U A).trace = A.trace := by
  rw [conjugate, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem conjugate_density (U : U₄) {ρ : M} (hρ : girardGourIsDensity ρ) :
    girardGourIsDensity (conjugate U ρ) :=
  ⟨hρ.1.mul_mul_conjTranspose_same _, (conjugate_trace U ρ).trans hρ.2⟩

theorem conjugate_negPart (U : U₄) {A : M} (hA : A.IsHermitian) :
    (conjugate U A)⁻ = conjugate U A⁻ := by
  have hpos (B : M) (hB : 0 ≤ B) : 0 ≤ conjugate U B :=
    Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp hB).mul_mul_conjTranspose_same _)
  apply (CFC.posPart_negPart_unique ?_ ?_ (hpos _ (CFC.posPart_nonneg A))
    (hpos _ (CFC.negPart_nonneg A))).2
  · simp only [conjugate, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [CFC.posPart_sub_negPart A hA.isSelfAdjoint]
  · simp only [conjugate, mul_assoc, ← mul_assoc (star (U : M)) (U : M),
      Unitary.coe_star_mul_self, one_mul, ← mul_assoc A⁺ A⁻, CFC.posPart_mul_negPart,
      zero_mul, mul_zero]

theorem partialTranspose_conjugate (U V : U₂) (A : M) :
    girardGourPartialTranspose (conjugate (tensor U V) A) =
      conjugate (tensor U (UnitaryGroup.map_star V)) (girardGourPartialTranspose A) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [conjugate, tensor, girardGourPartialTranspose, Matrix.mul_apply, Matrix.star_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, UnitaryGroup.map_star,
    star_mul']
  ring

theorem negativity_local (U V : U₂) {ρ : M} (hρ : ρ.IsHermitian) :
    girardGourNegativity (conjugate (tensor U V) ρ) = girardGourNegativity ρ := by
  unfold girardGourNegativity
  rw [partialTranspose_conjugate, conjugate_negPart _ (partialTranspose_hermitian hρ),
    conjugate_trace]

theorem binegativity_local (U V : U₂) {ρ : M} (hρ : ρ.IsHermitian) :
    girardGourBinegativity (conjugate (tensor U V) ρ) = girardGourBinegativity ρ := by
  have hneg : ((girardGourPartialTranspose ρ)⁻).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg _)).isHermitian
  unfold girardGourBinegativity
  dsimp only
  rw [partialTranspose_conjugate, conjugate_negPart _ (partialTranspose_hermitian hρ),
    conjugate_trace, partialTranspose_conjugate,
    conjugate_negPart _ (partialTranspose_hermitian hneg), conjugate_trace]

theorem vec_norm_sq_local (U : U₄) (ψ : Q → ℂ) :
    (∑ p, ‖((U : M) *ᵥ ψ) p‖^2) = ∑ p, ‖ψ p‖^2 := by
  have h (v : Q → ℂ) : (star v ⬝ᵥ v).re = ∑ p, ‖v p‖^2 := by
    simp [dotProduct, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  rw [← h, ← h, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, vecMul_one]

theorem conjugate_rankOne (U : U₄) (ψ : Q → ℂ) :
    conjugate U (rankOne ψ) = rankOne ((U : M) *ᵥ ψ) := by
  simp only [conjugate, rankOne, mul_vecMulVec, vecMulVec_mul, star_mulVec, Matrix.star_eq_conjTranspose]

theorem conjugate_eigenvector (U : U₄) {A : M} {ψ : Q → ℂ} {a : ℂ}
    (h : A *ᵥ ψ = a • ψ) :
    conjugate U A *ᵥ ((U : M) *ᵥ ψ) = a • ((U : M) *ᵥ ψ) := by
  rw [conjugate, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec ψ (star (U : M)),
    Unitary.coe_star_mul_self, one_mulVec, h, mulVec_smul]

def reshape (ψ : Q → ℂ) : QMat := fun i j => ψ (i,j)

theorem tensor_reshape (U V : U₂) (ψ : Q → ℂ) :
    reshape ((tensor U V : M) *ᵥ ψ) = (U : QMat) * reshape ψ * (V : QMat)ᵀ := by
  ext i j
  simp [reshape, tensor, Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem norm_det_unitary (U : U₂) : ‖(U : QMat).det‖ = 1 := by
  have h := congrArg (fun A : QMat => ‖A.det‖) (Unitary.coe_star_mul_self U)
  have hs : ‖(U : QMat).det‖^2 = 1 := by
    simpa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      norm_mul, pow_two] using h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa using hs

private theorem pure_concurrence_local (U V : U₂) (ψ : Q → ℂ) :
    girardGourPureConcurrence ((tensor U V : M) *ᵥ ψ) = girardGourPureConcurrence ψ := by
  have h (ϕ : Q → ℂ) : girardGourPureConcurrence ϕ = 2*‖(reshape ϕ).det‖ := by
    simp [girardGourPureConcurrence, reshape, Matrix.det_fin_two]
  rw [h, h, tensor_reshape, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp [norm_det_unitary]

private def roofCosts (ρ : M) : Set ℝ :=
  {s | ∃ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → Q → ℂ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, ∑ x, ‖ψ i x‖ ^ 2 = 1) ∧
    ρ = ∑ i, (w i : ℂ) • vecMulVec (ψ i) (star (ψ i)) ∧
    s = ∑ i, w i * girardGourPureConcurrence (ψ i)}

private theorem roofCosts_local_subset (U V : U₂) (ρ : M) :
    roofCosts ρ ⊆ roofCosts (conjugate (tensor U V) ρ) := by
  rintro s ⟨k, w, ψ, hw, hψ, hρ, rfl⟩
  let W := tensor U V
  refine ⟨k, w, fun i => (W : M) *ᵥ ψ i, hw, fun i => (vec_norm_sq_local W (ψ i)).trans (hψ i), ?_, ?_⟩
  · rw [hρ, conjugate, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact conjugate_rankOne W (ψ i)
  · simp only [W, pure_concurrence_local]

theorem concurrence_local (U V : U₂) (ρ : M) :
    girardGourConcurrence (conjugate (tensor U V) ρ) = girardGourConcurrence ρ := by
  have hstar : (tensor (star U) (star V) : M) = star (tensor U V : M) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [tensor, Matrix.star_apply, Matrix.kroneckerMap_apply, star_mul']
  have hcancel : conjugate (tensor (star U) (star V)) (conjugate (tensor U V) ρ) = ρ := by
    unfold conjugate
    rw [hstar, star_star, ← mul_assoc (star (tensor U V : M)) ((tensor U V : M) * ρ) (star (tensor U V : M)),
      ← mul_assoc (star (tensor U V : M)) (tensor U V : M) ρ,
      Unitary.coe_star_mul_self, one_mul, mul_assoc ρ, Unitary.coe_star_mul_self, mul_one]
  change sInf (roofCosts (conjugate (tensor U V) ρ)) = sInf (roofCosts ρ)
  congr 1
  apply Set.Subset.antisymm _ (roofCosts_local_subset U V ρ)
  have h := roofCosts_local_subset (star U) (star V) (conjugate (tensor U V) ρ)
  rwa [hcancel] at h

end GirardGour2479

