import Roof
import Spectral

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators
namespace GirardGour2479

private abbrev Q := GirardGourQubitPair
private abbrev M := GirardGourTwoQubitMatrix

noncomputable def oddVector (u v : ℝ) (p : Q) : ℂ :=
  if p = (0,1) then (u : ℂ) else if p = (1,0) then -(v : ℂ) else 0

private noncomputable def evenVector (u v : ℝ) (p : Q) : ℂ :=
  if p = (0,0) then (u : ℂ) else if p = (1,1) then (v : ℂ) else 0

private def basisVector (a : Q) (p : Q) : ℂ :=
  if p = a then 1 else 0

noncomputable def rankOne (v : Q → ℂ) : M := vecMulVec v (star v)

theorem scaled_rankOne_nonneg {a : ℝ} (ha : 0 ≤ a) (v : Q → ℂ) :
    0 ≤ a • rankOne v := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul ha

private theorem negPart_partialTranspose_oddVector {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (girardGourPartialTranspose (rankOne (oddVector u v)))⁻ =
      (u*v/2) • rankOne (evenVector 1 1) := by
  let neg := (u*v/2) • rankOne (evenVector 1 1)
  let pos := u^2 • rankOne (basisVector (0,1)) + v^2 • rankOne (basisVector (1,0)) +
    (u*v/2) • rankOne (evenVector 1 (-1))
  have hn : 0 ≤ u*v/2 := by positivity
  have hdecomp : girardGourPartialTranspose (rankOne (oddVector u v)) = pos - neg := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [pos, neg, oddVector, evenVector, basisVector, rankOne, Matrix.vecMulVec_apply,
        girardGourPartialTranspose, Complex.real_smul, Pi.star_apply] <;> ring
  have horth : pos * neg = 0 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [pos, neg, evenVector, basisVector, rankOne, Matrix.vecMulVec_apply,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul, Pi.star_apply]
  exact (CFC.posPart_negPart_unique hdecomp horth
    (add_nonneg (add_nonneg (scaled_rankOne_nonneg (sq_nonneg u) _)
      (scaled_rankOne_nonneg (sq_nonneg v) _)) (scaled_rankOne_nonneg hn _))
    (scaled_rankOne_nonneg hn _)).2

private theorem partialTranspose_smul (ρ : M) (r : ℝ) :
    girardGourPartialTranspose (r • ρ) = r • girardGourPartialTranspose ρ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rfl

theorem binegativity_of_odd_negativePart {ρ : M} {n u v : ℝ}
    (hn : 0 ≤ n) (hu : 0 ≤ u) (hv : 0 ≤ v) (hunit : u^2+v^2 = 1)
    (hpart : (girardGourPartialTranspose ρ)⁻ = (n/2) • rankOne (oddVector u v)) :
    girardGourBinegativity ρ = n/2*(1+2*u*v) := by
  have htrOdd : (rankOne (oddVector u v)).trace.re = 1 := by
    simp [rankOne, Matrix.trace_vecMulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      oddVector, Complex.mul_re, pow_two] at hunit ⊢
    exact hunit
  have htrEven : (rankOne (evenVector 1 1)).trace.re = 2 := by
    norm_num [rankOne, Matrix.trace_vecMulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      evenVector]
  have htr (r : ℝ) (A : M) : (r • A).trace.re = r*A.trace.re := by
    simp [Matrix.trace_smul, Complex.real_smul, Complex.mul_re]
  unfold girardGourBinegativity
  dsimp only
  rw [hpart, partialTranspose_smul, CFC.negPart_smul_of_nonneg (by positivity),
    negPart_partialTranspose_oddVector hu hv, htr, htr, htr, htrOdd, htrEven]
  ring

/-- The frozen inequality, given an odd Schmidt form and the published feasible-pair constraint. -/
theorem frozen_lower_of_odd_schmidt {ρ : M} (hρ : girardGourIsDensity ρ)
    (hn : 0 < girardGourNegativity ρ)
    (hfeasible : (girardGourConcurrence ρ + girardGourNegativity ρ)^2 ≤
      2*girardGourNegativity ρ*(girardGourNegativity ρ+1))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hunit : u^2+v^2 = 1)
    (heig : girardGourPartialTranspose ρ *ᵥ oddVector u v =
      (-girardGourNegativity ρ / 2 : ℂ) • oddVector u v)
    (hpart : (girardGourPartialTranspose ρ)⁻ =
      (girardGourNegativity ρ/2) • rankOne (oddVector u v)) :
    lower (girardGourNegativity ρ) (girardGourConcurrence ρ) ≤
      girardGourBinegativity ρ := by
  let n := girardGourNegativity ρ
  let b := (ρ (0,1) (0,1)).re
  let e := (ρ (1,0) (1,0)).re
  let z := (ρ (0,0) (1,1)).re
  have hb : 0 ≤ b := (Complex.nonneg_iff.mp hρ.1.diag_nonneg).1
  have he : 0 ≤ e := (Complex.nonneg_iff.mp hρ.1.diag_nonneg).1
  have hconj : (ρ (1,1) (0,0)).re = z := by
    have h := congrArg Complex.re (congrFun (congrFun hρ.1.isHermitian.eq (0,0)) (1,1))
    simpa [z, Matrix.conjTranspose_apply] using h
  have hcalc (i : Q) := congrArg (fun y : Q → ℂ => (y i).re) heig
  have h1 : z*v = (b+n/2)*u := by
    have h := hcalc (0,1)
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, oddVector,
      girardGourPartialTranspose, Pi.smul_apply, smul_eq_mul, Complex.mul_re] at h
    change (ρ (0,0) (1,1)).re * v = ((ρ (0,1) (0,1)).re + girardGourNegativity ρ/2)*u
    linarith
  have h2 : z*u = (e+n/2)*v := by
    have h := hcalc (1,0)
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, oddVector,
      girardGourPartialTranspose, Pi.smul_apply, smul_eq_mul, Complex.mul_re] at h
    rw [hconj] at h
    change z*u = ((ρ (1,0) (1,0)).re + girardGourNegativity ρ/2)*v
    linarith
  have hle := Complex.re_le_norm (ρ (0,0) (1,1))
  have htrace : b+e+2*z ≤ 1 := by
    unfold b e z
    linarith [density_trace_budget hρ]
  have hroof : 2*z-2*√(b*e) ≤ girardGourConcurrence ρ := by
    unfold b e z
    linarith [concurrence_lower_entry hρ.1]
  exact lower_from_odd_block hn hb he hu hv hunit h1 h2 htrace hroof
    (concurrence_le_one hρ) hfeasible (binegativity_of_odd_negativePart hn.le hu.le hv.le hunit hpart)

end GirardGour2479

