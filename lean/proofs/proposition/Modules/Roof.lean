import Target
import Scalar

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators
namespace GirardGour2479

private abbrev Q := GirardGourQubitPair
private abbrev M := GirardGourTwoQubitMatrix

private theorem real_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖^2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, mul_neg]

private theorem real_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖^2 := by
  rw [mul_comm, real_mul_star_self]

private theorem exists_ensemble {ρ : M} (hρ : ρ.PosSemidef) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → Q → ℂ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, ∑ x, ‖ψ i x‖^2 = 1) ∧
      ρ = ∑ i, (w i : ℂ) • vecMulVec (ψ i) (star (ψ i)) := by
  classical
  let U : Matrix.unitaryGroup Q ℂ := hρ.isHermitian.eigenvectorUnitary
  let e := (Fintype.equivFin Q).symm
  let w := fun i => hρ.isHermitian.eigenvalues (e i)
  let ψ := fun i x => (U : M) x (e i)
  refine ⟨Fintype.card Q, w, ψ, ?_, ?_, ?_⟩
  · intro i
    exact (hρ.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hρ) (e i)
  · intro i
    have he := congrArg (fun A : M => (A (e i) (e i)).re) (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      real_star_mul_self, Matrix.one_apply_eq, Complex.one_re, ψ] using he
  · rw [hρ.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext x y
    change ((U : M) * diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) * star (U : M)) x y = _
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Pi.star_apply, Matrix.star_apply, w, ψ]
    rw [e.sum_comp (fun i => (hρ.isHermitian.eigenvalues i : ℂ) * ((U : M) x i * star ((U : M) y i)))]
    apply Finset.sum_congr rfl
    intro i hi
    ring

private theorem roof_cost_ge {ρ : M} {k : ℕ} {w : Fin k → ℝ} {ψ : Fin k → Q → ℂ}
    (hw : ∀ i, 0 ≤ w i)
    (hρ : ρ = ∑ i, (w i : ℂ) • vecMulVec (ψ i) (star (ψ i))) :
    2*‖ρ (0,0) (1,1)‖ - 2*√((ρ (0,1) (0,1)).re*(ρ (1,0) (1,0)).re) ≤
      ∑ i, w i * girardGourPureConcurrence (ψ i) := by
  have entry (x y : Q) : ρ x y = ∑ i, (w i : ℂ) * (ψ i x * star (ψ i y)) := by
    have hentry := congrArg (fun A : M => A x y) hρ
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply] using hentry
  have diag_re (x : Q) : (ρ x x).re = ∑ i, w i * ‖ψ i x‖^2 := by
    rw [entry]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, real_mul_star_self]
  have cross_norm : ‖ρ (0,0) (1,1)‖ ≤ ∑ i, w i * (‖ψ i (0,0)‖ * ‖ψ i (1,1)‖) := by
    rw [entry]
    simpa [norm_mul, Complex.norm_real, abs_of_nonneg (hw _)] using
      norm_sum_le Finset.univ (fun i : Fin k => (w i : ℂ) * (ψ i (0,0) * star (ψ i (1,1))))
  let f (i : Fin k) := w i * ‖ψ i (0,1)‖^2
  let g (i : Fin k) := w i * ‖ψ i (1,0)‖^2
  have cs := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (f := f) (g := g) (fun i => mul_nonneg (hw i) (sq_nonneg _)) (fun i => mul_nonneg (hw i) (sq_nonneg _))
  have cs_lhs (i : Fin k) : √(f i) * √(g i) = w i * (‖ψ i (0,1)‖ * ‖ψ i (1,0)‖) := by
    unfold f g
    rw [Real.sqrt_mul (hw i), Real.sqrt_mul (hw i), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]
  simp_rw [cs_lhs] at cs
  have hb : 0 ≤ (ρ (0,1) (0,1)).re := by
    rw [diag_re]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have odd_norm : (∑ i, w i * (‖ψ i (0,1)‖ * ‖ψ i (1,0)‖)) ≤
      √((ρ (0,1) (0,1)).re*(ρ (1,0) (1,0)).re) := by
    rw [Real.sqrt_mul hb, diag_re, diag_re]
    exact cs
  have each (i : Fin k) :
      w i * (‖ψ i (0,0)‖ * ‖ψ i (1,1)‖ - ‖ψ i (0,1)‖ * ‖ψ i (1,0)‖) ≤
        w i * (girardGourPureConcurrence (ψ i) / 2) := by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    unfold girardGourPureConcurrence
    rw [mul_comm (2 : ℝ), mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    simpa only [norm_mul] using
      norm_sub_norm_le (ψ i (0,0) * ψ i (1,1)) (ψ i (0,1) * ψ i (1,0))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp_rw [mul_sub, ← mul_div_assoc] at hs
  rw [← Finset.sum_div] at hs
  rw [Finset.sum_sub_distrib] at hs
  linarith

theorem concurrence_lower_entry {ρ : M} (hρ : ρ.PosSemidef) :
    2*‖ρ (0,0) (1,1)‖ - 2*√((ρ (0,1) (0,1)).re*(ρ (1,0) (1,0)).re) ≤
      girardGourConcurrence ρ := by
  unfold girardGourConcurrence
  apply le_csInf
  · obtain ⟨k, w, ψ, hw, hψ, hr⟩ := exists_ensemble hρ
    exact ⟨_, k, w, ψ, hw, hψ, hr, rfl⟩
  · rintro s ⟨k, w, ψ, hw, _, hr, rfl⟩
    exact roof_cost_ge hw hr

private theorem trace_weights {ρ : M} {k : ℕ} {w : Fin k → ℝ} {ψ : Fin k → Q → ℂ}
    (hψ : ∀ i, ∑ x, ‖ψ i x‖^2 = 1)
    (hr : ρ = ∑ i, (w i : ℂ) • vecMulVec (ψ i) (star (ψ i))) :
    ρ.trace.re = ∑ i, w i := by
  have h := congrArg (fun A : M => A.trace.re) hr
  simp only [Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Matrix.trace_vecMulVec, dotProduct, Complex.re_sum]
  simp only [Pi.star_apply, real_mul_star_self, hψ, mul_one]

private theorem pure_concurrence_le_one {ψ : Q → ℂ}
    (hψ : ∑ x, ‖ψ x‖^2 = 1) : girardGourPureConcurrence ψ ≤ 1 := by
  unfold girardGourPureConcurrence
  have ht := norm_sub_le (ψ (0,0)*ψ (1,1)) (ψ (0,1)*ψ (1,0))
  simp only [norm_mul] at ht
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hψ
  nlinarith only [hψ, ht, sq_nonneg (‖ψ (0,0)‖-‖ψ (1,1)‖),
    sq_nonneg (‖ψ (0,1)‖-‖ψ (1,0)‖)]

theorem concurrence_le_ensemble {ρ : M} {k : ℕ} {w : Fin k → ℝ} {ψ : Fin k → Q → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hψ : ∀ i, ∑ x, ‖ψ i x‖^2 = 1)
    (hr : ρ = ∑ i, (w i : ℂ) • vecMulVec (ψ i) (star (ψ i))) :
    girardGourConcurrence ρ ≤ ∑ i, w i * girardGourPureConcurrence (ψ i) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro s ⟨k, w, ψ, hw, _, _, rfl⟩
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (mul_nonneg (by norm_num) (norm_nonneg _))
  · exact ⟨k, w, ψ, hw, hψ, hr, rfl⟩
theorem concurrence_le_one {ρ : M} (hρ : girardGourIsDensity ρ) :
    girardGourConcurrence ρ ≤ 1 := by
  obtain ⟨k, w, ψ, hw, hψ, hr⟩ := exists_ensemble hρ.1
  have ht := trace_weights hψ hr
  rw [hρ.2, Complex.one_re] at ht
  have hle : (∑ i, w i * girardGourPureConcurrence (ψ i)) ≤ ∑ i, w i := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pure_concurrence_le_one (hψ i)) (hw i)
  exact (concurrence_le_ensemble hw hψ hr).trans (hle.trans_eq ht.symm)

theorem density_trace_budget {ρ : M} (hρ : girardGourIsDensity ρ) :
    (ρ (0,1) (0,1)).re + (ρ (1,0) (1,0)).re + 2*‖ρ (0,0) (1,1)‖ ≤ 1 := by
  obtain ⟨k, w, ψ, hw, _, hr⟩ := exists_ensemble hρ.1
  have entry (x y : Q) : ρ x y = ∑ i, (w i : ℂ) * (ψ i x * star (ψ i y)) := by
    have hentry := congrArg (fun A : M => A x y) hr
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply] using hentry
  have diag_re (x : Q) : (ρ x x).re = ∑ i, w i * ‖ψ i x‖^2 := by
    rw [entry, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, real_mul_star_self]
  have hn : ‖ρ (0,0) (1,1)‖ ≤ ∑ i, w i * (‖ψ i (0,0)‖ * ‖ψ i (1,1)‖) := by
    rw [entry]
    simpa [norm_mul, Complex.norm_real, abs_of_nonneg (hw _)] using
      norm_sum_le Finset.univ (fun i : Fin k => (w i : ℂ) * (ψ i (0,0) * star (ψ i (1,1))))
  have hsum : 2 * (∑ i, w i * (‖ψ i (0,0)‖ * ‖ψ i (1,1)‖)) ≤
      (ρ (0,0) (0,0)).re + (ρ (1,1) (1,1)).re := by
    rw [diag_re, diag_re, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (hw i) (sq_nonneg (‖ψ i (0,0)‖ - ‖ψ i (1,1)‖))]
  have ht := congrArg Complex.re hρ.2
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.add_re, Complex.one_re] at ht
  linarith

end GirardGour2479

