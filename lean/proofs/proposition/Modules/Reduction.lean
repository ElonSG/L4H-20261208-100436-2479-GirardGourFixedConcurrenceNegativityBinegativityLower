import Schmidt

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators
namespace GirardGour2479

private abbrev Q := GirardGourQubitPair
private abbrev M := GirardGourTwoQubitMatrix
private abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ

/-- The squared form of the published lower bound on negativity (Eq. (5)). -/
def FeasiblePairBound : Prop :=
  ∀ ρ : M, girardGourIsDensity ρ → 0 < girardGourNegativity ρ →
    (girardGourConcurrence ρ + girardGourNegativity ρ)^2 ≤
      2*girardGourNegativity ρ*(girardGourNegativity ρ+1)

theorem frozen_of_feasible_pair_bound (hfeasible : FeasiblePairBound) :
    ∀ ρ : M, girardGourIsDensity ρ → 0 < girardGourNegativity ρ →
      lower (girardGourNegativity ρ) (girardGourConcurrence ρ) ≤ girardGourBinegativity ρ := by
  intro ρ hρ hn
  obtain ⟨ψ, hψ, heig, hpart⟩ := partialTranspose_negative_rank_one hρ.1 hn
  have hcast : (-girardGourNegativity ρ : ℂ)/2 =
      ((-girardGourNegativity ρ/2 : ℝ) : ℂ) := by
    simp [Complex.ofReal_div]
  have hdet := negative_eigenvector_entangled hρ.1 hψ
    (show -girardGourNegativity ρ/2 < 0 by linarith)
    (by rw [← hcast, neg_div]; exact heig)
  obtain ⟨U, V, u, v, hu, hv, hunit, hSchmidt⟩ := odd_schmidt hψ hdet
  let V' := UnitaryGroup.map_star V
  let τ := conjugate (tensor U V') ρ
  have hV : UnitaryGroup.map_star V' = V := by
    apply Subtype.ext
    ext i j
    simp [V', UnitaryGroup.map_star]
  have hpt : girardGourPartialTranspose τ = conjugate (tensor U V) (girardGourPartialTranspose ρ) := by
    dsimp only [τ]
    rw [partialTranspose_conjugate, hV]
  have hτ := conjugate_density (tensor U V') hρ
  have hN : girardGourNegativity τ = girardGourNegativity ρ := negativity_local U V' hρ.1.isHermitian
  have hB : girardGourBinegativity τ = girardGourBinegativity ρ := binegativity_local U V' hρ.1.isHermitian
  have hC : girardGourConcurrence τ = girardGourConcurrence ρ := concurrence_local U V' ρ
  have hnτ : 0 < girardGourNegativity τ := hN ▸ hn
  have heigτ : girardGourPartialTranspose τ *ᵥ oddVector u v =
      (-girardGourNegativity τ / 2 : ℂ) • oddVector u v := by
    rw [hpt, hN, ← hSchmidt, neg_div]
    exact conjugate_eigenvector (tensor U V) heig
  have hpartτ : (girardGourPartialTranspose τ)⁻ =
      (girardGourNegativity τ/2) • rankOne (oddVector u v) := by
    rw [hpt, conjugate_negPart _ (partialTranspose_hermitian hρ.1.isHermitian),
      hpart, hN, ← hSchmidt, ← conjugate_rankOne, conjugate, conjugate, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have h := frozen_lower_of_odd_schmidt hτ hnτ (hfeasible τ hτ hnτ) hu hv hunit heigτ hpartτ
  change lower (girardGourNegativity ρ) (girardGourConcurrence ρ) ≤ girardGourBinegativity ρ
  rw [hN, hC, hB] at h
  exact h

end GirardGour2479

