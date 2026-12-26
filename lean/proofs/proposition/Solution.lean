-- trureturing-ref: 47c93c71386f1c9ca80eb22dd7dc9c7fb3576889
import Target
import Reduction
import ConvexRoof

open GirardGour2479

theorem wishpool_solution : wishpool_target_prop := by
  apply frozen_of_feasible_pair_bound
  intro ρ hρ hn
  let n := girardGourNegativity ρ
  let c := girardGourConcurrence ρ
  have hcurve : c ≤ Real.sqrt (2*n*(n+1))-n := by
    exact (BinegativityStudy.concurrence_le_negativity_curve ρ hρ).trans (min_le_right _ _)
  have hcle : c+n ≤ Real.sqrt (2*n*(n+1)) := by linarith
  have hn' : 0 < n := hn
  have hcn : 0 ≤ c+n := by linarith [BinegativityStudy.concurrence_nonneg ρ]
  have hnon : 0 ≤ 2*n*(n+1) := by positivity
  calc
    (c+n)^2 ≤ (Real.sqrt (2*n*(n+1)))^2 :=
      (sq_le_sq₀ hcn (Real.sqrt_nonneg _)).mpr hcle
    _ = 2*n*(n+1) := Real.sq_sqrt hnon
