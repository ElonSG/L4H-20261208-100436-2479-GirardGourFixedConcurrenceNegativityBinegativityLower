import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace GirardGour2479

def denominator (n c : ℝ) : ℝ := (c + n)^2 + 2*c*(1-c)

noncomputable def lower (n c : ℝ) : ℝ := n * ((c + n)*(n + 1)) / denominator n c

theorem denominator_pos {n c : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    0 < denominator n c := by
  have hp : 0 < c + n := by linarith
  have hq : 0 ≤ 2*c*(1-c) := by positivity
  unfold denominator
  positivity

/-- Girard–Gour's lower envelope falls with concurrence over the feasible range. -/
theorem lower_antitone {n x c : ℝ}
    (hn : 0 < n) (hx : 0 ≤ x) (hxc : x ≤ c) (hc : c ≤ 1)
    (hfeasible : (c+n)^2 ≤ 2*n*(n+1)) :
    lower n c ≤ lower n x := by
  have hc₀ : 0 ≤ c := hx.trans hxc
  have hd₁ := denominator_pos hn hc₀ hc
  have hd₂ := denominator_pos hn hx (hxc.trans hc)
  have hprod : (c+n)*(x+n) ≤ (c+n)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hgap : 0 ≤ (c-x)*(2*n*(n+1)-(c+n)*(x+n)) :=
    mul_nonneg (sub_nonneg.mpr hxc) (sub_nonneg.mpr (hprod.trans hfeasible))
  unfold lower
  apply (div_le_div_iff₀ hd₁ hd₂).mpr
  have hscale := mul_nonneg (show 0 ≤ n*(n+1) by positivity) hgap
  unfold denominator
  nlinarith only [hscale]

/-- Bound and exact slack from the odd-block determinant and the trace budget. -/
theorem lower_gap {n x s w : ℝ} (hw : 2*x*w = x^2+n^2+2*n*s) :
    denominator n x * (s+n+w) - 2*(s+n)*(x+n)*(n+1) =
      (x^2-n^2)*(1-s-w) := by
  unfold denominator
  linear_combination (n+1) * hw

theorem lower_at_block {n x s w : ℝ}
    (hn : 0 < n) (hnx : n ≤ x) (hx : x ≤ 1) (hs : 0 ≤ s)
    (hw : 2*x*w = x^2+n^2+2*n*s) (htrace : s+w ≤ 1) :
    lower n x ≤ n*(s+n+w)/(2*(s+n)) := by
  have hd := denominator_pos hn (hn.le.trans hnx) hx
  have hs' : 0 < 2*(s+n) := by positivity
  have hsq : n^2 ≤ x^2 := by
    exact (sq_le_sq₀ hn.le (hn.le.trans hnx)).mpr hnx
  have hgap : 0 ≤ (x^2-n^2)*(1-s-w) :=
    mul_nonneg (sub_nonneg.mpr hsq) (by linarith)
  have hscale := mul_nonneg hn.le hgap
  unfold lower
  apply (div_le_div_iff₀ hd hs').mpr
  linear_combination -n * lower_gap hw + hscale

/-- Extract the full scalar certificate from the eigenvector in its Schmidt basis. -/
theorem odd_block_data {n b e z u v : ℝ}
    (hn : 0 < n) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hu : 0 < u) (hv : 0 < v) (huv : u^2+v^2 = 1)
    (h1 : z*v = (b+n/2)*u) (h2 : z*u = (e+n/2)*v) :
    let s := b+e
    let w := 2*z
    let x := w-2*√(b*e)
    w = 2*u*v*(s+n) ∧ n ≤ x ∧ 2*x*w = x^2+n^2+2*n*s := by
  dsimp only
  have hz : 0 < z :=
    pos_of_mul_pos_left (h1.symm ▸ (show 0 < (b+n/2)*u by positivity)) hv.le
  have hw : 2*z = 2*u*v*(b+e+n) := by
    linear_combination 2*v*h1 + 2*u*h2 - 2*z*huv
  have hprod : z^2 = (b+n/2)*(e+n/2) := by
    have hm := congrArg₂ (· * ·) h1 h2
    apply mul_right_cancel₀ (show u*v ≠ 0 by positivity)
    linear_combination hm
  have hwle : 2*z ≤ b+e+n := by
    rw [hw]
    apply mul_le_of_le_one_left (by positivity)
    nlinarith only [sq_nonneg (u-v), huv]
  have hsq : (2*√(b*e))^2 = 4*b*e := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hb he)]
    ring
  have hz₁ : n ≤ 2*z := by
    apply (sq_le_sq₀ hn.le (by positivity)).mp
    nlinarith only [hprod, mul_nonneg hb he, mul_nonneg hb hn.le, mul_nonneg he hn.le]
  have ht : 2*√(b*e) ≤ 2*z-n := by
    apply (sq_le_sq₀ (by positivity) (by linarith)).mp
    nlinarith only [hsq, hprod, mul_nonneg hn.le (sub_nonneg.mpr hwle)]
  refine ⟨hw, by linarith, ?_⟩
  linear_combination 4*hprod - hsq

/-- The frozen inequality given the spectral and convex-roof inputs in a Schmidt basis. -/
theorem lower_from_odd_block {n c b e z u v binegativity : ℝ}
    (hn : 0 < n) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hu : 0 < u) (hv : 0 < v) (huv : u^2+v^2 = 1)
    (h1 : z*v = (b+n/2)*u) (h2 : z*u = (e+n/2)*v)
    (htrace : b+e+2*z ≤ 1) (hroof : 2*z-2*√(b*e) ≤ c)
    (hc : c ≤ 1) (hfeasible : (c+n)^2 ≤ 2*n*(n+1))
    (hbineg : binegativity = n/2*(1+2*u*v)) :
    lower n c ≤ binegativity := by
  obtain ⟨hw, hnx, hdet⟩ := odd_block_data hn hb he hu hv huv h1 h2
  have hm := lower_antitone hn (hn.le.trans hnx) hroof hc hfeasible
  have hblock := lower_at_block hn hnx (hroof.trans hc) (add_nonneg hb he) hdet htrace
  refine hm.trans (hblock.trans_eq ?_)
  rw [hbineg, hw]
  apply (div_eq_iff (show 2*(b+e+n) ≠ 0 by positivity)).mpr
  ring

end GirardGour2479

