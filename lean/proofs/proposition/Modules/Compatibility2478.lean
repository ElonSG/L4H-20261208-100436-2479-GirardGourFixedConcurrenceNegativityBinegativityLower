import Target

open Matrix

/-- The boundary value of negativity in Eq. (5), indexed by concurrence. -/
noncomputable def girardGourNuAtConcurrence (c : ℝ) : ℝ :=
  Real.sqrt ((1 - c) ^ 2 + c ^ 2) - (1 - c)

/-- The binegativity boundary in Eq. (7), indexed by concurrence. -/
noncomputable def girardGourFixedConcurrenceBound (c : ℝ) : ℝ :=
  girardGourNuAtConcurrence c / 2 * (1 + c / Real.sqrt ((1 - c) ^ 2 + c ^ 2))

/-- The family in Eq. (6), mixing the Bell state with the basis state at `(1, 0)`. -/
noncomputable def girardGourSigma (c : ℝ) : GirardGourTwoQubitMatrix :=
  let bell : Fin 2 × Fin 2 → ℂ := fun (i, j) =>
    if i = j then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
  let ket10 : Fin 2 × Fin 2 → ℂ := fun x => if x = (1, 0) then 1 else 0
  (c : ℂ) • vecMulVec bell (star bell) +
    ((1 - c : ℝ) : ℂ) • vecMulVec ket10 (star ket10)

