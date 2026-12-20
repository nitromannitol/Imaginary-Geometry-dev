import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N3_2

/-- Algebra of Zhan's single-coordinate two-time martingale calculation
(4.26, 4.31–4.35). Here the diffusion coefficients are divided by √κ;
`l` is the original one-coordinate drift, `g` the intermediate drift
coefficient, `u=A₂/A₁`, `t=A₁/E₀`, and `p,q=A₁/E_{j,j},A₁/E_{j,k}`.
The seed gap is `s`, and `sch` is the Schwarzian correction. -/
theorem intermediate_density_drift_zero {k ρ l g u t p q s sch : ℝ} (hk : k≠0) (hs : s≠0) :
    let A := (3-k/2)*(u-2*t)
    let B := g*(p-q)
    let δ := -ρ*(k-4-ρ)/(4*k)
    let Λ := (8-3*k)*(6-k)/(2*k)
    let rDrift := ρ*(k-4-ρ)/(2*k*s^2)
    let dDrift := δ*(-2*(p-q)^2+2/s^2)
    let vDrift := B*l/k-B*A/k-ρ*(k-4-ρ)/(2*k)*(p-q)^2
    let nDrift := A*l/k+Λ*sch
    let fDrift := -Λ*sch
    rDrift+dDrift+vDrift+nDrift+fDrift+(-l*B-l*A+B*A)/k=0 := by
  dsimp
  field_simp [hk,hs]
  ring

/-- The quotient's diffusion (4.39) is the actual intermediate correction
in the two-hull chart plus the negative original one-coordinate drift. -/
theorem intermediate_density_diffusion {k l g u t p q : ℝ} (hk : k≠0) :
    -l/k+g*(p-q)/k+(3-k/2)*(u-2*t)/k =
      ((3-k/2)*(u-2*t)+g*(p-q)-l)/k := by
  field_simp [hk]
  ring

end IGBlueprint.Lib.N3_2
