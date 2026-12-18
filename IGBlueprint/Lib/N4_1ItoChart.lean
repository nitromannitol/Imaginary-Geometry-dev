import IGBlueprint.Lib.N4_1ItoDensity
import IGBlueprint.Lib.N4_1ItoTaylor

/-! Deterministic inputs on one stopped sample of a moving chart.
D and H are the sampled first and half-second space derivatives.
The velocity R is read at the first time and the spatial point at
the second time. The time gauge L integrates all absolute densities. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

structure ChartPathData (M Q G D H : ℝ≥0 → ℝ) (K C : ℝ) where
  X : ℝ≥0 → ℝ
  B : ℝ≥0 → ℝ
  A : ℝ≥0 → ℝ
  J : ℝ≥0 → ℝ
  L : ℝ≥0 → ℝ
  R : ℝ≥0 × ℝ≥0 → ℝ
  ρ : ℝ → ℝ
  b : ℝ → ℝ
  a : ℝ → ℝ
  f : ℝ≥0 → ℝ → ℝ
  d : ℝ≥0 → ℝ → ℝ
  h : ℝ≥0 → ℝ → ℝ
  j : ℝ≥0 → ℝ → ℝ
  driver : ∀ u, X u = M u + B u
  bracket : ∀ u, Q u = M u ^ 2 - A u
  value : ∀ u, G u = f u (X u) - J u
  first : ∀ u, D u = d u (X u)
  second : ∀ u, H u = h u (X u)
  density : ChartDensities A B J L D H R (fun u v => f u (X v)) ρ b a
  gradient : ∀ u v, u ≤ v → ∀ z ∈ uIcc (X u) (X v), HasDerivAt (f u) (d u z) z
  hessian : ∀ u v, u ≤ v → ∀ z ∈ uIcc (X u) (X v), HasDerivAt (d u) (2*h u z) z
  third : ∀ u v, u ≤ v → ∀ z ∈ uIcc (X u) (X v), HasDerivAt (h u) (j u z) z
  bound : ∀ u v, u ≤ v → ∀ z ∈ uIcc (X u) (X v), |j u z| ≤ C
  total : ∀ u v, u ≤ v → L v - L u ≤ K
  Xbound : ∀ t, |X t| ≤ K
  Bbound : ∀ t, |B t| ≤ K
  Rbound : ∀ p, |R p| ≤ K
  Xcont : UniformContinuous X
  Bcont : UniformContinuous B
  Rcont : UniformContinuous R
  Mcont : UniformContinuous M
  Dcont : UniformContinuous D
  Hcont : UniformContinuous H

theorem ChartPathData.spatial {M Q G D H : ℝ≥0 → ℝ} {K C : ℝ}
    (p : ChartPathData M Q G D H K C) (hc : 0 ≤ C) {u v} (huv : u ≤ v) :
    |p.f u (p.X v) - p.f u (p.X u) - D u*(p.X v-p.X u) - H u*(p.X v-p.X u)^2| ≤
      2*C*|p.X v-p.X u|^3 := by
  rw [p.first,p.second]
  exact spatial_remainder (p.gradient u v huv) (p.hessian u v huv)
    (p.third u v huv) (p.bound u v huv) hc

end IGBlueprint.Lib.N4_1
