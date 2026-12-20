import IGBlueprint.Lib.N4_1CircleTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The vanishing of the contour integral on every initial time
interval forces the two speeds to agree almost everywhere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N4_1

theorem clock_ae {O : Set ℂ} {a b r : ℝ} {c : ℂ}
    (ho : IsOpen O) (hsub : closedBall c r ⊆ O) (hab : a ≤ b)
    (w : ℝ → ℂ) (f : ℝ → ℂ → ℂ) (s t : ℝ → ℂ)
    (hw : ∀ u ∈ Ioo a b, w u ∈ ball c r)
    (hf : ∀ u ∈ Ioo a b, DifferentiableOn ℂ (f u) O)
    (hi : ∀ u ∈ Ioo a b, InjOn (f u) O)
    (ha : ∀ u ∈ Ioo a b, deriv (f u) (w u) ≠ 0) :
    let R := fun u => ∮ z in C(c,r),
      (2*s u/(f u z - f u (w u)) - 2*t u*deriv (f u) z/(z-w u))
    IntervalIntegrable R volume a b →
    (∀ x ∈ Ioo a b, (∫ u in a..x, R u) = 0) →
    ∀ᵐ u : ℝ, u ∈ Ioo a b → s u = deriv (f u) (w u) ^ 2 * t u := by
  intro R hint hzero
  filter_upwards [hint.ae_hasDerivAt_integral] with u hu hum
  rw [uIcc_of_le hab] at hu
  have hD := hu (Ioo_subset_Icc_self hum) a (left_mem_Icc.mpr hab)
  have hEq : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 u] (fun x => ∫ v in a..x, R v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hum] with x hx
    exact (hzero x hx).symm
  exact clock_fixed_circle ho hsub (hw u hum) (hf u hum) (hi u hum) (ha u hum)
    (s u) (t u) ((hD.congr_of_eventuallyEq hEq).unique (hasDerivAt_const u (0 : ℂ)))

end IGBlueprint.Lib.N4_1
