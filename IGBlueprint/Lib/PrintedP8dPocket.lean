import IGBlueprint.Lib.N27_5BankCross
import IGBlueprint.Lib.N27_5BankRay

/-!
The pocket case in the comparison of the mean along a one-sided chart. The chart lies in the
exterior domain at time `b` and has its boundary values on the trace drawn by then. The curve after
`b` does not enter it, but may cut it off from infinity before time `t`; then the mean at time `t`
is the limit from the last times at which the chart was outside. If the difference of the means
vanishes on the boundary at every time at which the chart is still in the exterior domain, it
vanishes there at time `t`.

Route. For `u < t` with the chart in `e.exterior u` the difference is harmonic in the half disk and
vanishes on the diameter. It is enough to bound it, uniformly in such `u`, near each point of the
diameter: then its odd reflection has a uniform derivative bound, and the limit in `u` (which exists
by `hbank`) vanishes on the diameter. In `extMean` the disk harmonic part has bounded data. In the
chart term the two arguments are controlled by the map from the coordinates at time `b` to those at
time `u`: it reflects across the circle to a univalent map on a disk that does not depend on `u`
(distortion theorem), and the lift of its boundary values stays between consecutive images of the
driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib

theorem pocket_persist (p : Seed) (hp : p.good) (hk : p.q < 4) {e : PlaneRay}
    (h : N27_5.GoodRay e) (hc : e.canonical) {b t : ℝ} (hbt : b < t) (hbank : e.hasBanks p t)
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1)) (hfi : InjOn f (halfDisk 1))
    (hb : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior b)
    (hout : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.outside t)
    (hlim : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y ∈ e.trace b,
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y))
    (hzero : ∀ u ∈ Icc b t, (∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u) →
      ∀ x ∈ Ioo (-1 : ℝ) 1,
        Tendsto (fun w => e.mean p u (f w - z0) - e.mean p b (f w - z0))
          (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0)) :
    ∀ x ∈ Ioo (-1 : ℝ) 1,
      Tendsto (fun w => e.mean p t (f w - z0) - e.mean p b (f w - z0))
        (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0) := by
  sorry

end IGBlueprint.PrintedIV.P8d
