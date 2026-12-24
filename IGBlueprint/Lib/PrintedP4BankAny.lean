import IGBlueprint.Lib.N30_2FinBank
import IGBlueprint.RealReadings

/-!
# From the cell charts to every chart of a bank

`K` is a closed set and `g` a field whose pullback has boundary value zero on every cell chart next to `K`. Then the
pullback of `g` has boundary value zero on every conformal half disc which lies off `K` and has its diameter on `K`,
near its centre.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex InteractingSLE
open scoped NNReal ENNReal Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_2Fin LQGMetric

namespace IGBlueprint.PrintedIV

/-- **Zero boundary value passes from the cell charts to every chart of a bank.** `O` is the set in which the small
discs of the charts must lie; only charts with centre in the half plane are asked for. -/
theorem bank_any_chart {O K : Set ℂ} (hO : IsOpen O) (hK : IsClosed K) {Gs : ℕ → ℕ → ℂ → ℂ}
    (hGs : CellMaps K Gs) {g : HField}
    (hg : ∀ c : ChartIdx, c.ok O K Gs → ratDiscCenter c.centre ∈ H →
      boundaryValue (pullAdd (hCap c.radius) (cutChart Gs c) (fun _ => 0) g : Fld (hCap c.radius))
        (Ioo (-((c.radius : ℝ) / 4)) ((c.radius : ℝ) / 4)) 0)
    {Φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn Φ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < r})
    (hi : InjOn Φ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < r}) (hd : DifferentiableOn ℂ Φ (halfDisk r))
    (hbank : ∀ t ∈ Ioo (-r) r, Φ (t : ℂ) ∈ K) (hm : MapsTo Φ (halfDisk r) (H \ K)) (h0 : Φ 0 ∈ O) :
    ∃ r' ∈ Ioc 0 r, ∀ s ∈ Ioc 0 r',
      boundaryValue (pullAdd (hCap s) Φ (fun _ => 0) g : Fld (hCap s)) (Ioo (-s) s) 0 := by
  sorry

end IGBlueprint.PrintedIV
