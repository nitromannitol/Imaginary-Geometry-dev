import IGBlueprint.Lib.N27_1OpeningLift
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.PlaneFieldChartCore

/-! Node 27.1 (board draft, igc-c2): **the plane chart through an opening is a holomorphic
injection with continuous additive term**, on any set of the upper half plane avoiding the
opening's point.

* `inv_f`, `f_injOn`: the opening map is injective away from `star o.z` (its inverse undoes it).
* `chart_conditions`: if `e.inv s` is a reciprocal disc map, then `localCoord (e.inv s) ∘ o.f` is
  holomorphic and injective on `S`, and `w ↦ windowTerm w − e.chartTerm p s (chart w)` is continuous
  on `S` when the window term is. The inputs are Lib's: `N21_3.isConformalBijection_chart`,
  `N21_3.exterior_eq`, `PlaneTurn.continuousOn_chartTerm`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ChartCond

theorem ne_star {o : Opening} (hz : 0 < o.z.im) {w : ℂ} (hw : 0 < w.im) : w ≠ star o.z := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

/-- The opening inverse undoes the opening map. -/
theorem inv_f (o : Opening) (hz : 0 < o.z.im) {w : ℂ} (hw : w ≠ star o.z) : o.inv (o.f w) = w := by
  have hP := OpeningLift.poleImage_ne_zero o hz
  have hd : w - star o.z ≠ 0 := sub_ne_zero.2 hw
  have hzz : star o.z - o.z ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have h1 : o.f w - o.poleImage = o.poleImage * (star o.z - o.z) / (w - star o.z) := by
    unfold Opening.f
    field_simp
    ring
  have h2 : o.f w * star o.z - o.poleImage * o.z =
      o.poleImage * w * (star o.z - o.z) / (w - star o.z) := by
    unfold Opening.f
    field_simp
    ring
  show (o.f w * star o.z - o.poleImage * o.z) / (o.f w - o.poleImage) = w
  rw [h1, h2]
  field_simp

theorem f_injOn (o : Opening) (hz : 0 < o.z.im) {S : Set ℂ} (hS : ∀ w ∈ S, w ≠ star o.z) :
    InjOn o.f S := by
  intro w hw w' hw' h
  calc w = o.inv (o.f w) := (inv_f o hz (hS w hw)).symm
    _ = o.inv (o.f w') := by rw [h]
    _ = w' := inv_f o hz (hS w' hw')

/-- **The chart conditions of the cap field pull.** -/
theorem chart_conditions {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (o : Opening) (hz : 0 < o.z.im) {S : Set ℂ} (haway : ∀ w ∈ S, 0 < w.im ∧ w ≠ o.z) (p : Seed)
    {N : Nest} (hwt : ContinuousOn (o.windowTerm N p.q p.b) S) :
    DifferentiableOn ℂ (localCoord (e.inv s) ∘ o.f) S ∧ InjOn (localCoord (e.inv s) ∘ o.f) S ∧
      ContinuousOn (fun w => o.windowTerm N p.q p.b w -
        e.chartTerm p s ((localCoord (e.inv s) ∘ o.f) w)) S := by
  have hF := N21_3.isConformalBijection_chart hf
  have hns : ∀ w ∈ S, w ≠ star o.z := fun w hw => ne_star hz (haway w hw).1
  have hmapf : MapsTo o.f S (N21_3.puncDisc : Set ℂ) := fun w hw =>
    OpeningLift.f_mem_puncDisc o hz (haway w hw).1 (haway w hw).2
  have hfd : DifferentiableOn ℂ o.f S := fun w hw =>
    (OpeningLift.hasDerivAt_f o (hns w hw)).differentiableAt.differentiableWithinAt
  have hcd : DifferentiableOn ℂ (N21_3.chart (e.inv s)) (N21_3.puncDisc : Set ℂ) := hF.1
  have hd : DifferentiableOn ℂ (localCoord (e.inv s) ∘ o.f) S := hcd.comp hfd hmapf
  have hmapx : MapsTo (localCoord (e.inv s) ∘ o.f) S (e.exterior s) := fun w hw => by
    rw [← N21_3.exterior_eq hf]
    exact ⟨o.f w, hmapf hw, rfl⟩
  have hinj : InjOn (N21_3.chart (e.inv s) ∘ o.f) S := hF.2.injOn.comp (f_injOn o hz hns) hmapf
  exact ⟨hd, hinj, hwt.sub ((PlaneTurn.continuousOn_chartTerm hf p).comp hd.continuousOn hmapx)⟩

end ChartCond

end IGBlueprint.Lib.N27_1
