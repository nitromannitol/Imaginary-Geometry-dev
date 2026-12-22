import IGBlueprint.Lib.N29_1OpeningMeanBase

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N29_1

/-- The actual reciprocal lifted opening has zero calibration at an
unforced anchor, for the exact regular seed field. -/
theorem unforced_lifted_calibration {p : Seed} (hp : p.good) {e : PlaneRay} {s : ℝ}
    (hX : e.X s∈Icc 0 fullTurn) {o : Opening} (ha : o.a=e.lifted p.ρ s)
    (hv : o.valid) (hu : o.unforced) : o.calibration p.q p.b p.C=0 := by
  have ho : o=PlaneTurn.before (-e.U s) (-(e.U s+e.X s)) p.ρ o.z o.R o.x := by
    cases o
    simp [PlaneTurn.before,PlaneRay.lifted,PlaneRay.V] at ha ⊢
    exact ha
  have hmem : o.x∈o.interval := by
    obtain ⟨hI,hδ,-⟩ := BankTest.bump_spec hv
    rw [hI]
    exact ⟨by linarith [hδ.1],by linarith [hδ.1]⟩
  have h := opening_real_mean_eq hp (e.U s) (e.X s) hX o.z o.R o.x
    (ho ▸ hv) (ho ▸ hu) (by simpa only [←ho] using hmem)
  rw [←ho] at h
  unfold Opening.calibration
  linarith

end IGBlueprint.Lib.N25_6
