import IGBlueprint.Lib.N24_1FinPlane

/-!
# Node 24.1

The local graphs at an opening, for the disk kernels, for every surviving disk pair, and for the
exterior of the plane entrance. No open input is assumed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 24.1.** -/
theorem n24_1_of :
    (∀ p : Seed, p.good → PlaneWindows p) ∧
    ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
      o.graph q b C (diskK q b C o.a) ∧
      ∀ J, DiskSurvival q b C o.a J → o.graph q b C J :=
  ⟨fun _ hp => planeWindows hp hp.1, fun _ _ _ _ hq hv =>
    ⟨graph_of_surv hq hv (surv_of_kernels hq _ hv.1 (diskKernels_diskK hq)),
      fun _ hJ => graph_of_survival hq hv hJ⟩⟩

end IGBlueprint.Lib.N24_1Fin
