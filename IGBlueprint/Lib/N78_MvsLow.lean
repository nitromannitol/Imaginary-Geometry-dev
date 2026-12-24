import IGBlueprint.Lib.N78_MvsTxt
import IGBlueprint.Lib.N78_MvmAsm
import IGBlueprint.Lib.N35_4Fin
import IGBlueprint.Lib.N44_1FinRay

/-!
# Node 78.1, `OnceStep`: the two short parts

`seedOff`: the boundary line misses the seed point (35.4, the law of the boundary line is the chordal law). `seedSimple`: for `q ≤ 8/3` the seed
line is simple (`N44_1Fin.RayAux.ae_codes`). `onceStep_low`: hence `OnceStep` from the two parts for `8/3 < q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mvs

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mvm

/-- The boundary line misses a given point of the half-plane. -/
theorem ae_off {q : ℝ} {w : Word} {z : ℂ} (hq : flowing q) (hw : w.legal) (hz : z ∈ H) :
    ∀ᵐ h ∂w.field q, pt z ∉ (graphPath q w h).trace := by
  have hP : IsProbabilityMeasure (paired q w) := N18_1Fin.isProb_paired hq.1 hw.1
  have h1 := ((N35_4Fin.n35_4 q hq.1 (by linarith [hq.2])).1 w hw.1).1 z hz
  rw [← N15_6.paired_fst hq.1 hw.1] at h1
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
  have h3 : ∀ᵐ x ∂paired q w, pt z ∉ (graphPath q w x.2).trace := by
    filter_upwards [h2, (N47_3Fin.graph_spec hq.1 hw.1).2] with x a b
    rw [b]; exact a
  have h4 := N79_1Image.ae_map_of_standard (f := Prod.snd) measurable_snd.aemeasurable
    (P := fun h : HField => pt z ∉ (graphPath q w h).trace) h3
  rw [N4_1.paired_snd' hq.1 hw.1] at h4
  exact h4

/-- **The boundary line misses the seed point.** -/
theorem seedOff : SeedOffStep := by
  intro q w z hq hw hz
  have hW := N62_2Fin.ae_wlk (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
  rw [N43_2Fin.law_stepsOf w] at hW
  filter_upwards [ae_off hq hw hz, hW] with h a ⟨p, hp⟩
  rw [show seedCurve q w z 0 h = halfPath q 0 (N7_1H.stepsOf q w) z h from congrFun (N78_Mpk.seedCurve_eq hz) h,
    show (halfPath q 0 (N7_1H.stepsOf q w) z h).run 0 = pt z from hp.start]
  exact a

/-- **Below `8/3` the seed line is simple.** -/
theorem seedSimple : SeedSimpleStep := by
  intro q w z hq hq' hz
  have hS := N44_1Fin.RayAux.ae_codes (θ := 0) hq hq' (N7_1H.stepsOf_valid q w) hz
  rw [N43_2Fin.law_stepsOf w] at hS
  filter_upwards [hS] with h a
  rw [show seedCurve q w z 0 h = halfPath q 0 (N7_1H.stepsOf q w) z h from congrFun (N78_Mpk.seedCurve_eq hz) h]
  exact a.1

/-- **`OnceStep`** from the two parts for `8/3 < q`. For `q ≤ 8/3` nothing is open. -/
theorem onceStep_low (h3 : AfterInjStep) (h4 : NoDoubleStep) : OnceStep := onceStep_of seedOff seedSimple h3 h4

end IGBlueprint.Lib.N78_Mvs
