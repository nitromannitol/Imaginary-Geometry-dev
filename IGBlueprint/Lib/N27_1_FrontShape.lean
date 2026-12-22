import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N27_1_ClosedImageLC
import IGBlueprint.Lib.N27_1_KeepFoot

/-! Node 27.1, card 224: the front at a time is a compact locally connected continuum. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem FrontShape {a : PlaneRay} (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0)) (s : ℝ) :
    IsCompact (frontAt a s) ∧ IsConnected (frontAt a s) ∧
      SphereRiemann.LocConn (frontAt a s) ∧ above a s ∈ frontAt a s := by
  obtain ⟨g, hg, hgi⟩ := N25_1.exists_trace_param hc h0 s
  have hh : ContinuousOn (fun u => g u + Complex.I) (Icc (0:ℝ) 1) := hg.add continuousOn_const
  have himg : (fun u => g u + Complex.I) '' Icc (0:ℝ) 1 = frontAt a s := by
    rw [frontAt, ← hgi, image_image]
  refine ⟨himg ▸ isCompact_Icc.image_of_continuousOn hh,
    himg ▸ (isConnected_Icc zero_le_one).image _ hh, ?_,
    ⟨a.η s, Or.inr ⟨s, self_mem_Iic, rfl⟩, rfl⟩⟩
  let f : Icc (0:ℝ) 1 → frontAt a s := fun u => ⟨g u + Complex.I, by
    rw [← himg]
    exact mem_image_of_mem (fun u => g u + Complex.I) u.2⟩
  have hf : Continuous f := (continuousOn_iff_continuous_restrict.1 hh).subtype_mk _
  have hs' : Function.Surjective f := by
    rintro ⟨z, hz⟩
    rw [← himg] at hz
    obtain ⟨u, hu, e⟩ := hz
    exact ⟨⟨u, hu⟩, Subtype.ext e⟩
  haveI : LocallyPathConnectedSpace (Icc (0:ℝ) 1) :=
    (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  haveI : LocallyConnectedSpace (frontAt a s) := ClosedImageLC hf hs'
  exact SphereRiemann.locConn_of_locallyConnectedSpace (frontAt a s)

end IGBlueprint.Lib.N27_1
