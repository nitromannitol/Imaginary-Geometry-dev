import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem NoRayInterval {s : Side} {B : Curve} (hb : B.Simple)
    (hh : B.openTrace ⊆ closure (B.trace ∩ half)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, B.run r ∈ s.physicalRay := by
  intro t ht hev
  let e : unitInterval → Sph := fun q => B.run q
  have hec : Continuous e := (N17_2Window.continuous_run B).comp continuous_subtype_val
  have hei : Function.Injective e := fun x y hxy => Subtype.ext (hb x.2 y.2 hxy)
  have hemb := (hec.isClosedEmbedding hei).isInducing
  let t' : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
  have hU : {q : unitInterval | B.run q ∈ s.physicalRay} ∈ 𝓝 t' :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (x := t') hev
  obtain ⟨U, hUs, hUo, htU⟩ := mem_nhds_iff.1 hU
  obtain ⟨V, hVo, hVU⟩ := hemb.isOpen_iff.1 hUo
  have htV : B.run t ∈ V := by
    have : t' ∈ e ⁻¹' V := hVU ▸ htU
    exact this
  obtain ⟨q, hqV, hqB, hqh⟩ := mem_closure_iff.1 (hh ⟨t, ht, rfl⟩) V hVo htV
  obtain ⟨r, hr, hrq⟩ := hqB
  have hmem : (⟨r, hr⟩ : unitInterval) ∈ U := by
    rw [← hVU]; show B.run r ∈ V; rw [hrq]; exact hqV
  have hray : B.run r ∈ s.physicalRay := hUs hmem
  rw [hrq] at hray
  obtain ⟨x, _, hx⟩ := hray
  obtain ⟨w, hw, hwq⟩ := hqh
  have h1 : (x : ℂ) = w := OnePoint.coe_injective (hx.trans hwq.symm)
  have h2 : (0 : ℝ) < w.im := hw
  rw [← h1] at h2
  simp at h2

end IGBlueprint.Lib.N8_1StageAlign
