import IGBlueprint.Lib.N42_1ChartAffine
import IGBlueprint.Lib.N42_1ReplayLocal
import IGBlueprint.Lib.N42_1StepGeometry
import IGBlueprint.Lib.N42_1InitialInvariant

/-! The actual finite replay retains the original field and the exact
physical chart. On live stages its entire affine correction is harmonic.
The assertion is an identity of maps on all input fields for one fixed
record, so it can be used inside the actual disintegrated old fiber. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ReplayInvariant
open N42_1OutwardCode N42_1RecordAgreement N42_1RecordUpdate N42_1Replay
open N42_1ChartAffine N42_1ExecuteExact N42_1FlowAdvance N42_1LiveChart N42_1ActiveDomain
open N42_1RecordOperations N42_1Iteration N42_1EventRead N42_1StepGeometry
open N42_1SampleGeometry N4_6FieldCompose N42_1InitialInvariant

/-- The old Borel replay, at a live actual state, is a single
holomorphic chart read with a harmonic additive function. -/
def ReplayShape (k : ℝ) (b : Steps) (r : RecordCode) (c : Outward) : Prop :=
  DifferentiableOn ℂ (localCoord c.state.chart) H ∧
    ∃ α : ℂ→ℝ,Harmonic H α ∧ ∀ g : HField,
      replay k b (r.1,g)=pullAdd hWin (localCoord c.state.chart) α g

theorem initial_shape (k : ℝ) (b : Steps) (g : HField) :
    ReplayShape k b (initialRecord k b) (Outward.initial k b g) := by
  have hChart : EqOn (localCoord (Outward.initial k b g).state.chart) id H := by
    intro z hz
    rw [N42_1InitialGeometry.initial_chart]
    rfl
  refine ⟨differentiableOn_id.congr hChart,fun _=>0,InnerProductSpace.harmonicOnNhd_const (0:ℝ),fun h=>?_⟩
  rw [N4_6FieldRead.pullAdd_congr_on (g:=fun z=>z) h hChart (fun _ _=>rfl),
    N4_6.pullAdd_id le_rfl _ (fun _=>rfl),N21_2.restrictField_self]
  simp [replay,initialRecord,encodeLog,N42_1ListCode.decode_code]

/-- On a live old chart its holomorphic coordinate is injective and
maps into the half-plane. These are properties of the literal chart. -/
theorem chart_maps {c : Outward} (hc : LiveChart c.state.toCursor)
    (hp : N42_1RayProfile.Profile c.state.toCursor) :
    InjOn (localCoord c.state.chart) H ∧ MapsTo (localCoord c.state.chart) H H := by
  refine ⟨?_,?_⟩
  · intro z hz w hw he
    apply OnePoint.coe_injective
    exact hc.injective ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
      ((active_pt hp hz).symm.trans ((congrArg pt he).trans (active_pt hp hw)))
  · intro z hz
    have h := hp.1 (show pt z∈half from ⟨z,hz,rfl⟩)
    rw [←active_pt hp hz] at h
    exact N17_2Chart.mem_half.1 h

/-- Finite appended event: if its actual local affine transformation
and actual new chart are read, compose the old record replay. -/
theorem append_shape {k : ℝ} {b : Steps} {r : RecordCode} {c d : Outward}
    (hShape : ReplayShape k b r c) (hc : LiveChart c.state.toCursor)
    (hp : N42_1RayProfile.Profile c.state.toCursor) (e : EventCode)
    {f : ℂ→ℂ} {β : ℂ→ℝ} (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H H)
    (hb : Harmonic H β) (hField : ∀ g : HField,eventField k b (e,g)=pullAdd hWin f β g)
    (hC : EqOn (localCoord d.state.chart) (localCoord c.state.chart∘f) H) :
    ReplayShape k b (update k (r,e)) d := by
  obtain ⟨hd,α,ha,hA⟩ := hShape
  obtain ⟨hI,hM⟩ := chart_maps hc hp
  refine ⟨(hd.comp hf hm).congr hC,fun z=>α (f z)+β z,compose_harmonic hf hm ha hb,fun g=>?_⟩
  change replay k b (append (r,e),g)=_
  rw [replay_append,hField,hA,pullAdd_comp hd hI hM ha.continuousOn hf hi hm hb.continuousOn]
  exact (N4_6FieldRead.pullAdd_congr_on g hC (fun _ _=>rfl)).symm

/-- The normalized field on a fixed old record has the same physical
chart and harmonic correction with its disclosed angle added. -/
theorem normalized_shape {k : ℝ} {b : Steps} {r : RecordCode} {c : Outward}
    (hShape : ReplayShape k b r c) (hc : LiveChart c.state.toCursor)
    (hp : N42_1RayProfile.Profile c.state.toCursor) (θ : ℝ) :
    ∃ α : ℂ→ℝ,Harmonic H α ∧ ∀ g : HField,
      shift (replay k b (r.1,g)) (θ*chi k)=pullAdd hWin (localCoord c.state.chart) α g := by
  obtain ⟨hd,a,ha,hA⟩ := hShape
  obtain ⟨hi,hm⟩ := chart_maps hc hp
  refine ⟨fun z=>a z+θ*chi k,fun z hz=>(ha z hz).add (InnerProductSpace.harmonicAt_const _),fun g=>?_⟩
  rw [hA,shift_pullAdd hd hi hm ha.continuousOn]

end IGBlueprint.Lib.N42_1ReplayInvariant

#print axioms IGBlueprint.Lib.N42_1ReplayInvariant.initial_shape
#print axioms IGBlueprint.Lib.N42_1ReplayInvariant.append_shape
#print axioms IGBlueprint.Lib.N42_1ReplayInvariant.normalized_shape
