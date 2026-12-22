import IGBlueprint.Lib.N42_1ActiveInduct
import IGBlueprint.Lib.N42_1LaunchMix
import IGBlueprint.Lib.N42_1StateInvariant

/-! The actual old normalized conditional law supplies the next
geometrically regular launch, and all deterministic invariants advance
on the same original field sample. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1GeometryInduct
open N42_1ActiveInduct N42_1RefineObservation N42_1LaunchMix N42_1StepGeometry
open N42_1StateInvariant N42_1SampleGeometry N42_1Iteration N42_1OutwardCode

/-- The actual sampled flow property is simultaneous for every current
instruction in the literal stage. No path law is resampled. -/
theorem ae_current_launch {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hu : u.valid) (hperm : b.permits k u) [IsProbabilityMeasure b.law] {n : ℕ}
    (hState : ∀ᵐ g∂b.law,GoodState k b u (atStage k b u g n) (Outward.atStage k b u g n))
    (hActive : ActiveLaw k b u n) :
    ∀ᵐ g∂b.law,let c := Outward.atStage k b u g n;
      ∀ i,u[c.index]?=some i→c.state.runs k i.θ→FlowGood k c.state i.θ (c.state.strand k i.θ) := by
  let P := b.law
  let p (g : HField) := atStage k b u g n
  let c (g : HField) := Outward.atStage k b u g n
  let R (g : HField) := (p g).1
  let G (g : HField) := normalized k b (R g,g)
  let A := {g : HField | (R g).2.2.2.2.2.1=false}
  let Q := P.restrict A
  have hR : Measurable R := (measurable_atStage k b u hu n).fst
  have hG : Measurable G := (measurable_normalized k b).comp (hR.prodMk measurable_id)
  have hA : MeasurableSet A := hR.snd.snd.snd.snd.snd.fst (measurableSet_singleton false)
  have hLive : ∀ᵐ g∂Q,(R g).2.2.2.2.2.1=false := ae_restrict_mem hA
  have hGeom : ∀ᵐ g∂Q,N42_1RecordAgreement.Matches (R g) (c g) ∧
      N42_1FlowAdvance.Geometry k b u (c g) ∧ (c g).state.done=false := by
    filter_upwards [ae_restrict_of_ae hState,hLive] with g hg hl
    exact ⟨hg.matched.1,hg.geometry,hg.matched.1.2.2.2.2.2.1.symm.trans hl⟩
  have hSafe := (ae_restrict_iff' hA).1 (ae_launchSafe hk hu hperm hR hG hActive hGeom)
  filter_upwards [hState,hSafe] with g hg hs
  intro _ i hi hRun
  have hLive : g∈A := hg.matched.1.2.2.2.2.2.1.trans hRun.1
  have hG' : G g=shift (c g).state.h ((c g).state.last*chi k) := by
    unfold G normalized
    rw [←N42_1Replay.atStage_replay k b u g n,hg.matched.2,hg.matched.1.2.2.1]
  have hs' := hs hLive
  rw [hG'] at hs'
  exact launch_of_safe hg.matched.1 hs' i hi hRun

/-- Next geometry, record agreement, live replay, and strict geometric
trace nesting follow from the actual safe launch event. -/
theorem next_good {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {u : BoundaryPlan}
    (hu : u.valid) [IsProbabilityMeasure b.law] {n : ℕ}
    (hState : ∀ᵐ g∂b.law,GoodState k b u (atStage k b u g n) (Outward.atStage k b u g n))
    (hLaunch : ∀ᵐ g∂b.law,let c := Outward.atStage k b u g n;
      ∀ i,u[c.index]?=some i→c.state.runs k i.θ→FlowGood k c.state i.θ (c.state.strand k i.θ)) :
    ∀ᵐ g∂b.law,GoodState k b u (atStage k b u g (n+1)) (Outward.atStage k b u g (n+1)) ∧
      (Outward.atStage k b u g n).avoidsVertices k u ∧
      (Outward.atStage k b u g n).state.past.trace⊆(Outward.atStage k b u g (n+1)).state.past.trace := by
  filter_upwards [hState,hLaunch] with g hg hL
  have he : atStage k b u g (n+1)=step k u (atStage k b u g n) := by unfold atStage;rw [Function.iterate_succ_apply']
  have hc : Outward.atStage k b u g (n+1)=(Outward.atStage k b u g n).step k u := by
    unfold Outward.atStage
    rw [Function.iterate_succ_apply']
  rw [he,hc]
  exact good_step hk hb hu hg hL

end IGBlueprint.Lib.N42_1GeometryInduct

#print axioms IGBlueprint.Lib.N42_1GeometryInduct.ae_current_launch
#print axioms IGBlueprint.Lib.N42_1GeometryInduct.next_good
