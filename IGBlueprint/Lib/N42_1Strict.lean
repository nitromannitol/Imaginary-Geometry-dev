import IGBlueprint.Lib.N42_1AmbientInduct
import IGBlueprint.Lib.N42_1GeometryInduct
import IGBlueprint.Lib.N42_1CodeInitial
import IGBlueprint.Lib.N42_1RankAdvance
import IGBlueprint.Lib.N42_1CutLawOfCode
import IGBlueprint.Lib.N42_1Complete

/-! Assemble the actual outward program, with simultaneous finite-stage
geometry, exact active and ambient conditional laws, and the deterministic
finite rank bound. All steps retain the original sampled field. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Strict
open N42_1OutwardCode N42_1Iteration N42_1StateInvariant N42_1CodeInitial
open N42_1ActiveInduct N42_1AmbientInduct N42_1GeometryInduct N42_1RankAdvance
open N42_1CutLawOfCode N42_1RefineObservation N42_1InitialInvariant N42_1Complete

/-- Simultaneous induction of the geometric and conditional-law
assertions for every finite iteration of the literal program. -/
theorem all_stages {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {u : BoundaryPlan}
    (hu : u.valid) (hperm : b.permits k u) [IsProbabilityMeasure b.law] :
    ∀ n : ℕ,
      (∀ᵐ g∂b.law,GoodState k b u (atStage k b u g n) (Outward.atStage k b u g n)) ∧
      ActiveLaw k b u n ∧
      ∃ M : HField→HField,GreenGiven b.law (readSigma b.law (fun g=>(atStage k b u g n).1)) id M
        (fun g=>N4_5K.offTr (atStage k b u g n).1.2.2.2.1) ∧
        ∀ᵐ g∂b.law,IsHarmonicDistOn (M g) (N4_5K.offTr (atStage k b u g n).1.2.2.2.1) := by
  intro n
  induction n with
  | zero => exact ⟨ae_of_all _ fun g=>initial_good hk hb u g,initial_laws hk hb⟩
  | succ n ih =>
    obtain ⟨hState,hActive,M,hG,hH⟩ := ih
    have hLaunch := ae_current_launch hk hu hperm hState hActive
    have hNext := (next_good hk hb hu hState hLaunch).mono fun _ h=>h.1
    exact ⟨hNext,next_active hk hu hState hNext hActive,next_green hk hu hperm n hState hActive hG hH⟩

/-- The original frozen finite cut law, read from the actual code and
the same live normalized and whole ambient Gaussian field laws. -/
theorem cutLaw_atStage {k : ℝ} {b : Steps} (hb : b.valid) {u : BoundaryPlan} (hu : u.valid)
    [IsProbabilityMeasure b.law] {n : ℕ}
    (hState : ∀ᵐ g∂b.law,GoodState k b u (atStage k b u g n) (Outward.atStage k b u g n))
    (hActive : ActiveLaw k b u n) {M : HField→HField}
    (hG : GreenGiven b.law (readSigma b.law (fun g=>(atStage k b u g n).1)) id M
      (fun g=>N4_5K.offTr (atStage k b u g n).1.2.2.2.1))
    (hH : ∀ᵐ g∂b.law,IsHarmonicDistOn (M g) (N4_5K.offTr (atStage k b u g n).1.2.2.2.1)) :
    Outward.cutLaw k b (fun g=>Outward.atStage k b u g n) := by
  let R (g : HField) := (atStage k b u g n).1
  let c (g : HField) := Outward.atStage k b u g n
  let Q := b.law.restrict {g | (R g).2.2.2.2.2.1=false}
  have hMatch := hState.mono (fun g (hg : GoodState k b u (atStage k b u g n) (Outward.atStage k b u g n))=>
    And.intro hg.matched.1 (And.intro hg.chart hg.log))
  have hField : (fun g=>normalized k b (R g,g))=ᵐ[Q]
      (fun g=>shift (c g).state.h ((c g).state.last*chi k)) := by
    apply ae_restrict_of_ae
    filter_upwards [hState] with g hg
    unfold normalized
    rw [←N42_1Replay.atStage_replay k b u g n,hg.matched.2,hg.matched.1.2.2.1]
  exact cutLaw_of_code k hb (measurable_atStage k b u hu n).fst hMatch
    (RMk.given_congr hActive EventuallyEq.rfl hField) hG hH

/-- The exact original numbered statement for Section 42.1. -/
theorem n42_1_strict (k : ℝ) (b : Steps) (u : BoundaryPlan)
    (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) :
    Sampler sampleStage ∧ (∀ᵐ h∂b.law,Outward.works k b u h) ∧
    Outward.cutLaw k b (Outward.result k b u) ∧
    ∀ n,Outward.cutLaw k b (fun h=>Outward.atStage k b u h n) := by
  have hMi : LocallyIntegrableOn b.mean H :=
    ContinuousOn.locallyIntegrableOn (N42_1WordField.steps_mean_spec hb).1.continuousOn QuantumZipper.isOpen_H.measurableSet
  haveI : IsProbabilityMeasure b.law := N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_subset_H (U:=hWin) subset_rfl) hMi
  have hAll := all_stages hk hb hu ha
  have hLaunch (n : ℕ) := ae_current_launch hk hu ha (hAll n).1 (hAll n).2.1
  have hNext (n : ℕ) := next_good hk hb hu (hAll n).1 (hLaunch n)
  have hGeom : ∀ᵐ g∂b.law,∀ n,StageGeometry k b u (Outward.atStage k b u g n) := by
    apply ae_all_iff.2
    intro n
    filter_upwards [(hAll n).1,hNext n] with g hg hn
    exact stage_geometry hg.geometry hn.2.1
  have hProg : ∀ᵐ g∂b.law,∀ n,let c := Outward.atStage k b u g n;
      let d := Outward.atStage k b u g (n+1);let e := Outward.atStage k b u g (n+2);
      ¬c.ended u→d.ended u∨N42_1Result.rank b u d<N42_1Result.rank b u c∨
      e.ended u∨N42_1Result.rank b u e<N42_1Result.rank b u c := by
    apply ae_all_iff.2
    intro n
    filter_upwards [(hAll n).1,(hAll (n+1)).1,hLaunch n,hNext n,hNext (n+1)] with g h0 h1 hl hs hs'
    let c := Outward.atStage k b u g n
    let d := Outward.atStage k b u g (n+1)
    let e := Outward.atStage k b u g (n+2)
    have hd : d=c.step k u := by unfold d c Outward.atStage;rw [Function.iterate_succ_apply']
    have he : e=d.step k u := by unfold e d Outward.atStage;rw [Function.iterate_succ_apply']
    intro _ _ _ hEnd
    have hProg := two_steps hk (c:=c) hEnd h0.geometry (hd ▸ h1.geometry) hl
      (hd ▸ hs.2.2) (by rw [←hd,←he];exact hs'.2.2)
    rw [←hd,←he] at hProg
    exact hProg
  apply n42_1_of_stages k b u hGeom hProg
  intro n
  obtain ⟨hState,hA,M,hG,hH⟩ := hAll n
  exact cutLaw_atStage hb hu hState hA hG hH

end IGBlueprint.Lib.N42_1Strict

#print axioms IGBlueprint.Lib.N42_1Strict.all_stages
#print axioms IGBlueprint.Lib.N42_1Strict.cutLaw_atStage
#print axioms IGBlueprint.Lib.N42_1Strict.n42_1_strict
