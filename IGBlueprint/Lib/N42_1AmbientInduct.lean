import IGBlueprint.Lib.N42_1AmbientStepFiber
import IGBlueprint.Lib.N42_1RefinedTransfer
import IGBlueprint.Lib.N42_1PriorAt
import IGBlueprint.Lib.N42_1InfoCode

/-! Mix the actual refined prior fibers over the old record. The next
record at its known iteration recovers the preceding one, giving the
literal next-record Gaussian law and harmonic mean on the ambient
original field. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1AmbientInduct
open N42_1AmbientStepFiber N42_1RefineObservation N42_1PriorFiber
open N42_1GaussianKernel N42_1HalfplaneCov N42_1RefinedTransfer
open N42_1OutwardCode N42_1Iteration N42_1RecordReplay N42_1RecordAgreement
open N42_1StateInvariant N42_1PriorAt N42_1InfoCode N21_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- The exact full ambient law on the next finite Borel record, on the
same initial field probability. This is the induction step; all old
fields, domains and active marginal are read on the same old record. -/
theorem next_green {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hu : u.valid) (hperm : b.permits k u) [IsProbabilityMeasure b.law] (n : ℕ)
    (hState : ∀ᵐ g∂b.law,GoodState k b u (atStage k b u g n) (Outward.atStage k b u g n))
    (hActive : Given (b.law.restrict {g | (atStage k b u g n).1.2.2.2.2.2.1=false})
      (fun g=>(atStage k b u g n).1)
      (fun g=>normalized k b ((atStage k b u g n).1,g))
      (fun r=>(decodeWord r.2.2.2.2.1).field k))
    {M : HField→HField}
    (hGreen : GreenGiven b.law (readSigma b.law (fun g=>(atStage k b u g n).1)) id M
      (fun g=>N4_5K.offTr (atStage k b u g n).1.2.2.2.1))
    (hH : ∀ᵐ g∂b.law,IsHarmonicDistOn (M g) (N4_5K.offTr (atStage k b u g n).1.2.2.2.1)) :
    let R' := fun g=>(atStage k b u g (n+1)).1
    ∃ N : HField→HField,GreenGiven b.law (readSigma b.law R') id N (fun g=>N4_5K.offTr (R' g).2.2.2.1) ∧
      ∀ᵐ g∂b.law,IsHarmonicDistOn (N g) (N4_5K.offTr (R' g).2.2.2.1) := by
  let P := b.law
  let R (g : HField) := (atStage k b u g n).1
  let R' (g : HField) := (atStage k b u g (n+1)).1
  let A := {r : RecordCode | r.2.2.2.2.2.1=false}
  let D := refineRecord k b u
  let K := condDistrib id R P
  letI : StandardBorelSpace RecordCode := standardBorelSpace_record
  have hR : Measurable R := (measurable_atStage k b u hu n).fst
  have hR' : Measurable R' := (measurable_atStage k b u hu (n+1)).fst
  have hA : MeasurableSet A := measurable_snd.snd.snd.snd.snd.fst (measurableSet_singleton false)
  have hK : Given P R id K := given_condDistrib hR.aemeasurable measurable_id.aemeasurable
  have hMarg := active_marginal hR (measurable_normalized k b) hA hActive
  have hScalar := kernel_scalar_laws hR measurable_id.aemeasurable
    (ae_of_all _ fun g=>⟨(N4_5K.offTr (R g).2.2.2.1).isOpen,N4_5K.offTr_sub _⟩)
    hGreen (fun h=>tendsto_halfplane_greenCov_zero h)
  have hFibers : ∀ᵐ r∂P.map R,∃ c : Outward,∃ m : HField,
      GoodState k b u (r,c.state.h) c ∧ r=replayList k b (N42_1ListCode.decode r.1) ∧
      (∀ φ : HTest,(K r).map (fun y=>y φ)=gaussianReal (m φ) (greenCov (N4_5K.offTr r.2.2.2.1) φ φ).toNNReal) ∧
      IsHarmonicDistOn m (N4_5K.offTr r.2.2.2.1) := by
    apply AeFactor.ae_map_of_ae hR
    filter_upwards [hState,hScalar,hH] with g hg hs hh
    let c := Outward.atStage k b u g n
    have hEq : (R g,c.state.h)=atStage k b u g n := Prod.ext rfl hg.matched.2.symm
    exact ⟨c,M g,hEq.symm ▸ hg,atStage_replay k b u g n,hs,hh⟩
  have hBoth : ∀ᵐ r∂P.map R,∀ᵐ g∂K r,FiberLaw (K r) (fun g=>D (r,g)) g := by
    filter_upwards [hFibers,hMarg] with r ⟨c,m,hState,hReplay,hS,hH⟩ hM
    exact refine_fiber hk hu hperm hState hReplay hS hH hM
  let q (p : RecordCode×RecordCode) := p.2.2.2.2.1
  obtain ⟨L,hL,hGiven,hG,hH'⟩ := refined_greenGiven hR K hK (measurable_refine k b u hu)
    (q:=q) measurable_snd.snd.snd.snd.fst
    (hBoth.mono fun r hr=>hr.mono fun g hg=>hg.1)
    (hBoth.mono fun r hr=>hr.mono fun g hg=>hg.2)
  letI : MeasurableSpace (RecordCode×RecordCode) := Prod.instMeasurableSpace
  let Y (g : HField) := (R g,R' g)
  have he : (fun g=> (R g,D (R g,g)))=Y := funext fun g=>Prod.ext rfl (refine_atStage k b u g n)
  rw [he] at hG hH'
  let S (r : RecordCode) := (priorAt k b n r,r)
  have hS : Measurable S := (measurable_priorAt k b n).prodMk measurable_id
  have hYe : S∘R'=Y := funext fun g=>Prod.ext (priorAt_atStage k b u g n) rfl
  have hσ : readSigma P Y=readSigma P R' := by
    apply le_antisymm
    · rw [←hYe]
      exact readSigma_comp_le P _ hS
    · have hEq : Prod.snd∘Y=R' := rfl
      rw [←hEq]
      exact readSigma_comp_le P _ measurable_snd
  refine ⟨kernelMean hWin L∘Y,?_,hH'⟩
  rw [←hσ]
  exact hG

end IGBlueprint.Lib.N42_1AmbientInduct

#print axioms IGBlueprint.Lib.N42_1AmbientInduct.next_green
