import IGBlueprint.Lib.N22_1ExitClock
import IGBlueprint.Lib.N22_1AeMap
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N22_1StoppedTraceBound
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N21_2GivenPull

/-! Read the actual grounded individual mean at a fixed clipped
capacity, and pull its conditional character law along the actual
joint marginal of an auxiliary reference experiment. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
open LQGMetric

namespace IGBlueprint.Lib.N27_5ClippedGreen
open N22_1 N20_0 N21_3 N21_2

/-- The stopped ray event descends through the path marginal using
its continuous Borel code, including arbitrary geometric predicates. -/
theorem exit_marginal_geometry {U V : Window} {p : Seed} {m : ℂ→ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
  letI := hJ.1.1
  let I (x : ExitPair U) : ExitPair U := (x.1,0)
  let F (e : PlaneRay) : ExitPair U := (e,0)
  have hF : Measurable F := measurable_id.prodMk measurable_const
  have hI : Measurable I := hF.comp measurable_fst
  have hc := exit_continuous hJ
  have h : ∀ᵐ x∂J,(I x).1∈planeCont ∧ (I x).1.stoppedAt V :=
    hc.and (hJ.2.1.mono fun _ hx=>hx.1)
  have h' := ae_map_exitPair_pred hI.aemeasurable hc hc h
  have hEq : J.map I=(J.map Prod.fst).map F := (Measure.map_map hF measurable_fst).symm
  rw [hEq] at h'
  exact ae_of_ae_map hF.aemeasurable h'

/-- The proper conditional mean is the grounded mean at the literal
clipped marked observation and represents a harmonic function on the
remaining open subset of the original centered domain. -/
theorem clipped_green {U V : Window} {p : Seed} {m : ℂ→ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (hU : properData U m) (hV : exitWindow V U) (q : ℝ) :
    let τ (e : PlaneRay) := min q (e.exitTime V)
    let R (x : ExitPair U) := (τ x.1,x.1.absolute (τ x.1))
    ∃ M : ExitPair U→Fld U,AEMeasurable R J ∧
      GreenGiven J (readSigma J R) Prod.snd M (fun x=>points U\x.1.trace (τ x.1)) ∧
      ∀ᵐ x∂J,x.1.grounded p m (τ x.1) (M x) ∧
        HarmonicDist (M x) (points U\x.1.trace (τ x.1)) := by
  intro τ R
  have hτ : exitStop V J τ := ⟨exit_clock_recordStop (exit_marginal_geometry hJ) q,
    ae_of_all _ fun _=>min_le_right _ _⟩
  have hτm := hτ.1.1.comp_measurable (measurable_fst : Measurable (Prod.fst : ExitPair U→PlaneRay))
  have hR : AEMeasurable R J :=
    hτm.prodMk (aemeasurable_absolute measurable_fst (exit_continuous hJ) hτm)
  obtain ⟨M,hGround,hGreen⟩ := hJ.2.2 τ hτ
  refine ⟨M,hR,hGreen,?_⟩
  filter_upwards [hJ.2.1,hτ.2,hGround] with x hx ht hM
  have he := N30_1PastGeometry.geometricTo_mono hx.2.1.1 ht
  have hClosed := isClosed_trace _ _ he.1 he.2.2.1
  have hSub := stopped_trace_subset_closure hV.1 hx.1 hx.2.1 ht
  have hK : IsCompact (x.1.trace (τ x.1)) :=
    hV.2.2.1.of_isClosed_subset hClosed hSub
  let D : Window := ⟨points U\x.1.trace (τ x.1),U.isOpen.sdiff hClosed⟩
  exact ⟨hM,grounded_represents_harmonic p (τ x.1) hU.1.2
    (show D≤U from sdiff_subset) rfl hU.2.2.2.2 hK (hSub.trans hV.2.2.2) hM⟩

/-- A GreenGiven law pulls back along a joint marginal retaining the
field and actual observed record. The same Borel mean reader and
conditional kernel are used on the original experiment. -/
theorem greenGiven_pullback {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω→X} (hI : AEMeasurable I P)
    {U : Window} {R : X→Y} (hR : AEMeasurable R (P.map I))
    {F M : X→Fld U} (hF : AEMeasurable F (P.map I)) {A : X→Set ℂ}
    (hLaw : GreenGiven (P.map I) (readSigma (P.map I) R) F M A) :
    GreenGiven P (readSigma P (R∘I)) (F∘I) (M∘I) (A∘I) := by
  let Q := P.map I
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hI).2 inferInstance
  obtain ⟨b,hb,hM⟩ := factor_known hR hLaw.1 hLaw.2.1
  have hMI : M∘I=ᵐ[P] b∘R∘I := ae_of_ae_map hI hM
  have hRI : AEMeasurable (R∘I) P := hR.comp_aemeasurable hI
  let K := condDistrib F R Q
  have hK : Given Q R F K := given_condDistrib hR hF
  have hKI : Given P (R∘I) (F∘I) K := given_pullback hI K hK
  refine ⟨hLaw.1.comp_aemeasurable hI,?_,?_⟩
  · intro B hB
    let R' := hRI.mk (R∘I)
    have hR' : Measurable[readSigma P (R∘I)] R' := by
      intro S hS
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨hRI.measurable_mk hS,(R∘I) ⁻¹' S,⟨S,hS,rfl⟩,?_⟩
      filter_upwards [hRI.ae_eq_mk] with x hx
      simp only [mem_preimage,hx]
    refine ⟨(b∘R') ⁻¹' B,(hb.comp hR') hB,?_⟩
    filter_upwards [hMI,hRI.ae_eq_mk] with x hx hy
    change M (I x)=b (R (I x)) at hx
    change R (I x)=R' x at hy
    simp [hx,hy]
  · intro φ
    let f (T : Fld U) := cis (T φ)
    have hf : Measurable f := continuous_cis.measurable.comp (measurable_distOn_apply φ)
    have hB (T : Fld U) : ‖f T‖≤1 := (norm_cis _).le
    have hChar := (condExp_readSigma_given_ae hK hf hB).symm.trans (hLaw.2.2 φ)
    exact (condExp_readSigma_given_ae hKI hf hB).trans (ae_of_ae_map hI hChar)

end IGBlueprint.Lib.N27_5ClippedGreen

#print axioms IGBlueprint.Lib.N27_5ClippedGreen.exit_marginal_geometry
#print axioms IGBlueprint.Lib.N27_5ClippedGreen.clipped_green
#print axioms IGBlueprint.Lib.N27_5ClippedGreen.greenGiven_pullback
