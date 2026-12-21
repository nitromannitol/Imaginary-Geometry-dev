import IGBlueprint.Lib.N42_1LaunchClosedLaw
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N42_1HarmonicUnion
import IGBlueprint.Lib.N37_3KillM
import IGBlueprint.Lib.N21_3TestMean
import InteractingSLE.Spec.Coupling.WFSTargets

/-! The actual field-to-stage sampler, with any fixed own test, has the
closed conditional field law on the field's own probability space.
Passing to this realization preserves the complete directed event. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1SampleClosed

open N42_1LaunchClosedLaw N42_1StageCode N42_1Sampler
open InteractingSLE InteractingSLE.LocalSets

def sample (k : ℝ) (w : Word) (g : HField) : Stage :=
  decode (encode (sampleStage (k,w,g)))

theorem measurable_sample (k : ℝ) (w : Word) : Measurable (sample k w) :=
  measurable_decode.comp (measurable_encode.comp (sampler_sampleStage.1.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))))

theorem sample_cont (k : ℝ) (w : Word) (g : HField) : N37_3Kl.AllCont (sample k w g) := by
  obtain ⟨hW,hV,hη⟩ := continuous_decode (encode (sampleStage (k,w,g)))
  exact ⟨⟨hW,hV⟩,hη⟩

def cap (k : ℝ) (w : Word) (test : Stage → ℝ≥0∞) (g : HField) : ℝ≥0∞ :=
  min (test (sample k w g)) (sample k w g).life

theorem measurable_cap (k : ℝ) (w : Word) {test : Stage → ℝ≥0∞} (htest : Measurable test) :
    Measurable (cap k w test) :=
  (htest.comp (measurable_sample k w)).min (PathMeasurable.measurable_life.comp (measurable_sample k w))

def retained (k : ℝ) (w : Word) (test : Stage → ℝ≥0∞) (g : HField) : Stage :=
  if cap k w test g=⊤ then sample k w g else RootData.stopped (sample k w g) (cap k w test g).toNNReal

theorem measurable_retained (k : ℝ) (w : Word) {test : Stage → ℝ≥0∞} (htest : Measurable test) :
    Measurable (retained k w test) :=
  Measurable.ite (measurable_cap k w htest (measurableSet_singleton ⊤)) (measurable_sample k w)
    (N37_3Kl.measurable_stopped_at (measurable_sample k w) (sample_cont k w)
      (ENNReal.measurable_toNNReal.comp (measurable_cap k w htest)))

def event (k : ℝ) (w : Word) (test : Stage → ℝ≥0∞) (g : HField) : Event :=
  (encode (retained k w test g),
    decide ((sample k w g).life ≤ test (sample k w g)),
    decide (test (sample k w g) ≤ (sample k w g).life))

theorem measurable_event (k : ℝ) (w : Word) {test : Stage → ℝ≥0∞} (htest : Measurable test) :
    Measurable (event k w test) := by
  have hS := PathMeasurable.measurable_life.comp (measurable_sample k w)
  have hT := htest.comp (measurable_sample k w)
  have hdec {p : HField → Prop} [DecidablePred p] (hp : MeasurableSet {g | p g}) :
      Measurable fun g => decide (p g) := by
    have he : (fun g => decide (p g)) = fun g => if p g then true else false := by
      funext g
      by_cases h : p g <;> simp [h]
    rw [he]
    exact Measurable.ite hp measurable_const measurable_const
  exact (measurable_encode.comp (measurable_retained k w htest)).prodMk
    ((hdec (measurableSet_le hS hT)).prodMk (hdec (measurableSet_le hT hS)))

/-- The continuous code of the actual sampler agrees with the original
coupling's frozen stage on its full field-path event. -/
theorem sample_eq_actual {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    {X : Ω → Stage} {h : Ω → HField}
    (hpair : HasLawOn P (fun ω => (X ω,h ω)) (coupled k w))
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) :
    ∀ᵐ ω ∂P, sample k w (h ω)=X ω := by
  have hs := sampler_sampleStage.2 k hk w hw
  rw [←hpair.2] at hs
  filter_upwards [ae_of_ae_map hpair.1 hs,hfg] with ω hsam hg
  unfold sample
  rw [hsam]
  exact decode_encode hg.1.1 hg.1.2.1 (N4_3Start.eta_continuous hg.2)

/-- Any canonical retained event on that same actual coupling is the
event read by the sampler on the field realization. -/
theorem event_eq_actual {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℝ} {w : Word} {X : Ω → Stage} {h : Ω → HField}
    {test : Stage → ℝ≥0∞} {R : Ω → Event}
    (hsample : ∀ᵐ ω ∂P, sample k w (h ω)=X ω)
    (hcanonical : ∀ ω, encode (stage (R ω))=(R ω).1)
    (hRread : ∀ᵐ ω ∂P,
      let σ := min (test (X ω)) (X ω).life
      stage (R ω)=(if σ=⊤ then X ω else RootData.stopped (X ω) σ.toNNReal) ∧
        (R ω).2.1=decide ((X ω).life≤test (X ω)) ∧ (R ω).2.2=decide (test (X ω)≤(X ω).life)) :
    ∀ᵐ ω ∂P, R ω=event k w test (h ω) := by
  filter_upwards [hRread,hsample] with ω hr hs
  have he := hcanonical ω
  apply Prod.ext
  · change (R ω).1 = encode (retained k w test (h ω))
    rw [←he,hr.1]
    simp only [retained,cap,hs]
  · exact Prod.ext (by simpa [event,hs] using hr.2.1) (by simpa [event,hs] using hr.2.2)

/-- The measurable event selected from the given field carries exactly
the stopped Gaussian law on the whole half-plane complement. -/
theorem sampled_closed_mean {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    {test : Stage → ℝ≥0∞} (htest : Measurable test)
    (hRule : ∀ a b (t : ℝ≥0), Stage.readAt a t=Stage.readAt b t →
      (test a≤(t:ℝ≥0∞) ↔ test b≤(t:ℝ≥0∞))) :
    ∃ M : Event → HField, Measurable M ∧
      GreenGiven (w.field k) (readSigma (w.field k) (event k w test)) id (M ∘ event k w test)
        (fun g => N4_5K.offTr (curve (event k w test g))) ∧
      ∀ᵐ g ∂w.field k, IsHarmonicDistOn (M (event k w test g)) (N4_5K.offTr (curve (event k w test g))) := by
  obtain ⟨e,X,h,hCC,hpair,hlaw⟩ := N4_1.coupled_spec hk.1 hw.1
  obtain ⟨hmX,⟨F,B,hC⟩,hfg⟩ := hCC
  let P := e.law
  haveI : IsProbabilityMeasure P := hC.1
  have hh : Measurable h := hC.2.1.2.1
  have hfield : P.map h = w.field k := by
    rw [← N4_1.coupled_snd' hk.1 hw.1,←hlaw,Measure.map_map measurable_snd (hmX.prodMk hh)]
    rfl
  haveI : IsProbabilityMeasure (w.field k) := hfield ▸
    (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  obtain ⟨R,hR,hcanonical,hRread,M,hM,hχ,hH⟩ := exists_stopped_record_mean hk.1 hw hC hmX hfg htest hRule
  obtain ⟨M₀,hM₀,hMf⟩ := hM.exists_eq_measurable_comp
  let Z := event k w test
  have hZ : Measurable Z := measurable_event k w htest
  have hXsample := sample_eq_actual hk hw ⟨hpair,hlaw⟩ hfg
  have hRZ := event_eq_actual (test:=test) hXsample hcanonical hRread
  have hMm : Measurable (M₀ ∘ Z) := hM₀.comp hZ
  refine ⟨M₀,hM₀,⟨hMm.aemeasurable,?_,?_⟩,?_⟩
  · intro A hA
    have hA' : MeasurableSet[observed Z] ((M₀ ∘ Z) ⁻¹' A) :=
      (hM₀.comp (comap_measurable Z)) hA
    exact ⟨_,MeasurableSpace.measurableSet_generateFrom ⟨hMm hA,_,hA',ae_of_all _ fun _=>Iff.rfl⟩,
      ae_of_all _ fun _=>Iff.rfl⟩
  · intro φ
    let f (g : HField) := cis (g φ)
    have hf : Measurable f := (show Continuous cis by unfold cis; fun_prop).measurable.comp
      (measurable_distOn_apply φ)
    have hfi : Integrable f (w.field k) := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_cis _).le)
    have htr := InteractingSLE.WFS.condExp_comap_comp_ae_eq hh hfield hZ hR hRZ hfi
    let A (g : HField) := charGaussian (M₀ (Z g) φ) (greenCov (N4_5K.offTr (curve (Z g))) φ φ)
    have hAm : Measurable A := (show Continuous (fun z : ℝ×ℝ => charGaussian z.1 z.2) by unfold charGaussian; fun_prop).measurable.comp
      (((measurable_distOn_apply φ).comp hMm).prodMk ((N4_5M.measurable_cov_offTr φ φ).comp (measurable_curve.comp hZ)))
    have he : (w.field k)[f|observed Z] =ᵐ[w.field k] A := by
      rw [←hfield]
      apply (ae_map_iff hh.aemeasurable (measurableSet_eq_fun
        (stronglyMeasurable_condExp.mono hZ.comap_le).measurable hAm)).2
      filter_upwards [htr,hχ φ,hRZ] with ω ht hc hr
      rw [hfield,←ht]
      change e.law[fun ω=>cis (h ω φ)|observed R] ω=A (h ω)
      rw [hc,hMf,Function.comp_apply,hr]
      rfl
    exact (N21_3.condExp_read_eq_observed hZ hfi).trans he
  · rw [←hfield]
    apply (ae_map_iff hh.aemeasurable (N42_1HarmonicUnion.measurable_harmonic_complement hMm
      (measurable_curve.comp hZ))).2
    filter_upwards [hH,hRZ] with ω hω hr
    rw [hMf,Function.comp_apply,hr] at hω
    exact hω

end IGBlueprint.Lib.N42_1SampleClosed

#print axioms IGBlueprint.Lib.N42_1SampleClosed.sampled_closed_mean
