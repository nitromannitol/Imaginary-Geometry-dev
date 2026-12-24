import IGBlueprint.Lib.N78_KmvUnq
import IGBlueprint.Lib.N78_KmvReg
import IGBlueprint.Lib.N78_1FinHmn

/-!
# Node 78.1: `flowMean_stopped` from its inputs

The open inputs are typed as `Prop`s: `ThinTraceStep` (of `N78_1FinHmn`), `FlowMeasStmt` (the words of `measurable_flowMean`),
`FlowOffStep` (off the path `flowMean` is the conditional mean given the stopped path) and `GaussStep` (given the stopped path the
field is Gaussian with the Dirichlet variance of the complement, about its own mean).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The law of the stopped path and the field. -/
def stoppedLaw (q : ℝ) (w : Word) (S : Set Sph) : Measure (Curve × HField) :=
  (paired q w).map fun x => (x.1.through S, x.2)

/-- **Input.** Off the path `flowMean` is harmonic and is the conditional mean given the stopped path. -/
def FlowOffStep : Prop := ∀ (q : ℝ) (_ : 0 < q) (_ : q < 4) (w : Word) (_ : w.ready) (S : Set Sph) (_ : IsClosed S)
    (_ : IsFiniteMeasure (stoppedLaw q w S)),
  (∀ᵐ c ∂(stoppedLaw q w S).map Prod.fst, Harmonic (points hWin \ pt ⁻¹' c.trace) (flowMean q w c)) ∧
  ∀ φ : Test hWin, ∀ᵐ c ∂(stoppedLaw q w S).map Prod.fst, tsupport φ ⊆ points hWin \ pt ⁻¹' c.trace →
    ∫ u, u φ ∂(stoppedLaw q w S).condKernel c = ∫ z, flowMean q w c z * φ z

/-- **Input.** Given the stopped path the field is Gaussian about its conditional mean, with the Dirichlet variance of the
complement of the path, also for the tests which meet the path. -/
def GaussStep : Prop := ∀ (q : ℝ) (_ : 0 < q) (_ : q < 4) (w : Word) (_ : w.ready) (S : Set Sph) (_ : IsClosed S)
    (_ : IsFiniteMeasure (stoppedLaw q w S)) (φ : Test hWin),
  ∀ᵐ c ∂(stoppedLaw q w S).map Prod.fst, ∫ u, cis (u φ) ∂(stoppedLaw q w S).condKernel c =
    charGaussian (∫ u, u φ ∂(stoppedLaw q w S).condKernel c) (greenCov (points hWin \ pt ⁻¹' c.trace) φ φ)

theorem measurable_stop {S : Set Sph} (hS : IsClosed S) : Measurable fun x : Curve × HField => (x.1.through S, x.2) :=
  ((Lib.N37_3.measurable_through hS).comp measurable_fst).prodMk measurable_snd

theorem measurable_cis (φ : HTest) : Measurable fun u : HField => cis (u φ) := by
  unfold cis
  exact Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)).mul_const _)

/-- The law of the field given the curve, integrated over a set of curves. -/
theorem setIntegral_cis {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ] (φ : HTest) {g : Curve → ℂ}
    (hg : ∀ᵐ c ∂μ.map Prod.fst, ∫ u, cis (u φ) ∂μ.condKernel c = g c) {F : Set Curve} (hF : MeasurableSet F) :
    AEStronglyMeasurable g (μ.map Prod.fst) ∧
      ∫ x in F ×ˢ (univ : Set HField), cis (x.2 φ) ∂μ = ∫ c in F, g c ∂μ.map Prod.fst := by
  have hm1 : Measurable fun x : Curve × HField => cis (x.2 φ) := (measurable_cis φ).comp measurable_snd
  have hi : Integrable (fun x : Curve × HField => cis (x.2 φ)) μ := by
    refine Integrable.of_bound hm1.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    unfold cis
    exact (Complex.norm_exp_ofReal_mul_I _).le
  refine ⟨AEStronglyMeasurable.congr (AEStronglyMeasurable.integral_condKernel (ρ := μ)
    (f := fun x : Curve × HField => cis (x.2 φ)) hm1.aestronglyMeasurable) hg, ?_⟩
  exact (Measure.setIntegral_condKernel_univ_right (ρ := μ) (f := fun x : Curve × HField => cis (x.2 φ)) hF hi.integrableOn).symm.trans
    (integral_congr_ae (ae_restrict_of_ae hg))

/-- The same for the law of the stopped path, written on the original space. -/
theorem setIntegral_stop {ν : Measure (Curve × HField)} [IsProbabilityMeasure ν] {S : Set Sph} (hS : IsClosed S) (φ : HTest)
    {g : Curve → ℂ} (hg : ∀ᵐ c ∂(ν.map fun x => (x.1.through S, x.2)).map Prod.fst,
      ∫ u, cis (u φ) ∂(ν.map fun x => (x.1.through S, x.2)).condKernel c = g c) {F : Set Curve} (hF : MeasurableSet F) :
    ∫ x in (fun x : Curve × HField => x.1.through S) ⁻¹' F, cis (x.2 φ) ∂ν =
      ∫ x in (fun x : Curve × HField => x.1.through S) ⁻¹' F, g (x.1.through S) ∂ν := by
  have hf := measurable_stop hS
  have : IsProbabilityMeasure (ν.map fun x => (x.1.through S, x.2)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hthr : Measurable fun x : Curve × HField => x.1.through S := measurable_fst.comp hf
  have hfst : (ν.map fun x => (x.1.through S, x.2)).map Prod.fst = ν.map fun x => x.1.through S :=
    Measure.map_map measurable_fst hf
  have hm1 : Measurable fun x : Curve × HField => cis (x.2 φ) := (measurable_cis φ).comp measurable_snd
  obtain ⟨h1, h2⟩ := setIntegral_cis φ hg hF
  have e1 := setIntegral_map (μ := ν) (hF.prod (MeasurableSet.univ (α := HField))) hm1.aestronglyMeasurable hf.aemeasurable
  have e2 : (fun x : Curve × HField => (x.1.through S, x.2)) ⁻¹' (F ×ˢ (univ : Set HField)) =
      (fun x : Curve × HField => x.1.through S) ⁻¹' F := by ext x; simp
  rw [e2] at e1
  rw [hfst] at h1 h2
  exact e1.symm.trans (h2.trans (setIntegral_map hF h1 hthr.aemeasurable))

/-- **`flowMean_stopped` from its inputs.** -/
theorem flowMean_stopped_of (hThin : ThinTraceStep) (hMeas : FlowMeasStmt) (hOff : FlowOffStep) (hGauss : GaussStep)
    (q : ℝ) (hq : 0 < q) (hq4 : q < 4) (w : Word) (hw : w.ready) (S : Set Sph)
    (hS : IsClosed S) : StoppedMean q w S (flowMean q w) := by
  have hP0 : IsProbabilityMeasure (paired q w) := Lib.N4_5K.isProb_paired ⟨hq, hq4.le⟩ hw
  have hf := measurable_stop hS
  set μ := stoppedLaw q w S with hμ
  have hP : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hfst : μ.map Prod.fst = (paired q w).map fun x => x.1.through S := by
    rw [hμ, stoppedLaw, Measure.map_map measurable_fst hf]; rfl
  have hsnd : μ.map Prod.snd = (paired q w).map Prod.snd := by
    rw [hμ, stoppedLaw, Measure.map_map measurable_snd hf]; rfl
  have hthr : Measurable fun x : Curve × HField => x.1.through S := measurable_fst.comp hf
  have hthin : ThinTrace (μ.map Prod.fst) := by
    have e : μ.map Prod.fst = ((paired q w).map Prod.fst).map fun c => c.through S := by
      rw [hfst, Measure.map_map (Lib.N37_3.measurable_through hS) measurable_fst]; rfl
    rw [e]
    exact thin_through _ S hS (trace_through S) (hThin q hq hq4 w hw.1 hw)
  have hjm : Measurable fun p : Curve × ℂ => flowMean q w p.1 p.2 :=
    (hMeas q hq hq4).comp (measurable_const.prodMk measurable_id)
  obtain ⟨h1, h2⟩ := hOff q hq hq4 w hw S hS inferInstance
  have hM : OffMean μ (flowMean q w) := ⟨hjm, h1, h2⟩
  have hint := mean_integrable q hq hq4 w hw.1 hw μ hsnd hthin _ hM
  have hid := mean_identity q hq hq4 w hw.1 hw μ hsnd hthin _ hM hint
  have hkey : ∀ φ : HTest, ∀ᵐ c ∂μ.map Prod.fst, ∫ u, cis (u φ) ∂μ.condKernel c =
      charGaussian (regular hWin (flowMean q w c) φ) (greenCov (points hWin \ pt ⁻¹' c.trace) φ φ) := fun φ => by
    filter_upwards [hGauss q hq hq4 w hw S hS inferInstance φ, hid φ, hint] with c a b d
    rw [a, b, Lib.N25_2.regular_apply d]
  have hae : ∀ᵐ c ∂(paired q w).map (fun x => x.1.through S), LocallyIntegrableOn (flowMean q w c) (points hWin) ∧
      Harmonic (points hWin \ pt ⁻¹' c.trace) (flowMean q w c) := by
    rw [← hfst]
    exact hint.and h1
  have hae' := ae_of_ae_map hthr.aemeasurable hae
  exact ⟨Lib.N78_KmvR.measurable_regular hjm, hae', fun φ F hF => setIntegral_stop hS φ (hkey φ) hF⟩

end IGBlueprint.E3
