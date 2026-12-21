import IGBlueprint.Lib.N30_2RecordedMean
import IGBlueprint.Lib.N25_5BankChartCode
import IGBlueprint.Lib.N21_2Anchor

/-! A marked proper observation with its original GreenGiven law
supplies the literal centered SplitMean required for the two
applications of 25.5. The observed mean is reconstructed on its
own sigma algebra before any later union selection. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5IndividualSplit
open LQGMetric

theorem greenGiven_center {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Window} {G : MeasurableSpace Ω}
    {h M : Ω→Fld U} {A : Ω→Set ℂ} (hG : G≤mΩ)
    (hh : AEMeasurable h P) (hLaw : GreenGiven P G h M A) :
    GreenGiven P G (fun ω=>h ω-M ω) (fun _=>0) A := by
  obtain ⟨hM,hKnown,hChar⟩ := hLaw
  obtain ⟨M',hM',hEq⟩ := N30_2RecordedMean.exists_measurable_of_recorded
    (show Recorded P G M from ⟨hM,hKnown⟩)
  refine ⟨aemeasurable_const,?_,?_⟩
  · intro B hB
    by_cases hb : (0:Fld U)∈B
    · exact ⟨univ,MeasurableSet.univ,ae_of_all _ fun _=>by simp [hb]⟩
    · exact ⟨∅,MeasurableSet.empty,ae_of_all _ fun _=>by simp [hb]⟩
  · intro φ
    let f (ω : Ω) := cis (h ω φ)
    let q (ω : Ω) := cis (-(M ω φ))
    have hcis : Continuous (fun t : ℝ=>cis t) := by unfold cis;fun_prop
    have hmφ : Measurable (fun T : Fld U=>T φ) := measurable_distOn_apply φ
    have hf : AEStronglyMeasurable f P :=
      (hcis.measurable.comp_aemeasurable (hmφ.comp_aemeasurable hh)).aestronglyMeasurable
    have hq : AEStronglyMeasurable[G] q P := by
      have hm : Measurable[G] (fun ω=>cis (-(M' ω φ))) :=
        hcis.measurable.comp ((hmφ.comp hM').neg)
      exact hm.aestronglyMeasurable.congr (hEq.mono fun ω h=>by simp [q,h])
    have hq' := hq.mono hG
    have hnorm (t : ℝ) : ‖cis t‖=1 := by unfold cis;rw [Complex.norm_exp_ofReal_mul_I]
    have hfI : Integrable f P := Integrable.of_bound hf 1 (ae_of_all _ fun ω=>by simp [f,hnorm])
    have hF : Integrable (fun ω=>(ContinuousLinearMap.mul ℝ ℂ) (f ω) (q ω)) P := by
      apply Integrable.of_bound _ 1 (ae_of_all _ fun ω=>by
        simp [ContinuousLinearMap.mul_apply',f,q,norm_mul,hnorm])
      simpa only [ContinuousLinearMap.mul_apply'] using hf.mul hq'
    have hFun : (fun ω=>cis ((h ω-M ω) φ))=
        fun ω=>(ContinuousLinearMap.mul ℝ ℂ) (f ω) (q ω) := by
      funext ω
      simp only [ContinuousLinearMap.mul_apply',f,q]
      rw [show (h ω-M ω) φ=h ω φ-M ω φ from rfl,sub_eq_add_neg,N21_2.cis_add]
    rw [hFun]
    have hpull := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ) hq hF hfI
    filter_upwards [hpull,hChar φ] with ω h₁ h₂
    rw [h₁]
    change (condExp G P f ω)*q ω=_
    change condExp G P f ω=charGaussian (M ω φ) (greenCov (A ω) φ φ) at h₂
    rw [h₂]
    unfold q charGaussian cis
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The actual proper gauge is absolute. There is no missing turn
of the known individual mean in the two-split comparison. -/
theorem splitMean_of_marked_greenGiven {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {b : Background} {G : MeasurableSpace Ω}
    {h M : Ω→Fld b.U} {A : Ω→Window} (hG : G≤mΩ) (hAbs : b.gauge=.absolute)
    (hA : Recorded P G A) (hh : AEMeasurable h P)
    (hHarm : ∀ᵐ ω∂P,HarmonicDist (M ω) (points (A ω)))
    (hLaw : GreenGiven P G h M (points∘A)) :
    SplitMean b P G h A M := by
  refine ⟨hA,hLaw.1,?_,hHarm,greenGiven_center hG hh hLaw⟩
  rw [hAbs]
  exact ⟨hLaw.1,hLaw.2.1⟩

end IGBlueprint.Lib.N27_5IndividualSplit

#print axioms IGBlueprint.Lib.N27_5IndividualSplit.greenGiven_center
#print axioms IGBlueprint.Lib.N27_5IndividualSplit.splitMean_of_marked_greenGiven
