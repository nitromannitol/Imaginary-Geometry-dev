import IGBlueprint.Lib.N26_3_Paired
import IGBlueprint.Lib.N26_3_Section
import IGBlueprint.Lib.N26_3_Separate

/-! 26.3: predictable admissible characters give a Borel reader of the field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem recover_of_predict {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {b : Background} {p : Seed} {h : Ω → Fld b.U}
    {Z : Ω → X} (hfit : b.fits p) (hh : HasLawOn P h b.law) (hz : AEMeasurable Z P)
    (ha : ∀ φ : Test b.U, (b.U = ⊤ → resonant p.r φ) →
      Predict P Z (fun ω => cis (h ω φ))) :
    Recovers P Z h := by
  have hH := hh.1
  refine N30_2PairLaw.recovers_field_of_pairedLaw_eq hz hH (M := id) measurable_id ?_
  have hne : (points b.U).Nonempty := hfit.2.1.nonempty
  have hr : b.U = ⊤ → 0 < p.r := fun hU => by
    have hg : b.gauge = .turns p.r := hfit.2.2 hU
    rcases hfit.1 with ⟨_, hn, _⟩ | ⟨_, _, hpl⟩
    · exact absurd hU hn
    · rw [hg] at hpl
      exact hpl
  have hsecm : MeasurableSet {w : X × Fld b.U | sectionOK b p.r w.2} := by
    by_cases hU : b.U = ⊤
    · have he : {w : X × Fld b.U | sectionOK b p.r w.2} =
          (fun w => w.2 (unitTest b.U)) ⁻¹' Ico 0 p.r := by
        ext w
        simp [sectionOK, hU]
      rw [he]
      exact ((LQGMetric.measurable_distOn_apply (unitTest b.U)).comp measurable_snd)
        measurableSet_Ico
    · have he : {w : X × Fld b.U | sectionOK b p.r w.2} = univ := by
        ext w
        simp [sectionOK, hU]
      rw [he]
      exact MeasurableSet.univ
  have hsecP : ∀ᵐ w ∂P.map (fun ω => (Z ω, h ω)), sectionOK b p.r w.2 :=
    (ae_map_iff (hz.prodMk hH) hsecm).2 (ae_section hfit hh)
  have hL : ∀ᵐ q ∂N30_2PairLaw.pairedLaw P Z h, sectionOK b p.r q.2.1 := by
    have h1 := hsecP
    rw [← N30_2PairLaw.pairedLaw_fst hz hH] at h1
    have hπ : Measurable (fun q : X × (Fld b.U × Fld b.U) => (q.1, q.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact ae_of_ae_map hπ.aemeasurable h1
  have hR : ∀ᵐ q ∂N30_2PairLaw.pairedLaw P Z h, sectionOK b p.r q.2.2 := by
    have h1 := hsecP
    rw [← N30_2PairLaw.pairedLaw_snd hz hH] at h1
    have hπ : Measurable (fun q : X × (Fld b.U × Fld b.U) => (q.1, q.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact ae_of_ae_map hπ.aemeasurable h1
  refine ae_fields (P := N30_2PairLaw.pairedLaw P Z h) (b := b) (r := p.r)
    (M := fun q => q.2.1) (N := fun q => q.2.2) hne hr hL hR fun φ hφ => ?_
  have hf : Measurable (fun g : Fld b.U => cis (g φ)) := by
    unfold cis
    exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
      (LQGMetric.measurable_distOn_apply φ)
  exact paired_agree hz hH hf (fun g => (Complex.norm_exp_ofReal_mul_I _).le) (ha φ hφ)

end IGBlueprint.Lib.N26_3
