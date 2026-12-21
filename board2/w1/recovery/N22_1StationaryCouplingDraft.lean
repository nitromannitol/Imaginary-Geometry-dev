import IGBlueprint.Lib.N22_1IntensityTranslate
import IGBlueprint.Lib.N22_1IntensityContract

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1

/-- A stationary initial gap sampled independently of the completed
noise gives a comparison coupling whose new center/gap marginal is
exactly Lebesgue times the stationary gap law. -/
theorem stationary_gap_coupling {Ω N : Type} [MeasurableSpace Ω] [MeasurableSpace N]
    {P : Measure Ω} [SigmaFinite P] {W : Measure N} [IsProbabilityMeasure W]
    {π : Measure ℝ} [IsProbabilityMeasure π]
    {C₀ C₁ X : Ω→ℝ} {H : Ω→N}
    (hC₀ : Measurable C₀) (hC₁ : Measurable C₁) (hX : Measurable X) (hH : Measurable H)
    (hJoint : P.map (fun x=>(C₀ x,H x))=volume.prod W)
    {b : N→ℝ} (hb : Measurable b)
    (hC : ∀ᵐ x∂P,C₁ x=C₀ x+b (H x))
    {g : N×ℝ→ℝ} (hg : Measurable g) (hπ : (W.prod π).map g=π)
    {δ : ℝ} (hclose : ∀ᵐ z∂P.prod π,|X z.1-g (H z.1,z.2)|≤δ) :
    ∃ Q : Measure (ℝ×ℝ×ℝ),
      Q.map (fun z=>(z.1,z.2.1))=P.map (fun x=>(C₁ x,X x)) ∧
      Q.map (fun z=>(z.1,z.2.2))=volume.prod π ∧
      ∀ᵐ z∂Q,|z.2.1-z.2.2|≤δ := by
  let F (z : Ω×ℝ) := (C₁ z.1,X z.1,g (H z.1,z.2))
  let Q := (P.prod π).map F
  have hF : Measurable F := (hC₁.comp measurable_fst).prodMk
    ((hX.comp measurable_fst).prodMk (hg.comp ((hH.comp measurable_fst).prodMk measurable_snd)))
  refine ⟨Q,?_,?_,?_⟩
  · rw [show Q=(P.prod π).map F from rfl,Measure.map_map (measurable_fst.prodMk measurable_snd.fst) hF]
    change (P.prod π).map ((fun x=>(C₁ x,X x))∘Prod.fst)=_
    rw [←Measure.map_map (hC₁.prodMk hX) measurable_fst,Measure.map_fst_prod]
    simp
  · rw [show Q=(P.prod π).map F from rfl,Measure.map_map (measurable_fst.prodMk measurable_snd.snd) hF]
    have he : (fun z : Ω×ℝ=>(C₁ z.1,g (H z.1,z.2)))=ᵐ[P.prod π]
        fun z=>(C₀ z.1+b (H z.1),g (H z.1,z.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hC] with z hz
      rw [hz]
    change (P.prod π).map (fun z=>(C₁ z.1,g (H z.1,z.2)))=_
    rw [Measure.map_congr he]
    let I (z : Ω×ℝ) := ((C₀ z.1,H z.1),z.2)
    have hI : Measurable I := ((hC₀.prodMk hH).comp measurable_fst).prodMk measurable_snd
    have hImap : (P.prod π).map I=(volume.prod W).prod π := by
      change (P.prod π).map (Prod.map (fun x=>(C₀ x,H x)) id)=_
      rw [←Measure.map_prod_map _ _ (hC₀.prodMk hH) measurable_id,Measure.map_id,hJoint]
    let G (z : (ℝ×N)×ℝ) := (z.1.1+b z.1.2,g (z.1.2,z.2))
    have hG : Measurable G := (measurable_fst.fst.add (hb.comp measurable_fst.snd)).prodMk
      (hg.comp (measurable_fst.snd.prodMk measurable_snd))
    change (P.prod π).map (G∘I)=_
    rw [←Measure.map_map hG hI,hImap]
    have hAssoc : ((volume.prod W).prod π).map (fun z : (ℝ×N)×ℝ=>(z.1.1,z.1.2,z.2))=
        volume.prod (W.prod π) := by
      apply Measure.ext_of_lintegral
      intro f hf
      have hm : Measurable (fun z : (ℝ×N)×ℝ=>(z.1.1,z.1.2,z.2)) :=
        measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
      rw [lintegral_map hf hm,lintegral_prod _ (hf.comp hm).aemeasurable,lintegral_prod _ hf.aemeasurable]
      rw [lintegral_prod _ ((hf.comp hm).lintegral_prod_right').aemeasurable]
      apply lintegral_congr
      intro x
      rw [lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable]
      rfl
    let J (z : ℝ×N×ℝ) := (z.1+b z.2.1,g z.2)
    have hJ : Measurable J := (measurable_fst.add (hb.comp measurable_snd.fst)).prodMk
      (hg.comp measurable_snd)
    change ((volume.prod W).prod π).map (J∘fun z=>(z.1.1,z.1.2,z.2))=_
    rw [←Measure.map_map hJ (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)),
      hAssoc,volume_translate_joint (hb.comp measurable_fst) hg,hπ]
  · exact (ae_map_iff hF.aemeasurable
      (measurableSet_le ((measurable_snd.fst.sub measurable_snd.snd).abs) measurable_const)).2 hclose

end IGBlueprint.Lib.N22_1
