import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.N5_3HolderUnique
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.S04Path
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- A measurable reconstruction may read both the conditioning observation
and the conditional field. Its law given the observation is the corresponding
pointwise image of the conditional field law. -/
theorem given_dependent_output {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} (hF : Measurable F) {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {T : X × Y → Z} (hT : Measurable T) :
    Given P F (fun ω => T (F ω,G ω)) (fun x => (K x).map (fun y => T (x,y))) := by
  obtain ⟨κ,hκ,hκK,hκlaw⟩ := N1_1.map_pair_eq_compProd hG
  letI := hκ
  let η : Kernel X Z := (Kernel.id ×ₖ κ).map T
  have hη (x : X) : η x = (κ x).map (fun y => T (x,y)) := by
    rw [show η = (Kernel.id ×ₖ κ).map T from rfl,Kernel.map_apply _ hT,
      Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hT measurable_prodMk_left]
    rfl
  have hm (x : X) : Measurable (fun y : Y => T (x,y)) :=
    hT.comp measurable_prodMk_left
  have hprob (x : X) : IsProbabilityMeasure (η x) := by
    rw [hη]
    exact (Measure.isProbabilityMeasure_map_iff (hm x).aemeasurable).2 inferInstance
  have hGiven : Given P F (fun ω => T (F ω,G ω)) η := by
    refine ⟨hF.aemeasurable,hT.comp_aemeasurable (hF.aemeasurable.prodMk hG.2.1),
      η.measurable.aemeasurable,ae_of_all _ hprob,?_⟩
    intro A B hA hB
    let S := {p : X × Y | p.1 ∈ A ∧ T p ∈ B}
    have hS : MeasurableSet S := (measurable_fst hA).inter (hT hB)
    change P ((fun ω => (F ω,G ω)) ⁻¹' S) = _
    rw [← Measure.map_apply_of_aemeasurable (hF.aemeasurable.prodMk hG.2.1) hS,hκlaw,
      Measure.compProd_apply hS,← setLIntegral_map hA (η.measurable_coe hB) hF]
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,hη,Measure.map_apply (hm x) hB]
      congr 1
      ext y
      simp [S,hx]
    · rw [indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' S = ∅ := by ext y; simp [S,hx]
      rw [he,measure_empty]
  refine N20_0.given_kernel_congr hGiven ?_
  filter_upwards [hκK] with x hx
  rw [hη,hx]

/-- A jointly measurable actual pocket reconstruction gives both the
full ReadsSecond conditional law and its unique holder marginal in one
order of sampling. -/
theorem sampled_order_of {k d b : ℝ} (hk : ordinary k)
    {w v : Word} (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v)
    {side : Side} (hb : -2 < b) (hsep : side.sign*lam k-d = -side.sign*lam k*(1+b))
    {F : Curve × HField → Curve} (hFm : Measurable F)
    (hF : ∀ {c : Curve} {P : Measure HField} [IsProbabilityMeasure P],
      c.Simple ∧ halfChord c → SideThin side c → PocketFields k w c P →
      ReadsSecond k side v b c (P.map fun H => (F (c,H),shift H (-d)))) :
    Conditional (paired k w) Prod.fst (fun z => (F z,shift z.2 (-d))) (ReadsSecond k side v b) ∧
    Given (paired k w) Prod.fst F (holderDraw k v side b) := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  obtain ⟨K,hK,hfields⟩ := (n4_5 k w hk (N5_2.ready_of_legal hw)).2.1
  let T : Curve × HField → Curve × HField := fun z => (F z,shift z.2 (-d))
  have hSm : Measurable (fun H : HField => shift H (-d)) := N25_2.measurable_add_fld _
  have hTm : Measurable T := hFm.prodMk (hSm.comp measurable_snd)
  have hGiven := given_dependent_output measurable_fst hK hTm
  have hgood := ae_ordinary_holder hk hw side
  rw [←N4_5ZT.paired_fst hk.1 hw.1] at hgood
  have hReads : ∀ᵐ c ∂(paired k w).map Prod.fst,
      ReadsSecond k side v b c ((K c).map (fun H => T (c,H))) := by
    filter_upwards [hgood,hfields,hK.2.2.2.1] with c hc hP hprob
    letI := hprob
    exact hF hc.1 hc.2 hP
  have hf : Given (paired k w) Prod.fst F (fun c => ((K c).map (fun H => T (c,H))).map Prod.fst) := by
    exact N29_2.given_comp_output hGiven measurable_fst
  refine ⟨⟨_,hGiven,hReads⟩,N20_0.given_kernel_congr hf ?_⟩
  filter_upwards [hReads,hgood] with c hR hc
  exact holder_unique hk hv hb hc.1 hc.2 hR.1 (holderDraw_spec hk hv hb hc.1 hc.2)

end IGBlueprint.Lib.N5_3
