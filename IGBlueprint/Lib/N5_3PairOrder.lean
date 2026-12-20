import IGBlueprint.Lib.N5_3SampledOrder

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

private theorem given_rectangle {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K)
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.map (fun z => (F z,G z)) (A ×ˢ B) = ∫⁻ x in A, K x B ∂P.map F := by
  obtain ⟨κ,hκ,hK,hlaw⟩ := N1_1.map_pair_eq_compProd h
  rw [hlaw,Measure.compProd_apply_prod hA hB]
  exact lintegral_congr_ae (ae_restrict_of_ae (hK.mono fun x hx => congrArg (fun m : Measure Y => m B) hx))

/-- Equality of the two holder rectangles determines the complete pair law
for the two reconstructed paths. -/
theorem sampled_pair_eq_of {k b : ℝ} {w v : Word}
    (hk : ordinary k) (hw : w.legal) (hv : v.legal)
    {F G : Curve × HField → Curve}
    (hF : Given (paired k w) Prod.fst F (holderDraw k v .right b))
    (hG : Given (paired k v) Prod.fst G (holderDraw k w .left b))
    (hrect : ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
      (∫⁻ c in A, holderDraw k v .right b c B ∂chordal k w) =
        ∫⁻ c in B, holderDraw k w .left b c A ∂chordal k v) :
    (paired k w).map (fun z => (z.1,F z)) =
      (paired k v).map (fun z => (G z,z.1)) := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hv.1
  haveI : IsProbabilityMeasure ((paired k w).map (fun z => (z.1,F z))) :=
    (Measure.isProbabilityMeasure_map_iff (hF.1.prodMk hF.2.1)).2 inferInstance
  apply Measure.ext_prod
  intro A B hA hB
  rw [given_rectangle hF hA hB,N4_5ZT.paired_fst hk.1 hw.1,hrect hA hB]
  rw [←N4_5ZT.paired_fst hk.1 hv.1,←given_rectangle hG hB hA]
  rw [Measure.map_apply_of_aemeasurable (hG.1.prodMk hG.2.1) (hB.prod hA),
    Measure.map_apply_of_aemeasurable (hG.2.1.prodMk hG.1) (hA.prod hB)]
  congr 1
  ext z
  exact and_comm

/-- A common pair with the two holder conditionals yields the rectangle identity. -/
theorem rectangle_of_holder_conditionals {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k b : ℝ} {w v : Word}
    (hk : ordinary k) (hw : w.legal) (hv : v.legal) (hb : -2 < b)
    {X Y : Ω → Curve} (hX : HasLawOn P X (chordal k w))
    (hY : HasLawOn P Y (chordal k v))
    (hC : Conditional P X Y (HolderLaw k v .right b))
    (hD : Conditional P Y X (HolderLaw k w .left b))
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k v .right b c B ∂chordal k w) =
      ∫⁻ c in B, holderDraw k w .left b c A ∂chordal k v := by
  obtain ⟨K,hK,hKlaw⟩ := hC
  obtain ⟨L,hL,hLlaw⟩ := hD
  have hgX := ae_ordinary_holder hk hw .right
  have hgY := ae_ordinary_holder hk hv .left
  rw [←hX.2] at hgX
  rw [←hY.2] at hgY
  have hF : Given P X Y (holderDraw k v .right b) := by
    refine N20_0.given_kernel_congr hK ?_
    filter_upwards [hgX,hKlaw] with c hc hKc
    exact holder_unique hk hv hb hc.1 hc.2 hKc (holderDraw_spec hk hv hb hc.1 hc.2)
  have hG : Given P Y X (holderDraw k w .left b) := by
    refine N20_0.given_kernel_congr hL ?_
    filter_upwards [hgY,hLlaw] with c hc hLc
    exact holder_unique hk hw hb hc.1 hc.2 hLc (holderDraw_spec hk hw hb hc.1 hc.2)
  rw [←hX.2,←hY.2,←given_rectangle hF hA hB,←given_rectangle hG hB hA]
  rw [Measure.map_apply_of_aemeasurable (hF.1.prodMk hF.2.1) (hA.prod hB),
    Measure.map_apply_of_aemeasurable (hG.1.prodMk hG.2.1) (hB.prod hA)]
  congr 1
  ext z
  exact and_comm

end IGBlueprint.Lib.N5_3
