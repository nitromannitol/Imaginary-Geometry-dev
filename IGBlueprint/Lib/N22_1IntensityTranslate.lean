import IGBlueprint.Lib.N22_1UnpinnedLaw

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1

/-- Translating a Lebesgue center by an arbitrary function of the
independent noise leaves the joint intensity of the center and any
function of that noise equal to the corresponding product. -/
theorem volume_translate_joint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure X} [IsProbabilityMeasure Q] {b : X→ℝ} {g : X→Y}
    (hb : Measurable b) (hg : Measurable g) :
    ((volume : Measure ℝ).prod Q).map (fun x=>(x.1+b x.2,g x.2))=
      volume.prod (Q.map g) := by
  let F (x : ℝ×X) := (x.1+b x.2,g x.2)
  have hF : Measurable F := (measurable_fst.add (hb.comp measurable_snd)).prodMk (hg.comp measurable_snd)
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply hF (hA.prod hB),Measure.prod_apply_symm (hF (hA.prod hB))]
  have h (x : X) : volume ((fun y=>(y,x)) ⁻¹' (F ⁻¹' (A×ˢ B)))=
      (g ⁻¹' B).indicator (fun _=>volume A) x := by
    by_cases hx:g x∈B
    · have he : (fun y=>(y,x)) ⁻¹' (F ⁻¹' (A×ˢ B))=(fun y : ℝ=>y+b x) ⁻¹' A := by
        ext y;simp [F,hx]
      rw [he,indicator_of_mem (show x∈g ⁻¹' B from hx)]
      exact (measurePreserving_add_right volume (b x)).measure_preimage hA.nullMeasurableSet
    · have he : (fun y=>(y,x)) ⁻¹' (F ⁻¹' (A×ˢ B))=∅ := by ext y;simp [F,hx]
      rw [he,measure_empty,indicator_of_notMem (show x∉g ⁻¹' B from hx)]
  simp_rw [h]
  rw [lintegral_indicator (hg hB),lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Measure.map_apply hg hB]

end IGBlueprint.Lib.N22_1
