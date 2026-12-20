import IGBlueprint.Lib.N25_2GffLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- The actual full proper field marginal is the prescribed law. -/
theorem proper_field_marginal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {F : Ω→Fld U} {m : ℂ→ℝ} (hm : LocallyIntegrableOn m (points U))
    (hU : ZBAdmissible U) (hF : GFF P F m) : P.map F=gffLaw U m := by
  obtain ⟨_,hFm,hZ⟩ := (gff_iff hm).1 hF
  have hEq := hZ.map_eq (isZeroBoundaryGFF_gffLaw hU hm)
  have hAdd := measurable_add_fld (regular U m)
  have he := congrArg (fun μ : Measure (Fld U)=>μ.map (fun g=>g+regular U m)) hEq
  have hSub : Measurable (fun ω=>F ω-regular U m) := (measurable_sub_fld _).comp hFm
  rw [Measure.map_map hAdd hSub,
    Measure.map_map hAdd (measurable_sub_fld _)] at he
  simp only [Function.comp_def,sub_add_cancel] at he
  change P.map F=(gffLaw U m).map id at he
  simpa only [Measure.map_id] using he

end IGBlueprint.Lib.N22_1
