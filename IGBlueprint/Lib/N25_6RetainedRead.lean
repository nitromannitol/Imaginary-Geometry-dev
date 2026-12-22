import IGBlueprint.Lib.N25_6RetainedFiber
import IGBlueprint.Lib.N25_6Tested

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint

/-- A chart read on the proper conditional sample agrees with a read
of its retained data. The corresponding absolute sample can have a
larger field and an uncut continuation, as long as its read gives the
same retained observation almost surely. -/
theorem tested_of_retained_read {X Y R : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace R]
    {P : Measure X} {Q : Measure Y} {r : X→R} {s : Y→R}
    (hr : Measurable r) (hs : Measurable s)
    (hEq : Equivalent (P.map r) (Q.map s))
    (o : Opening) (N : Nest) (k : ℝ)
    {F : X→Curve×Fld N.middle.inside} {G : Y→Curve×Fld N.middle.inside}
    {T : R→Curve×Fld N.middle.inside}
    (hT : AEMeasurable T (Q.map s)) (hF : F=ᵐ[P]T∘r) (hG : G=ᵐ[Q]T∘s)
    (hTest : o.tested N k (Q.map G)) : o.tested N k (P.map F) := by
  have hT' : AEMeasurable T (P.map r) := hT.mono_ac hEq.1
  have h₁ : P.map F=(P.map r).map T := by
    rw [Measure.map_congr hF,AEMeasurable.map_map_of_aemeasurable hT' hr.aemeasurable]
  have h₂ : Q.map G=(Q.map s).map T := by
    rw [Measure.map_congr hG,AEMeasurable.map_map_of_aemeasurable hT hs.aemeasurable]
  apply tested_equiv hTest
  rw [h₁,h₂,Measure.map_congr hT.ae_eq_mk,Measure.map_congr (hEq.1.ae_le hT.ae_eq_mk)]
  exact ⟨hEq.1.map hT.measurable_mk,hEq.2.map hT.measurable_mk⟩

end IGBlueprint.Lib.N25_6
