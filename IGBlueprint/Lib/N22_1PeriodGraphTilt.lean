import IGBlueprint.Lib.N22_1PeriodGraph
import IGBlueprint.Lib.N21_2NormalizeRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2

/-- A geometric graph over all absolute lifts descends to the period
quotient and survives any finite absolutely continuous retained-field
weight on the lifted sample. -/
theorem period_graph_tilt {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {Q : Measure Ω} [SigmaFinite Q] {U : Window} {r : ℝ} (hr : 0<r)
    (φ : Test U) (hφ : mass φ=1) {F : Ω→Fld U} (hF : Measurable F)
    {A : Ω→X} {g : Fld U→X} (hg : Measurable g)
    (hGraph : ∀ᵐ z∂Q.prod (Measure.count : Measure ℤ),g (shift (F z.1) ((z.2:ℝ)*r))=A z.1)
    {T : Measure (Ω×ℤ)} (hT : T≪Q.prod (Measure.count : Measure ℤ)) :
    Recovers T (fun z=>reduceField r (shift (F z.1) ((z.2:ℝ)*r))) (A∘Prod.fst) := by
  obtain ⟨hB,f,hf,hRec⟩ := period_graph_of_all_lifts hr φ hφ hF hg hGraph
  have hObs : (fun z : Ω×ℤ=>reduceField r (shift (F z.1) ((z.2:ℝ)*r)))=
      (fun x=>reduceField r (F x))∘Prod.fst := by
    funext z
    change reduceField r (shift (F z.1) ((z.2:ℝ)*r))=reduceField r (F z.1)
    symm
    exact reduce_eq_iff_window.2 ⟨z.2,rfl⟩
  rw [hObs]
  refine ⟨(hB.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mono_ac hT,f,hf,?_⟩
  exact hT.ae_le (Measure.quasiMeasurePreserving_fst.ae hRec)

end IGBlueprint.Lib.N22_1
