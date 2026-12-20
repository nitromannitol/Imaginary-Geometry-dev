import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Group.Measure

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- Counting intensity on the lifted driver is invariant under changing
its integer origin by a measurable function of the entrance sample. -/
theorem count_reindex {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [SigmaFinite Q]
    {j : Ω→ℤ} (hj : Measurable j) :
    (Q.prod Measure.count).map (fun x : Ω×ℤ=>(x.1,x.2+j x.1))=Q.prod Measure.count := by
  have hm : Measurable (fun x : Ω×ℤ=>(x.1,x.2+j x.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hj.comp measurable_fst))
  ext S hS
  rw [Measure.map_apply hm hS,Measure.prod_apply (hm hS),Measure.prod_apply hS]
  apply lintegral_congr
  intro x
  have hs : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hS
  have he := congrArg (fun μ : Measure ℤ=>μ (Prod.mk x ⁻¹' S))
    (measurePreserving_add_right Measure.count (j x)).map_eq
  have hm' : Measurable (fun u : ℤ=>u+j x) := measurable_id.add_const _
  rw [Measure.map_apply hm' hs] at he
  exact he

end IGBlueprint.Lib.N22_1
