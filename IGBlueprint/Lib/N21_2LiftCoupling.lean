import IGBlueprint.Lib.N21_2
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import LQGMetric.Field.StandardBorelRange

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace IGBlueprint.Lib.N21_2

/-- A coupling with an observed quantity can be realized on the
original experiment by disintegrating only its field coordinate. -/
theorem lift_coupling {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Nonempty B] [StandardBorelSpace B] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Measure (A × B)} [IsProbabilityMeasure T] {a : Ω→A}
    (ha : AEMeasurable a P) (hT : T.map Prod.fst=P.map a) :
    ∃ Q : Measure (Ω × B),IsProbabilityMeasure Q ∧ Q.map Prod.fst=P ∧
      Q.map (fun x=>(a x.1,x.2))=T := by
  let am := ha.mk a
  have ham := ha.measurable_mk
  let κ := T.condKernel
  let Q := P ⊗ₘ κ.comap am ham
  have hfst : Q.map Prod.fst=P := Measure.fst_compProd _ _
  have hmap : Q.map (fun x=>(am x.1,x.2))=T := by
    ext S hS
    have hM : Measurable (fun x : Ω × B=>(am x.1,x.2)) := (ham.comp measurable_fst).prodMk measurable_snd
    have hS' : MeasurableSet ((fun x : Ω × B=>(am x.1,x.2)) ⁻¹' S) :=
      ((ham.comp measurable_fst).prodMk measurable_snd) hS
    change ((P ⊗ₘ κ.comap am ham).map (fun x : Ω × B=>(am x.1,x.2))) S=T S
    rw [Measure.map_apply hM hS,
      Measure.compProd_apply hS',← T.disintegrate κ,Measure.compProd_apply hS]
    have hm : Measurable (fun x : A=>κ x (Prod.mk x ⁻¹' S)) :=
      Kernel.measurable_kernel_prodMk_left (κ:=κ) hS
    have hμ : P.map am=T.fst := by rw [Measure.map_congr ha.ae_eq_mk.symm,← hT];rfl
    rw [← hμ,lintegral_map hm ham]
    apply lintegral_congr
    intro x
    rfl
  refine ⟨Q,by dsimp [Q];infer_instance,hfst,?_⟩
  have he : ∀ᵐ x∂Q,a x.1=am x.1 := by
    have h : ∀ᵐ ω∂Q.map Prod.fst,a ω=am ω := hfst.symm ▸ ha.ae_eq_mk
    exact ae_of_ae_map (f:=Prod.fst) measurable_fst.aemeasurable h
  rw [Measure.map_congr (he.mono fun x hx=>by rw [hx]),hmap]

end IGBlueprint.Lib.N21_2
