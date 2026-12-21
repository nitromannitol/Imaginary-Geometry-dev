import IGBlueprint.Lib.N27_5MovingSegment
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N29_2ChartInverse
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The deterministic chart of each eligible past has a joint
Borel field reader. The geometric good-record predicate need not
itself be Borel to extend the selected reader to ambient records. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5MovingFieldRead

/-- The family field read of the varying eligible charts follows
from the concrete inverse and the exact joint conformal push of
tests. -/
theorem measurable_family_read {Ω : Type} [MeasurableSpace Ω]
    {U V : Window} {T : Ω→ℂ→ℂ} {b : Ω→ℂ→ℝ}
    (hd : ∀ y,DifferentiableOn ℂ (T y) (points V))
    (hi : ∀ y,InjOn (T y) (points V))
    (hm : ∀ y,MapsTo (T y) (points V) (points U))
    (hb : ∀ y,ContinuousOn (b y) (points V))
    (hT : ∀ z∈points V,Measurable fun y=>T y z)
    (hB : Measurable (fun p : Ω×ℂ=>b p.1 p.2)) :
    Measurable (fun p : Ω×Fld U=>pullAdd V (T p.1) (b p.1) p.2) := by
  let G (y : Ω) := Function.invFunOn (T y) (points V)
  have hInv (z : ℂ) : Measurable fun y=>G y z :=
    N29_2.measurable_invFunOn_chart (fun y=>(hd y).continuousOn) hi hT z
  have hDom (z : ℂ) : MeasurableSet {y | z∈T y '' points V} := by
    have h := N29_2.measurableSet_mem_chartImage_inter_closed
      (fun y=>(hd y).continuousOn) hT isClosed_univ z
    simpa only [inter_univ] using h
  exact N4_6FieldRandom.measurable_pullAdd_family hd hi hm hb
    (fun y z hz=>(hi y).leftInvOn_invFunOn hz) hDom hInv hB

/-- Extend the exact jointly Borel field read from the geometrically
eligible subtype to all ambient records, with no change on any
eligible record and no assumption about the complexity of its
geometric membership predicate. -/
theorem exists_field_reader {Ω : Type} [MeasurableSpace Ω]
    {U V : Window} {T : Ω→ℂ→ℂ} {b : Ω→ℂ→ℝ} (S : Set Ω)
    (hd : ∀ y∈S,DifferentiableOn ℂ (T y) (points V))
    (hi : ∀ y∈S,InjOn (T y) (points V))
    (hm : ∀ y∈S,MapsTo (T y) (points V) (points U))
    (hb : ∀ y∈S,ContinuousOn (b y) (points V))
    (hT : ∀ z∈points V,Measurable fun y=>T y z)
    (hB : Measurable (fun p : Ω×ℂ=>b p.1 p.2)) :
    ∃ R : Ω×Fld U→Fld V,Measurable R ∧
      ∀ y∈S,∀ h : Fld U,R (y,h)=pullAdd V (T y) (b y) h := by
  let R₀ (p : S×Fld U) := pullAdd V (T p.1) (b p.1) p.2
  have hR₀ : Measurable R₀ := measurable_family_read
    (fun y=>hd y y.2) (fun y=>hi y y.2) (fun y=>hm y y.2) (fun y=>hb y y.2)
    (fun z hz=>(hT z hz).comp measurable_subtype_coe)
    (hB.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
  let E : S×Fld U→Ω×Fld U := Prod.map Subtype.val id
  have hR₀' : Measurable[(inferInstance : MeasurableSpace (Ω×Fld U)).comap E] R₀ := by
    unfold E
    rw [MeasurableSpace.comap_prodMap,MeasurableSpace.comap_id]
    exact hR₀
  obtain ⟨R,hR,hEq⟩ := hR₀'.exists_eq_measurable_comp
  exact ⟨R,hR,fun y hy h=>(congrFun hEq (⟨y,hy⟩,h)).symm⟩

end IGBlueprint.Lib.N27_5MovingFieldRead

#print axioms IGBlueprint.Lib.N27_5MovingFieldRead.measurable_family_read
#print axioms IGBlueprint.Lib.N27_5MovingFieldRead.exists_field_reader
