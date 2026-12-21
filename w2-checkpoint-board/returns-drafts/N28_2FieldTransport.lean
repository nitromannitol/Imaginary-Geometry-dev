import IGBlueprint.Lib.N28_2SheetGerm
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_4SubwindowField

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A sheet field restricts exactly to its single-valued insertion on
any smaller observation window. -/
theorem restrict_sheet_field {U O W : Window} {l : Sheet} {p : Seed}
    (hO : O ≤ U) (hW : W ≤ O) (hl : l.«over» O) (h : Fld U) :
    restrictField W (l.field O p h) = l.field W p h := by
  have hi : ContinuousOn (l.insertion p) (points O) := by
    unfold Sheet.insertion
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hl.1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hl.1.continuousOn))
  unfold Sheet.field
  rw [N4_1.restrictField_add hW,N5_4.restrict_restrict hW hO,
    N4_1.restrictField_regular hW (hi.locallyIntegrableOn O.isOpen.measurableSet)]

/-- The gate coordinate field reads only the given physical
restriction, whenever its entire conformal cap maps into it. -/
theorem coordField_restrict_window {U O V : Window} (hO : O ≤ U)
    {f : ℂ → ℂ} {a : ℂ → ℝ} (k : ℝ)
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points O)) (ha : ContinuousOn a (points V)) (h : Fld U) :
    coordField V f a k (restrictField O h) = coordField V f a k h := by
  unfold coordField
  rw [← N21_2.pullAdd_id_restrict hO,
    N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hO continuousOn_const
      hd hi hm (continuousOn_const.mul ha)]
  simp

/-- A realized gate on a smaller physical observation window is
also a realized gate of the original field on its larger window. -/
theorem realizedPair_of_restrict {k : ℝ} {T : GatePair → Set HField}
    {U O : Window} {h : Fld U} {a b : Passage} {s t : ℝ}
    (hO : O ≤ U) (hR : RealizedPair k T (restrictField O h) a b s t) :
    RealizedPair k T h a b s t := by
  obtain ⟨g,H,C,hg,hT,hC,hfield,hA,hB⟩ := hR
  have hCU : C.good U :=
    ⟨hC.1,hC.2.1,hC.2.2.1,hC.2.2.2.1,hC.2.2.2.2.1.mono_right hO,
      hC.2.2.2.2.2.1,hC.2.2.2.2.2.2.1,hC.2.2.2.2.2.2.2⟩
  refine ⟨g,H,C,hg,hT,hCU,?_,hA,hB⟩
  rw [coordField_restrict_window hO (chi k) hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1
    hC.2.2.2.2.2.1.1 h] at hfield
  exact hfield

/-- All non-field clauses of the two-visit rule are physical local
conditions; the realized gate is lifted by exact field restriction. -/
theorem localRule_of_restrict {k : ℝ} {T : GatePair → Set HField}
    {U O : Window} {h : Fld U} {a b : Passage} {s t : ℝ}
    (hO : O ≤ U) (hR : LocalRule k T (restrictField O h) a b s t) :
    LocalRule k T h a b s t :=
  ⟨hR.1,fun hs => ⟨realizedPair_of_restrict hO (hR.2.1 hs).1,(hR.2.1 hs).2⟩,
    hR.2.2.1,hR.2.2.2⟩

end IGBlueprint.Lib.N28_2
