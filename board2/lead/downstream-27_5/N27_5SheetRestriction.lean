import IGBlueprint.Lib.N27_5Sheet

/-! The local field kept by the ordinary helper experiment is exactly
the restriction of the sheet field in the original frozen assertion. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N27_5SheetRestriction
open N27_5Sheet N25_2

/-- Applying the physical insertion before or after a further nested
restriction gives the same actual distribution. -/
theorem sheet_field_restrict {U O V : Window} {l : Sheet} (hl : l.«over» O)
    (hO : O≤U) (hV : V≤O) (p : Seed) (h : Fld U) :
    restrictField V (l.field O p h)=l.field V p h := by
  have hloc := (insertion_continuous hl p).locallyIntegrableOn O.isOpen.measurableSet
  unfold Sheet.field
  rw [N4_1.restrictField_add hV,N4_1.restrictField_regular hV hloc,
    restrictField_eq hV,restrictField_eq hO,restrictField_eq (hV.trans hO),
    restrictDist_restrictDist hV hO]

/-- Equality of the actual sheet fields on the original comparison
window gives equality of each smaller retained physical read,
for arbitrary couplings and any choice of the two source periods. -/
theorem equal_sheet_restrictions {U U' O V : Window} {l j : Sheet}
    (hl : l.«over» O) (hj : j.«over» O) (hO : O≤U) (hO' : O≤U') (hV : V≤O)
    (p q : Seed) {h : Fld U} {g : Fld U'} (he : l.field O p h=j.field O q g) :
    l.field V p h=j.field V q g := by
  rw [←sheet_field_restrict hl hO hV p h,←sheet_field_restrict hj hO' hV q g,he]

end IGBlueprint.Lib.N27_5SheetRestriction

#print axioms IGBlueprint.Lib.N27_5SheetRestriction.sheet_field_restrict
#print axioms IGBlueprint.Lib.N27_5SheetRestriction.equal_sheet_restrictions
