import IGBlueprint.OutwardAssertions
import IGBlueprint.Lib.N4_5I

/-! The complete infinite-lifetime strand has the literal full record
order. Its initial and terminal endpoints cannot be nonzero real
contacts, so the verified interior record assertion covers them too. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N42_1InfiniteGeometry

/-- Exact chronological records of any rooted simple chord to infinity. -/
theorem records_of_root_pole {a : Curve} (h0 : a.start=realPt 0) (h1 : a.finish=pole)
    (h : N4_5D.Rec a) : Outward.recordsOnly a := by
  intro s u hu v hv huv x hx y hy hxu hyv
  have hu0 : 0<u := by
    apply lt_of_le_of_ne hu.1
    intro he
    have hx0 : x=0 := N61_1.realPt_injective (hxu.symm.trans (by rw [←he];exact h0))
    simp [hx0,Side.ray] at hx
  have hv1 : v<1 := by
    apply lt_of_le_of_ne hv.2
    intro he
    have he' : realPt y=pole := hyv.symm.trans (by rw [he];exact h1)
    exact OnePoint.coe_ne_infty _ he'
  have hxy : 0<x*y := by
    cases s
    · exact mul_pos_of_neg_of_neg (by simpa [Side.ray,Side.sign] using hx) (by simpa [Side.ray,Side.sign] using hy)
    · exact mul_pos (by simpa [Side.ray,Side.sign] using hx) (by simpa [Side.ray,Side.sign] using hy)
  exact h u v x y hu0 huv hv1 hxu hyv hxy

/-- Geometry of the full live chord uses the existing verified path law. -/
theorem infinite_geometry {a : Stage} (hg : a.generated) (hs : SimpleStage a) (hl : a.life=⊤) :
    a.path.start=realPt 0 ∧ a.path.finish=pole ∧ a.path.trace⊆closure half ∧
      a.path.Simple ∧ Outward.recordsOnly a.path := by
  obtain ⟨hs,h0,h1,htr,hr⟩ := N4_5I.path_good hg hs hl
  exact ⟨h0,h1,htr,hs,records_of_root_pole h0 h1 hr⟩

end IGBlueprint.Lib.N42_1InfiniteGeometry

#print axioms IGBlueprint.Lib.N42_1InfiniteGeometry.records_of_root_pole
#print axioms IGBlueprint.Lib.N42_1InfiniteGeometry.infinite_geometry
