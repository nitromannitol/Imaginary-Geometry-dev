import IGBlueprint.OutwardAssertions
import IGBlueprint.Lib.N4_5I

/-! The full chronological real record assertion, including the finite
terminal contact, is Borel on the actual canonical directed curves. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1RecordsBorel

open N4_5I
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The exact frozen record condition uses closed time pairs and hence
also includes the two endpoints of the curve. -/
theorem recordsOnly_iff (c : Curve) :
    Outward.recordsOnly c ↔ ∀ n m : ℕ, ¬ ∃ z ∈ Kn n, (c.run z.1,c.run z.2)∈Cr m := by
  constructor
  · rintro hr n m ⟨z,⟨⟨hu,hv⟩,hgap⟩,⟨⟨x,y⟩,⟨hmul,habs,hbound⟩,he⟩⟩
    have hpos : (0:ℝ)<1/((m:ℝ)+1) := by positivity
    have hxy : 0<x*y := hpos.trans_le hmul
    have hlt : z.1<z.2 := by
      change z.1+1/((n:ℝ)+1)≤z.2 at hgap
      linarith [show (0:ℝ)<1/((n:ℝ)+1) by positivity]
    simp only [Prod.mk.injEq] at he
    rcases (mul_pos_iff.mp hxy) with h|h
    · have hh := hr .right z.1 hu z.2 hv hlt x (by simpa [Side.ray,Side.sign] using h.1)
        y (by simpa [Side.ray,Side.sign] using h.2) he.1.symm he.2.symm
      exact (not_lt_of_ge habs) hh
    · have hh := hr .left z.1 hu z.2 hv hlt x (by simpa [Side.ray,Side.sign] using h.1)
        y (by simpa [Side.ray,Side.sign] using h.2) he.1.symm he.2.symm
      exact (not_lt_of_ge habs) hh
  · intro h s u hu v hv huv x hx y hy hxu hyv
    by_contra! hle
    have hxy : 0<x*y := by
      cases s
      · exact mul_pos_of_neg_of_neg (by simpa [Side.ray,Side.sign] using hx) (by simpa [Side.ray,Side.sign] using hy)
      · exact mul_pos (by simpa [Side.ray,Side.sign] using hx) (by simpa [Side.ray,Side.sign] using hy)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.2 huv)
    obtain ⟨m₁,hm₁⟩ := exists_nat_one_div_lt hxy
    obtain ⟨m₂,hm₂⟩ := exists_nat_ge |x|
    let m := max m₁ m₂
    have h₁ : 1/((m:ℝ)+1)≤1/((m₁:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)
    have h₂ : (m₂:ℝ) ≤ m := by exact_mod_cast le_max_right _ _
    refine h n m ⟨(u,v),⟨⟨hu,hv⟩,by change u+1/((n:ℝ)+1)≤v; linarith⟩,
      ⟨(x,y),⟨h₁.trans hm₁.le,hle,by change |x|≤(m:ℝ)+1;linarith⟩,?_⟩⟩
    simp only [hxu,hyv]

/-- Measurability of the literal frozen predicate, not just interior
record tests. -/
theorem measurableSet_recordsOnly : MeasurableSet {c : Curve | Outward.recordsOnly c} := by
  have he : {c : Curve | Outward.recordsOnly c} =
      ⋂ n : ℕ, ⋂ m : ℕ, {c : Curve | ∃ z∈Kn n,(c.run z.1,c.run z.2)∈Cr m}ᶜ := by
    ext c
    simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff,recordsOnly_iff]
  rw [he]
  exact MeasurableSet.iInter fun n=>MeasurableSet.iInter fun m=>
    (meas_exists (isCompact_Kn n) (isClosed_Cr m)).compl

end IGBlueprint.Lib.N42_1RecordsBorel

#print axioms IGBlueprint.Lib.N42_1RecordsBorel.recordsOnly_iff
#print axioms IGBlueprint.Lib.N42_1RecordsBorel.measurableSet_recordsOnly
