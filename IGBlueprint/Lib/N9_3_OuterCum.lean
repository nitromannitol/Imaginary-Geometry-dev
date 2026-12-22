import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N9_3_RightCum

/-! 9.3/24. The cumulative weight on the outer side stays below the wall bound. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem OuterCum {k B : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hg : N7_3Geometry.CursorGeom k s u h c) (hd : c.done = false)
    (hb : ∀ t : ℝ, 0 ≤ t → |u.val t| ≤ B) :
    ∀ t : ℝ, 0 ≤ t → c.w.cum s t ≤ B := by
  intro t ht
  obtain ⟨y, α, _, _, _, _, _, _, _, _, _, _, hfwd, _, hmono, hoff, _⟩ := hg.chart_spec hd
  set g : ℝ → ℝ := fun r => s.sign * (value (c.chart (realPt (s.sign * r)))).re with hgd
  have hsq : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have habs : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
  have hmem : ∀ r : ℝ, 0 < r → s.sign * r ∈ s.ray := fun r hr => by
    show 0 < s.sign * (s.sign * r)
    rw [← mul_assoc, hsq, one_mul]; exact hr
  have hg_abs : ∀ r : ℝ, 0 < r → |(value (c.chart (realPt (s.sign * r)))).re| = g r := by
    intro r hr
    obtain ⟨x, hx, hxe⟩ := hfwd (s.sign * r) (hmem r hr)
    have hv : (value (c.chart (realPt (s.sign * r)))).re = x := by
      rw [← hxe]; exact Complex.ofReal_re x
    have hxpos : 0 < s.sign * x := hx
    simp only [hgd, hv]
    rw [← abs_of_pos hxpos, abs_mul, habs, one_mul]
  set S : Set ℝ := Ioi 0 ∩ g ⁻¹' {x | x ∈ u.steps.map Prod.fst} with hS
  have hSfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := g) ?_ (hmono.injOn.mono inter_subset_left)
    exact (u.steps.map Prod.fst).finite_toSet.subset (by rintro _ ⟨r, hr, rfl⟩; exact hr.2)
  have hav : ∀ᶠ r in 𝓝[>] t, r ∉ S ∩ Ioi t :=
    nhdsWithin_le_nhds ((hSfin.inter_of_left _).isClosed.isOpen_compl.mem_nhds
      fun h => lt_irrefl t h.2)
  obtain ⟨r, hr1, hr2, hr3⟩ :=
    ((RightCum c.w s t).and (hav.and self_mem_nhdsWithin)).exists
  have hr0 : 0 < r := lt_of_le_of_lt ht hr3
  have hrn : g r ∉ u.steps.map Prod.fst := fun h => hr2 ⟨⟨hr0, h⟩, hr3⟩
  have h1 := hoff (s.sign * r) (hmem r hr0) (by rw [hg_abs r hr0]; exact hrn)
  rw [hg_abs r hr0, abs_mul, habs, one_mul, abs_of_pos hr0] at h1
  have hg0 : 0 ≤ g r := by rw [← hg_abs r hr0]; exact abs_nonneg _
  rw [← hr1, h1]
  have := (le_abs_self _).trans (hb (g r) hg0)
  linarith

end IGBlueprint.Lib.N9_3
