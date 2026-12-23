import IGBlueprint.Lib.N77_5FinPrdPts
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N34_4_MarkedLens
import IGBlueprint.Lib.N11_4CupMap
import IGBlueprint.Lib.N15_8FinSpan

/-!
# 77.5, the product clause: a lens reads a point at countably many places

`lens_countable`: for a lens between a proper lift and its translate, the chart read in the sphere takes each value at countably many
points of the closed half-plane. This is the hypothesis of `RefStep` on the larger disk, for the use given the first path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib

/-- The places of the packed plane, with its two ends, which show one point of the sphere. -/
theorem packed_countable (q : Sph) : {u ∈ ({pt (-1)} ∪ {pt 1}) ∪ range packed | expPacked u = q}.Countable := by
  have h : {y : ℂ | pt (Complex.exp y) = q}.Countable := by
    induction q using OnePoint.rec with
    | infty => exact countable_empty.mono fun y hy => absurd hy (OnePoint.coe_ne_infty _)
    | coe z =>
      by_cases hz : z = 0
      · exact countable_empty.mono fun y hy => absurd ((OnePoint.coe_injective hy).trans hz) (Complex.exp_ne_zero _)
      · exact (N77_5Tips.countable_log hz).mono fun y hy => OnePoint.coe_injective hy
  refine (((countable_singleton (pt (-1))).union (countable_singleton (pt 1))).union (h.image packed)).mono ?_
  rintro u ⟨hu | ⟨y, rfl⟩, e⟩
  · exact .inl hu
  · exact .inr ⟨y, (N34_3.expPacked_packed_gap y).symm.trans e, rfl⟩

/-- **A lens reads each point at countably many places.** -/
theorem lens_countable {a : Passage} (ha : a.line) {l : Lens} (hl : l.incident a (a.translate 1)) (q : Sph) :
    {z ∈ closure half | lensMap l z = q}.Countable := by
  have h0 := N77_5Tips.properLine_of_line ha
  have h1 := N77_5Tips.translate_line h0 1
  obtain ⟨⟨-, hin, -, hbij, -⟩, -, w1, w2, w3, w4⟩ := hl
  have sub : ∀ b : Passage, N34_3.ProperLine b → ∀ x y, b.packedLine.precedes x y →
      (b.packedLine.between x y).openTrace ⊆ ({pt (-1)} ∪ {pt 1}) ∪ range packed := fun b hb x y hp =>
    ((image_mono Ioo_subset_Icc_self).trans (N15_8Fin.between_sub hp)).trans
      ((N34_3.packedLine_trace_sub hb).trans (union_subset_union_right _ (image_subset_range _ _)))
  have key : ∀ z ∈ closure half, z = pt 0 ∨ z = pole ∨ l.chart z ∈ ({pt (-1)} ∪ {pt 1}) ∪ range packed := by
    intro z hz
    rcases N11_4.closure_half_cases hz with rfl | ⟨u, hu, rfl⟩
    · exact .inr (.inl rfl)
    rcases hu.eq_or_lt with h | h
    · have e : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h])
      rcases lt_trichotomy u.re 0 with h2 | h2 | h2
      · refine .inr (.inr (sub _ h1 _ _ w2 ?_))
        rw [w4]
        exact ⟨pt u, ⟨u.re, by simp [Side.ray, Side.sign, h2], congrArg pt e.symm⟩, rfl⟩
      · left; rw [e, h2]; rfl
      · refine .inr (.inr (sub _ h0 _ _ w1 ?_))
        rw [w3]
        exact ⟨pt u, ⟨u.re, by simp [Side.ray, Side.sign, h2], congrArg pt e.symm⟩, rfl⟩
    · obtain ⟨y, -, hy⟩ := hin (show pt u ∈ half from ⟨u, h, rfl⟩)
      exact .inr (.inr (.inr ⟨y, hy⟩))
  have hc : {z | z ∈ closure half ∧ l.chart z ∈ {u ∈ ({pt (-1)} ∪ {pt 1}) ∪ range packed | expPacked u = q}}.Countable :=
    MapsTo.countable_of_injOn (f := l.chart) (fun z hz => hz.2) (fun x hx y hy e => hbij.injOn hx.1 hy.1 e) (packed_countable q)
  refine (((countable_singleton (pt 0)).union (countable_singleton pole)).union hc).mono ?_
  rintro z ⟨hz, e⟩
  rcases key z hz with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr ⟨hz, h, e⟩

end IGBlueprint.Lib.N77_5FinPrd
