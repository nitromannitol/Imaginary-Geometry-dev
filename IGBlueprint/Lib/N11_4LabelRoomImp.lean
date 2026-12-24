import IGBlueprint.Lib.N11_4ArcMiss
import IGBlueprint.Lib.N11_4LabelRoom

/-! # Node 11.4: the room clause implies its earlier words

`LabelRoom` now blocks more and ends in a smaller set than in commit `7f953af677c3`, and carries `FarArc`.  For a junction with `J.OK` the
new clause implies the earlier one, written out here as the conclusion, and `FarArc`.  So a statement proved from the earlier words is proved
from the new ones. -/

set_option autoImplicit false
open Set

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib

/-- **The room clause implies the clause of `7f953af677c3` and `FarArc`.** -/
theorem labelRoom_earlier {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) (h : J.LabelRoom κ) :
    J.FarArc κ ∧ ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ s : Side, ∃ γ : ℝ → Sph, ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      ContinuousOn γ (Icc 0 1) ∧ (∀ u ∈ Ico (0 : ℝ) 1, γ u ∈ half) ∧
      (∀ u ∈ Icc 0 t₀, γ u ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) '' ((J.box κ).X.B.F '' roomStart)) ∧
      γ t₀ ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) ''
        ((J.box κ).X.B.F '' {z | z ∈ roomStart ∧ z.im = τ * s.sign * 2}) ∧
      Disjoint (γ '' Icc t₀ 1)
        (closedPatches J.e (J.box κ).off (J.box κ).F.outer ∪ movedArcs J.e (J.box κ).off (J.box κ).K ∪
          movedArcs J.e (J.box κ).off (J.box κ).F.K ∪
          ⋃ s' ∈ {s' : Side | s' ≠ s}, ⋃ Q ∈ J.flank κ s',
            boxAt J.e Q.off Q.X.B ∪ closedPatches J.e Q.off Q.X.broad ∪ movedArcs J.e Q.off Q.K) ∧
      γ 1 ∈ (match J.flank κ s with
        | some P => boxAt J.e P.off P.X.B
        | none => s.physicalRay \ closure (J.e.near (J.deep 0))) ∧
      γ '' Icc t₀ 1 ⊆ J.e.near (-(14 * J.L)) \ closure (J.e.near (8 * J.L)) ∧
      Disjoint (γ '' Icc t₀ 1) (dilation (Real.exp (J.e.sign * (J.box κ).off)) '' vMid (J.box κ).F.box) := by
  obtain ⟨-, -, -, hout, -⟩ := N11_4F.box_facts hJ hκ
  obtain ⟨hfar, ⟨τ, hτ, hs⟩, -⟩ := h
  refine ⟨hfar, τ, hτ, fun s => ?_⟩
  obtain ⟨γ, t₀, ht₀, hc, hh, hstart, hface, hdis, hgoal, hwin, hv⟩ := hs s
  refine ⟨γ, t₀, ht₀, hc, hh, hstart, hface, hdis.mono_right ?_, ?_, hwin, hv⟩
  · unfold Junction.roomBlock Junction.strand
    rw [hout]
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · exact fun p hp => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp))))
    · exact fun p hp => Or.inl (Or.inl (Or.inl (Or.inr hp)))
    · exact fun p hp => Or.inl (Or.inl (Or.inr hp))
    · refine iUnion₂_subset fun s' hs' => iUnion₂_subset fun Q hQ => union_subset (union_subset ?_ ?_) ?_
      · exact fun p hp => Or.inr (mem_iUnion₂.2 ⟨s', hs', mem_iUnion₂.2 ⟨Q, hQ, hp⟩⟩)
      · exact fun p hp => Or.inl (Or.inr (mem_iUnion.2 ⟨s', mem_iUnion₂.2 ⟨Q, hQ, Or.inl (Or.inl (Or.inl hp))⟩⟩))
      · exact fun p hp => Or.inl (Or.inr (mem_iUnion.2 ⟨s', mem_iUnion₂.2 ⟨Q, hQ, Or.inl (Or.inr hp)⟩⟩))
  · unfold Junction.roomGoal at hgoal
    cases e : J.flank κ s with
    | none => rw [e] at hgoal; exact hgoal
    | some P =>
      rw [e] at hgoal
      refine image_mono (image_subset_iff.2 fun z hz => ?_) hgoal
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := hz
      exact ⟨z, ⟨⟨by linarith, by linarith⟩, by linarith⟩, rfl⟩

end IGBlueprint.Lib.N11_4
