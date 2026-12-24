import IGBlueprint.Lib.PrintedIV17
import IGBlueprint.Lib.PrintedIV17Sep
import IGBlueprint.Lib.PrintedP4CoverHolds
import IGBlueprint.Lib.PrintedP4K5Mixed

/-!
# IG IV (arXiv 1302.4738), Theorem 1.7 in the half-plane

The interaction of two flow lines in the half-plane, with no hypothesis left: the covering of a boundary
line by rays from a dense start (`coverShared_holds`), the single crossing of an interior line and a
boundary line (`mixed_cross_once`) and their not separating (`ray_line_no_separate`) are put into the
assembly of `PrintedIV17`. With it, two flow lines from the real line do not separate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV.Assembly

open IGBlueprint.PrintedIV.Domain

theorem mixedCrossOnce_holds : MixedCrossOnce := fun P _ k x θ φ z hk b hb h hh hlaw γ hγ X hX =>
  mixed_cross_once coverShared_holds P k x θ φ z hk b hb h hh hlaw γ hγ X hX

theorem rayLineNoSeparate_holds : RayLineNoSeparate := fun P _ k x θ z hk b hb h hh hlaw γ hγ X hX =>
  ray_line_no_separate coverShared_holds P k x θ z hk b hb h hh hlaw γ hγ X hX

/-- **Theorem 1.7, interaction of two flow lines, in the half-plane.** -/
theorem flow_line_interaction_halfPlane : InteractionHalfPlane :=
  flow_line_interaction_halfPlane_of coverShared_holds mixedCrossOnce_holds rayLineNoSeparate_holds

/-- **Two flow lines from the real line do not separate**, at fresh points. -/
theorem boundary_lines_no_separate {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) (x y θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P h (.bdry x) θ₁ A) (hB : IsLine k b P h (.bdry y) θ₂ B) :
    ∀ᵐ ω ∂P, ∀ s t, (A ω).freshAt (B ω) s t → (A ω).pos s ∈ H → (A ω).sameIn (B ω) s t →
      (A ω).sameOut (B ω) s t ∧ (A ω).matchedOut (B ω) k s t :=
  boundary_lines_no_separate_of flow_line_interaction_halfPlane P k hk b hb h hh hlaw x y θ₁ θ₂ A B hA hB

/-- **Two flow lines from the real line do not separate**, at every common point of the half-plane. -/
theorem boundary_lines_no_separate_every {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) (x y θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P h (.bdry x) θ₁ A) (hB : IsLine k b P h (.bdry y) θ₂ B) :
    ∀ᵐ ω ∂P, ∀ s ∈ (A ω).I, ∀ t ∈ (B ω).I, (A ω).pos s = (B ω).pos t → (A ω).pos s ∈ H →
      (A ω).sameIn (B ω) s t → (A ω).sameOut (B ω) s t ∧ (A ω).matchedOut (B ω) k s t :=
  boundary_lines_no_separate_every_of flow_line_interaction_halfPlane P k hk b hb h hh hlaw x y θ₁ θ₂
    A B hA hB

end IGBlueprint.PrintedIV.Assembly
