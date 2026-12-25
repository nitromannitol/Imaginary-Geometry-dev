import IGBlueprint.Lib.PrintedHeightJumpGap

/-! The three statements on the gap of two lines follow from one statement on charts: at an isolated
contact every chart of the caption runs on along the receiving line.

`CaptionAccess` is not in the print; it stands for the hypothesis that the contact is isolated.
`caption_access_of_isolated` is proved in `PrintedHeightJumpSolve`. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Real

namespace IGBlueprint.PrintedHeightJump
open IGBlueprint

/-- At an isolated contact, with the incoming line arriving from the side `e`, every chart of the
caption runs on along the receiving line past the contact. -/
def caption_access_of_isolated : Prop :=
  ∀ (O : Set ℂ) (a b : Passage) (s t : ℝ) (e : Side) (f : Flattening),
    IsOpen O → a.pos s ∈ O → a.pairedAt b s t → a.isolatedIn a.I s → b.fresh t →
    f.straight a s → f.fromSide e b t → CaptionAccess O a b s t e

theorem gapIsJumpPlane_of_access (h : caption_access_of_isolated) : gap_is_jump_plane := by
  intro k M a b s t e _ hp ha hb hh f d hstr hfrom hgap C ψ τ hcap
  exact gap_of_access k univ M a b s t e hp
    (h univ a b s t e f isOpen_univ (mem_univ _) hp ha hb hstr hfrom) hh f d hstr hfrom hgap C ψ τ hcap

theorem gapIsJumpDomain_of_access (h : caption_access_of_isolated) : gap_is_jump_domain := by
  intro k O M a b s t e _ hO _ hmem hp ha hb hh f d hstr hfrom hgap C ψ τ hcap
  exact gap_of_access k O M a b s t e hp
    (h O a b s t e f hO hmem hp ha hb hstr hfrom) hh f d hstr hfrom hgap C ψ τ hcap

theorem gapIsJumpConic_of_access (h : caption_access_of_isolated) : gap_is_jump_conic := by
  intro k α β M Θ₀ V a b s t e _ _ hp ha hb _ _ _ _ _ hh f d hstr hfrom hgap C ψ τ hcap
  exact gap_of_access k univ _ a b s t e hp
    (h univ a b s t e f isOpen_univ (mem_univ _) hp ha hb hstr hfrom) hh f d hstr hfrom hgap C ψ τ hcap

end IGBlueprint.PrintedHeightJump
