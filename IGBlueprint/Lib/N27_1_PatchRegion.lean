import IGBlueprint.Lib.N27_1_PatchJoin

/-! Node 27.1, card 81: the joined patch is a bounded region in the half plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem PatchRegion {x y r R : ℝ} (hr : 0 < r) (hx : |x| + r < R) (hy : |y| + r < R) :
    IsRegion (joinedPatch x y r R) ∧ IsCompact (closure (joinedPatch x y r R)) ∧
      joinedPatch x y r R ⊆ IGBlueprint.H := by
  have hHc : Convex ℝ IGBlueprint.H :=
    convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hro : IsOpen (raisedPatch R r) :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hrc : Convex ℝ (raisedPatch R r) :=
    (convex_ball _ _).inter
      (convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear (r/4))
  have hco : ∀ u : ℝ, IsOpen (contactPatch u r) := fun u => isOpen_ball.inter hHo
  have hcc : ∀ u : ℝ, Convex ℝ (contactPatch u r) := fun u => (convex_ball _ _).inter hHc
  have h1 := PatchJoin hr hx
  have h2 := PatchJoin hr hy
  have hr' : IsConnected (raisedPatch R r) := hrc.isConnected (h1.mono inter_subset_left)
  have hx' : IsConnected (contactPatch x r) := (hcc x).isConnected (h1.mono inter_subset_right)
  have hy' : IsConnected (contactPatch y r) := (hcc y).isConnected (h2.mono inter_subset_right)
  refine ⟨⟨(hro.union (hco x)).union (hco y), ?_⟩, ?_, ?_⟩
  · refine IsConnected.union ?_ (IsConnected.union h1 hr' hx') hy'
    obtain ⟨z, hz⟩ := h2
    exact ⟨z, Or.inl hz.1, hz.2⟩
  · have hb : ∀ u : ℝ, Bornology.IsBounded (contactPatch u r) :=
      fun u => isBounded_ball.subset inter_subset_left
    have hbr : Bornology.IsBounded (raisedPatch R r) := isBounded_ball.subset inter_subset_left
    exact ((hbr.union (hb x)).union (hb y)).isCompact_closure
  · refine union_subset (union_subset (fun z hz => ?_) inter_subset_right) inter_subset_right
    have : r/4 < z.im := hz.2
    show 0 < z.im
    linarith

end IGBlueprint.Lib.N27_1
