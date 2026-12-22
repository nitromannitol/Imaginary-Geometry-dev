import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_ReceiverStrip

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem StripInverse {a : Passage} {T l r : ℝ} {f : Flattening} (h : arcStrip a f T l r)
    {J : Set ℝ} {g : ℂ → ℂ} (hc : ContinuousOn (fun x : ℝ => g x) J)
    (hm : ∀ x ∈ J, g x ∈ a.pos '' Ioo l r) :
    ∃ p : ℝ → ℝ, ContinuousOn p J ∧ ∀ x ∈ J, p x ∈ Ioo l r ∧ a.pos (p x) = g x := by
  obtain ⟨-, hcont, hinj, -⟩ := h
  let q := Function.invFunOn a.pos (Icc l r)
  have hq : ∀ v ∈ Icc l r, q (a.pos v) = v := fun v hv => hinj.leftInvOn_invFunOn hv
  have cq : ContinuousOn q (a.pos '' Icc l r) := by
    rw [continuousOn_iff_isClosed]
    intro D hD
    refine ⟨a.pos '' (Icc l r ∩ D), ((isCompact_Icc.inter_right hD).image_of_continuousOn
      (hcont.mono inter_subset_left)).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨h, v, hv, rfl⟩
      rw [mem_preimage, hq v hv] at h
      exact ⟨⟨v, ⟨hv, h⟩, rfl⟩, v, hv, rfl⟩
    · rintro ⟨⟨v, ⟨hv, hvD⟩, rfl⟩, -⟩
      refine ⟨?_, v, hv, rfl⟩
      rw [mem_preimage, hq v hv]
      exact hvD
  have hm' : MapsTo (fun x : ℝ => g x) J (a.pos '' Icc l r) := fun x hx =>
    image_mono Ioo_subset_Icc_self (hm x hx)
  refine ⟨fun x => q (g x), cq.comp hc hm', fun x hx => ?_⟩
  obtain ⟨v, hv, h⟩ := hm x hx
  have : q (g x) = v := by rw [← h, hq v (Ioo_subset_Icc_self hv)]
  simp only [this]
  exact ⟨hv, h⟩

end IGBlueprint.Lib.N27_1
