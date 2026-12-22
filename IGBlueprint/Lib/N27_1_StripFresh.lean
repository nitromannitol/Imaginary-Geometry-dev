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

theorem StripFresh {a : Passage} {T l r : ℝ} {f : Flattening} (h : arcStrip a f T l r)
    {u : ℝ} (hu : u ∈ Ioo l r)
    (hclear : a.pos u ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo l r))) :
    a.isolatedIn (a.I ∩ Iic T) u ∧ u < T := by
  obtain ⟨hI, hcont, hinj, hlift, -, -⟩ := h
  have huT : u < T := (hI (Ioo_subset_Icc_self hu)).2
  have huI : u ∈ a.I := (hI (Ioo_subset_Icc_self hu)).1
  refine ⟨⟨?_, ⟨huI, huT.le⟩, ?_⟩, huT⟩
  · have hd : 0 < min (u - l) (r - u) / 2 :=
      half_pos (lt_min (sub_pos.2 hu.1) (sub_pos.2 hu.2))
    have hsub : Icc (u - min (u - l) (r - u) / 2) (u + min (u - l) (r - u) / 2) ⊆ Icc l r := by
      apply Icc_subset_Icc
      · linarith [min_le_left (u - l) (r - u), hu.1]
      · linarith [min_le_right (u - l) (r - u), hu.2]
    have h2 : secantDomain (Icc (u - min (u - l) (r - u) / 2) (u + min (u - l) (r - u) / 2)) ⊆
        secantDomain (Icc l r) := fun p hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
    exact ⟨_, hd, hsub.trans (hI.trans inter_subset_left), hcont.mono hsub, hinj.mono hsub,
      hlift.1.mono h2, fun p hp => hlift.2 p (h2 hp)⟩
  · intro N hN hmem
    obtain ⟨M, hMN, hMo, huM⟩ := _root_.mem_nhds_iff.1 hN
    have hsplit : (a.I ∩ Iic T) \ N ⊆ ((a.I ∩ Iic T) \ Ioo l r) ∪ (Icc l r ∩ Mᶜ) := by
      intro v hv
      by_cases h : v ∈ Ioo l r
      · exact Or.inr ⟨Ioo_subset_Icc_self h, fun hm => hv.2 (hMN hm)⟩
      · exact Or.inl ⟨hv.1, h⟩
    have h := closure_mono (image_mono hsplit) hmem
    rw [image_union, closure_union] at h
    rcases h with h1 | h2
    · exact hclear h1
    · have hK : IsCompact (a.pos '' (Icc l r ∩ Mᶜ)) :=
        (isCompact_Icc.inter_right hMo.isClosed_compl).image_of_continuousOn
          (hcont.mono inter_subset_left)
      rw [hK.isClosed.closure_eq] at h2
      obtain ⟨v, ⟨hv, hvM⟩, hvu⟩ := h2
      have := hinj hv (Ioo_subset_Icc_self hu) hvu
      exact hvM (this ▸ huM)

end IGBlueprint.Lib.N27_1
