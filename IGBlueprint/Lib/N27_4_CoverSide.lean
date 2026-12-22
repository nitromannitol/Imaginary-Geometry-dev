import IGBlueprint.Lib.N27_4_CoverParam
import IGBlueprint.Lib.N27_4CapFacts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem cover_side {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {e : Side} (h : CoverParam e Ψ j w)
    (ht : 0 < localRec_tRec Ψ j w)
    (hgap : (j.D.rad : ℝ) < dist (value ((Ψ w).2.run 0)) j.D.center) :
    CapSide Ψ j w := by
  have hcl : closure (halfDisk 2) = N27_4CapBoundary.closedHalf 2 := closure_halfDisk_eq two_pos
  have hc : ContinuousOn (localRec_Fext Ψ j w) (N27_4CapBoundary.closedHalf 2) := hcl ▸ h.cont
  have hi : InjOn (localRec_Fext Ψ j w) (N27_4CapBoundary.closedHalf 2) := hcl ▸ h.inj
  have hmem : ∀ x : ℝ, |x| < 2 → (x : ℂ) ∈ N27_4CapBoundary.closedHalf 2 := fun x hx =>
    ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.le⟩
  have hne : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ≠ 0 := by
    intro s x hx h0
    have hpos : 0 < s.sign * x := hx
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨fun m => ?_, fun n => ?_, hgap⟩
  · obtain ⟨x, hx0, hxe⟩ := h.front
    have hr : (0 : ℝ) < min (1 / ((m : ℝ) + 1)) 2 := lt_min (by positivity) two_pos
    have hev : ∀ᶠ u in 𝓝[>] (localRec_sRec Ψ j w), |x u| < min (1 / ((m : ℝ) + 1)) 2 ∧
        x u ∈ e.opp.ray ∧ localRec_Fext Ψ j w (x u) = value ((Ψ w).1.run u) := by
      filter_upwards [hx0 (Metric.ball_mem_nhds (0 : ℝ) hr), hxe] with u hu hu'
      exact ⟨by simpa [Real.dist_eq] using Metric.mem_ball.1 hu, hu'⟩
    obtain ⟨u₁, hu₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (show localRec_sRec Ψ j w < u₁ from hu₁))
    refine ⟨n, fun u h1 h2 => ?_⟩
    obtain ⟨hsmall, hray, hF⟩ := hsub ⟨h1, show (u : ℝ) < u₁ by linarith⟩
    have hx2 : |x u| < 2 := hsmall.trans_le (min_le_right _ _)
    have hinv : localRec_invExt Ψ j w (value ((Ψ w).1.run u)) = (x u : ℂ) := by
      rw [← hF]; exact invExt_Fext hc hi (hmem _ hx2)
    rw [hinv]
    refine ⟨Complex.ofReal_ne_zero.2 (hne _ _ hray), ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hsmall.trans_le (min_le_left _ _)
  · obtain ⟨y, hy0, hye⟩ := h.back
    have hev : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w), |y v| < 2 ∧
        y v ∈ e.ray ∧ localRec_Fext Ψ j w (y v) = value ((Ψ w).2.run v) := by
      filter_upwards [hy0 (Metric.ball_mem_nhds (0 : ℝ) two_pos), hye] with v hv hv'
      exact ⟨by simpa [Real.dist_eq] using Metric.mem_ball.1 hv, hv'⟩
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show max l (localRec_tRec Ψ j w - 1 / ((n : ℝ) + 1)) <
      localRec_tRec Ψ j w from max_lt hl (by linarith))
    obtain ⟨hy2, hray, hF⟩ := hsub ⟨(le_max_left _ _).trans_lt hu1, hu2⟩
    refine ⟨u, (le_max_right _ _).trans_lt hu1, hu2, ?_⟩
    have hinv : localRec_invExt Ψ j w (value ((Ψ w).2.run u)) = (y u : ℂ) := by
      rw [← hF]; exact invExt_Fext hc hi (hmem _ hy2)
    rw [hinv]
    exact Complex.ofReal_ne_zero.2 (hne _ _ hray)

end IGBlueprint.Lib.N27_4
