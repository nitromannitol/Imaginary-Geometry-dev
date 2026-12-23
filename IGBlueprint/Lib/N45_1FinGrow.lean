import IGBlueprint.Lib.N45_1FinSmall

/-! # Node 45.1: the growth of the hull over a short time

At a good time `s` the approximating paths start at points of the disk which converge to a point `W` of the circle. All points which the
chart sends to the path over a short time are close to `W`, by the lemma on length and area. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin InwardLift

variable {d : InwardLift} (hd : d.valid) (hc : d.clock)
include hd hc

/-- **The point of the circle at a good time.** -/
theorem exists_tip {s : ℝ} (hs : d.nearFuture (d.phys s)) : ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ d.f s (pt ξ) = pt (Y d s) ∧ ∃ v : ℕ → ℝ → ℂ,
    (∀ n, ContinuousOn (v n) (Icc s (s + 1)) ∧ MapsTo (v n) (Icc s (s + 1)) (d.regionAt s)) ∧
      (∀ r ∈ Icc s (s + 1), Tendsto (fun n => v n r) atTop (𝓝 (Y d r))) ∧
      (∀ ρ > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s (s + 1), dist (v n r) (Y d r) < ρ) ∧
      Tendsto (fun n => bk d s (v n s)) atTop (𝓝 ξ) := by
  have h1 : ∀ n : ℕ, ∃ v : ℝ → ℂ, ContinuousOn v (Icc s (s + 1)) ∧ MapsTo v (Icc s (s + 1)) (d.regionAt s) ∧
      ∀ r ∈ Icc s (s + 1), dist (v r) (Y d r) < 1 / ((n : ℝ) + 1) :=
    fun n => exists_thread hc hs (by linarith) (by positivity)
  choose v hv hvm hvY using h1
  have hs0 : s ∈ Icc s (s + 1) := ⟨le_rfl, by linarith⟩
  have hC := chart hc s
  have hu : ∀ ρ > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s (s + 1), dist (v n r) (Y d r) < ρ := fun ρ hρ => by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hρ)] with n hn r hr
    exact (hvY n r hr).trans hn
  have hl : ∀ r ∈ Icc s (s + 1), Tendsto (fun n => v n r) atTop (𝓝 (Y d r)) := fun r hr =>
    Metric.tendsto_nhds.2 fun ρ hρ => (hu ρ hρ).mono fun n hn => hn r hr
  have hz : ∀ n, bk d s (v n s) ∈ closedBall (0 : ℂ) 1 := fun n =>
    ball_subset_closedBall (bk_spec hd hc s (hvm n hs0)).1
  obtain ⟨ξ, hξ, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hz
  have hcl : ξ ∈ closure D := by rw [mem_cl_D]; exact mem_closedBall_zero_iff.1 hξ
  have hval : d.f s (pt ξ) = pt (Y d s) := by
    have h2 : Tendsto (fun n => d.f s (pt (bk d s (v (φ n) s)))) atTop (𝓝 (d.f s (pt ξ))) :=
      (hC.cont_pt ξ hcl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
        subset_closure (bk_spec hd hc s (hvm (φ n) hs0)).1⟩)
    have h3 : Tendsto (fun n => d.f s (pt (bk d s (v (φ n) s)))) atTop (𝓝 (pt (Y d s))) := by
      simp_rw [fun n => bk_val hd hc s (hvm n hs0)]
      exact (OnePoint.continuous_coe.tendsto _).comp ((hl s hs0).comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h2 h3
  refine ⟨ξ, ?_, hval, fun n => v (φ n), fun n => ⟨hv _, hvm _⟩, fun r hr => (hl r hr).comp hφ.tendsto_atTop,
    fun ρ hρ => hφ.tendsto_atTop.eventually (hu ρ hρ), hlim⟩
  refine le_antisymm (mem_closedBall_zero_iff.1 hξ) (not_lt.1 fun h => ?_)
  have h2 := chart_mem hd hc s (mem_ball_zero_iff.2 h)
  have h3 : localCoord (d.f s) ξ = Y d s := congrArg value hval
  rw [h3] at h2
  exact Y_out hc le_rfl h2

theorem good_dense : DenseRange (Subtype.val : {s : ℝ // d.nearFuture (d.phys s)} → ℝ) := by
  have h1 : Dense (d.time '' {t | d.nearFuture t}) := (hc.2.2.1.denseRange).dense_image hc.2.1 hd.2.2.2.2.2.2
  refine h1.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨⟨d.time t, by rw [phys_time hc]; exact ht⟩, rfl⟩

/-- **The growth over a short time.** -/
theorem growth_of (hD : DiamStep) : ∃ (ι : Type) (s : ι → ℝ) (W : ι → ℂ), Growth d ι s W := by
  choose W hW1 hW2 v hv hvl hvu hvz using fun i : {s : ℝ // d.nearFuture (d.phys s)} => exists_tip hd hc i.2
  refine ⟨_, Subtype.val, W, good_dense hd hc, hW1, hW2, fun a ε hε => ?_⟩
  set κ := min (ε / 4) (1 / 4) with hκd
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ1 : κ ≤ ε / 4 := min_le_left _ _
  have hκ2 : κ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨δ, hδ, ρ, hρ, hsm⟩ := thread_small hd hc hD (a - 1) (a + 1) hκ
  refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) (by norm_num), fun i j hij hi hj z hz hzj => ?_⟩
  by_contra hfar
  push Not at hfar
  have hi1 := abs_lt.1 (hi.trans_le (min_le_left _ _))
  have hi2 := abs_lt.1 (hi.trans_le (min_le_right _ _))
  have hj1 := abs_lt.1 (hj.trans_le (min_le_left _ _))
  have hj2 := abs_lt.1 (hj.trans_le (min_le_right _ _))
  have hsub : Icc i.1 j.1 ⊆ Icc i.1 (i.1 + 1) := Icc_subset_Icc_right (by linarith)
  -- the points of the disk over the path are close to `W i`
  have hnear : ∀ y ∈ D, ∀ r ≤ j.1, localCoord (d.f i.1) y = Y d r → ‖y - W i‖ ≤ 2 * κ := fun y hy r hr he => by
    have hyr : Y d r ∈ d.regionAt i.1 := he ▸ chart_mem hd hc i.1 hy
    have hir : i.1 ≤ r := not_lt.1 fun h => Y_out hc h.le hyr
    have hrI : r ∈ Icc i.1 j.1 := ⟨hir, hr⟩
    have hiI : i.1 ∈ Icc i.1 j.1 := ⟨le_rfl, hij.le⟩
    have hb : bk d i.1 (Y d r) = y := by rw [← he]; exact bk_left hd hc _ hy
    have h1 : Tendsto (fun n => bk d i.1 (v i n r)) atTop (𝓝 y) := by
      rw [← hb]
      exact ((bk_cont hd hc i.1).continuousAt ((dom_open hd _).mem_nhds hyr)).tendsto.comp (hvl i r (hsub hrI))
    refine le_of_tendsto (h1.sub (hvz i)).norm ?_
    filter_upwards [hvu i ρ hρ] with n hn
    refine (hsm i.1 (by linarith) i.1 j.1 le_rfl (by linarith) (by linarith) (v i n) ((hv i n).1.mono hsub)
      ((hv i n).2.mono hsub Subset.rfl) (fun r hr => hn r (hsub hr)) r hrI _ hiI).trans (by linarith)
  refine hzj ?_
  rw [points_region hd]
  have hconn := (conn_off (hW1 i) (ε := 2 * κ) (by positivity)).image (localCoord (d.f i.1))
    ((chart_diff (chart hc i.1).norm).continuousOn.mono sdiff_subset)
  refine hconn.subset_connectedComponentIn ⟨0, ⟨zero_D, fun h => ?_⟩, ?_⟩ ?_ ⟨z, ⟨hz, fun h => ?_⟩, rfl⟩
  · rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg, hW1] at h; linarith
  · exact congrArg value (chart hc i.1).norm.2.1
  · rintro _ ⟨y, ⟨hy, hy2⟩, rfl⟩ ⟨r, hr, he⟩
    have hr' : d.time r ≤ j.1 := by rw [← time_phys hc j.1]; exact hc.1.monotone hr
    refine hy2 ?_
    rw [mem_closedBall, dist_eq_norm]
    exact hnear y hy _ hr' (by rw [Y, phys_time hc]; exact he.symm)
  · rw [mem_closedBall, dist_eq_norm] at h; linarith

omit hd hc in
/-- **The growth step.** -/
theorem growthStep : GrowthStep := fun hD _ hd hc => growth_of hd hc hD

end IGBlueprint.Lib.N45_1Fin
