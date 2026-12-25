import IGBlueprint.Lib.PrintedRayArcStep
import IGBlueprint.Lib.PrintedRayArcHalf
import IGBlueprint.Lib.PrintedRayArcHarmonic
import IGBlueprint.Lib.PrintedRayForceFresh
import IGBlueprint.Lib.N24_3ActualPocketBanks
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N28_3Rank
import IGBlueprint.Lib.PrintedRayArcConstant

/-!
# The difference of the two means on a half disc which stays outside the past

For a chart of the half disc which stays in the exterior of the trace up to the rational time `q`, the difference of the
conic line's mean and the arc ray's mean with its singular terms is harmonic and tends to zero at every point of the
diameter which is not a point of the trace at the start of the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib

/-- The trace of the arc's ray is a part of the arc. -/
theorem arc_ray_trace {e E : PlaneRay} {T' s r Tm : ℝ} (hg : e.geometricTo Tm) (hrT : r ≤ Tm)
    (hE : E.canonicalTo T') (hsr : s < r) (hinj : InjOn e.η (Icc s r))
    (hpre : E.prefixTo T' = N28_2Fin.arc (fun m => e.η m + -(e.η s)) s r) :
    E.trace T' ⊆ (fun m => e.η m + -(e.η s)) '' Icc s r := by
  have H : Along E T' (fun m => e.η m + -(e.η s)) s r :=
    ⟨hE.1, hsr, (hg.2.2.1.mono fun t ht => mem_Iic.2 (ht.2.trans hrT)).add continuousOn_const,
      fun m hm n hn h => hinj hm hn (add_right_cancel h), hpre⟩
  obtain ⟨σ, -, -, hσ, hσs⟩ := along_clock H
  obtain ⟨m, hm, h⟩ := hσs T' le_rfl
  rw [← h, (hσ m hm).2.2]
  exact image_mono (Icc_subset_Icc_right hm.2)

theorem ray_arc_exterior (hN : RaySidesNamedStmt) (hC : SameRayConicStmt) {k α β : ℝ} (hk : flowing k)
    (hα : -chi k < α) {e : PlaneRay} {Tm : ℝ} (hg : e.geometricTo Tm) (hp : e.canonicalTo Tm) {s r : ℝ}
    (hsr : s < r) (hrT : r ≤ Tm) (hinj : InjOn e.η (Icc s r)) (hne : ∀ t ≤ r, e.η t ≠ 0) {E : PlaneRay} {T' : ℝ}
    (hE : E.canonicalTo T') (hEb : E.hasBanks (Seed.flow k 0 0) T')
    (hpre : E.prefixTo T' = N28_2Fin.arc (fun m => e.η m + -(e.η s)) s r) :
    ∃ n : ℤ, ∀ (z0 : ℂ) (f G : ℂ → ℂ) (R : ℝ), 0 < R → ContinuousOn f (closure (halfDisk R)) →
      DifferentiableOn ℂ f (halfDisk R) → (∀ w ∈ halfDisk R, f w - z0 ∉ e.trace r) →
      ContinuousOn G (closure (halfDisk R)) → (∀ w ∈ closure (halfDisk R), Complex.exp (G w) = f w - z0) →
      ∀ q : ℝ, s < q → q < r → ∀ ρ ∈ Ioo 0 R,
        (∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s q, G y = e.tipLog t) →
        (∀ w ∈ halfDisk ρ, f w - z0 ∈ e.exterior q) →
        let D : ℂ → ℝ := fun w => (e.absolute q).mean (.flow k α β) q (f w - z0)
          - (E.mean (Seed.flow k 0 0) T' (f w - (e.η s + z0)) + α * (G w).im + β * (G w).re + n * period k)
        Harmonic (halfDisk ρ) D ∧
          ∀ x ∈ Ioo (-ρ) ρ, f x - z0 ∉ e.trace s → Tendsto D (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨n, hn⟩ := ray_arc_step hN hC (α := α) (β := β) hk.1 hg hp hrT hE hsr hinj hne hpre
  refine ⟨n, fun z0 f G R hR hfc hfd hfm hGc hexp q hsq hqr ρ hρ hGt hext => ?_⟩
  intro D
  have hqT : q ≤ Tm := hqr.le.trans hrT
  have hgood : (Seed.flow k α β).good := IGBlueprint.Lib.N28_3.flow_good k α β hk hα
  have hsub : halfDisk ρ ⊆ halfDisk R := fun w hw => ⟨hw.1, ball_subset_ball hρ.2.le hw.2⟩
  have hηc : ContinuousOn e.η (Icc s r) := hg.2.2.1.mono fun t ht => mem_Iic.2 (ht.2.trans hrT)
  have hmean : ∀ w ∈ halfDisk ρ, (e.absolute q).mean (.flow k α β) q (f w - z0)
      = e.extMean (.flow k α β) q (f w - z0) ∧
        e.mean (.flow k α β) q (f w - z0) = e.extMean (.flow k α β) q (f w - z0) := by
    intro w hw
    have h1 : (e.absolute q).exterior q = e.exterior q := by
      rw [IGBlueprint.Lib.N22_1.exterior_absolute, min_self]
    refine ⟨?_, if_pos (hext w hw)⟩
    unfold PlaneRay.mean
    rw [if_pos (by rw [h1]; exact hext w hw), IGBlueprint.Lib.N22_1.extMean_absolute le_rfl]
  have htr := arc_ray_trace hg hrT hE hsr hinj hpre
  refine ⟨?_, fun x hx hxs => ?_⟩
  · have h1 := IGBlueprint.Lib.N24_3.actual_exterior_mean_harmonic
      (IGBlueprint.Lib.N24_3Fin.ray_spec hg hqT) (Seed.flow k α β)
    have hm2 : ∀ w ∈ halfDisk ρ, f w - (e.η s + z0) ∈ E.outside T' := by
      intro w hw hin
      obtain ⟨m, hm, h2⟩ := htr hin
      dsimp only at h2
      have h3 : e.η m = f w - z0 := by linear_combination h2
      exact hfm w (hsub hw) (h3 ▸ (show e.η m ∈ e.trace r from mem_insert_of_mem _ ⟨m, hm.2, rfl⟩))
    have h4 := harmonic_arc_diff (Lib.N30_2Fin.isOpen_halfDisk ρ) h1 hEb.1 (g := f) (G := G) (z := z0)
      (a := e.η s + z0) (hfd.mono hsub) hext hm2 (hGc.mono (hsub.trans subset_closure))
      (fun w hw => hexp w (subset_closure (hsub hw))) α β (n * period k)
    intro w hw
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (h4 w hw)
    filter_upwards [(Lib.N30_2Fin.isOpen_halfDisk ρ).mem_nhds hw] with y hy
    show _ = D y
    simp only [D, (hmean y hy).1]
  · have hxR : x ∈ Ioo (-R) R := ⟨by linarith [hx.1, hρ.2], by linarith [hx.2, hρ.2]⟩
    have hax : ∀ y ∈ Ioo (-R) R, (y : ℂ) ∈ closure (halfDisk R) := fun y hy =>
      mem_closure_iff_nhdsWithin_neBot.2 (neBot_halfDisk' hy)
    have hτ : ∀ y : ℝ, ∃ t : ℝ, y ∈ Ioo (-ρ) ρ → t ∈ Ioo s q ∧ G y = e.tipLog t ∧ e.η t = f y - z0 := by
      intro y
      by_cases hy : y ∈ Ioo (-ρ) ρ
      · obtain ⟨t, ht, hGy⟩ := hGt y hy
        refine ⟨t, fun _ => ⟨ht, hGy, ?_⟩⟩
        have htr' : t ≤ r := (ht.2.trans hqr).le
        rw [← N29_1.exp_tipLog (hg.2.2.2 t (htr'.trans hrT)).2.1 (hne t htr'), ← hGy]
        exact hexp _ (hax y ⟨by linarith [hy.1, hρ.2], by linarith [hy.2, hρ.2]⟩)
      · exact ⟨0, fun h => absurd h hy⟩
    choose τ hτ using hτ
    obtain ⟨htI, hGx, hηx⟩ := hτ x hx
    set t := τ x with ht
    have hfs : e.η t ∉ e.trace s := by rwa [hηx]
    have htr' : t ≤ r := (htI.2.trans hqr).le
    obtain ⟨u, t1, hsu, hut, htt, htq, hi, hfr⟩ := fresh_window hg hqT htI hfs
      (hinj.mono (Icc_subset_Icc_right hqr.le))
    have ht1r : t1 < r := htq.trans hqr
    obtain ⟨ρ0, hρ0, hstep⟩ := hn u t t1 hsu hut htt ht1r hi hfr
    have hx0 : e.η t ≠ 0 := hne t htr'
    have harg : ArgOf (e.tipLog t).im (e.η t) := by
      refine ⟨hx0, ?_⟩
      have h1 := N29_1.exp_tipLog (hg.2.2.2 t (htr'.trans hrT)).2.1 hx0
      conv_lhs => rw [← h1, ← re_add_im (e.tipLog t), Complex.exp_add]
      rw [← h1, norm_exp, ofReal_exp]
      try rfl
    obtain ⟨θ, hθc, hθa, hθx⟩ := exists_argOf_ball hx0 harg
    set ρ1 := min ρ0 ‖e.η t‖ with hρ1
    have hρ1pos : 0 < ρ1 := lt_min hρ0 (norm_pos_iff.2 hx0)
    have hb : ball (e.η t) ρ1 ⊆ ball (e.η t) ‖e.η t‖ := ball_subset_ball (min_le_right _ _)
    obtain ⟨δ, hδ, hlim⟩ := hstep ρ1 ⟨hρ1pos, min_le_left _ _⟩ θ (hθc.mono hb) (fun z hz => hθa z (hb hz)) hθx
    have hyA : e.η t ∈ freshArc e 0 u t1 '' Icc 0 1 ∩ ball (e.η t) δ := by
      refine ⟨⟨(t - u) / (t1 - u), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩, mem_ball_self hδ.1⟩
      · rw [div_le_one (by linarith)]
        linarith
      · unfold freshArc
        rw [mul_div_cancel₀ _ (by linarith : t1 - u ≠ 0), add_sub_cancel, add_zero]
    have hA : ∀ w ∈ halfDisk R, f w - z0 ∉ freshArc e 0 u t1 '' Icc 0 1 := by
      rintro w hw ⟨v, hv, h1⟩
      refine hfm w hw (mem_insert_of_mem _ ⟨u + (t1 - u) * v, ?_, by simpa [freshArc] using h1⟩)
      have h2 : (t1 - u) * v ≤ t1 - u := mul_le_of_le_one_right (by linarith) hv.2
      exact mem_Iic.2 (by linarith)
    have hsm : ball (e.η t) δ ⊆ ball (e.η t) ρ1 := ball_subset_ball hδ.2
    have hhalf := tendsto_half (F := fun z => e.mean (.flow k α β) t1 z - E.mean (Seed.flow k 0 0) T' (z - e.η s))
      (θ := θ) (α := α) (β := β) (g := fun w => f w - z0) (G := G) (x := x) hδ.1 (hlim _ hyA)
      (hθc.mono (hsm.trans hb)) (fun z hz => hθa z (hb (hsm hz))) hxR (hfc.sub continuousOn_const) hGc hexp
      hηx.symm (by rw [hGx, hθx]) hA
    -- the mean does not change between `t1` and `q` near the point
    have hη1 : e.η t ∉ e.η '' Icc t1 q := by
      rintro ⟨v, hv, h1⟩
      have h2 := hinj ⟨by linarith [hv.1], hv.2.trans hqr.le⟩ ⟨htI.1.le, htr'⟩ h1
      linarith [hv.1]
    have hclosed : IsClosed (e.η '' Icc t1 q) :=
      (isCompact_Icc.image_of_continuousOn (hηc.mono (Icc_subset_Icc (by linarith) hqr.le))).isClosed
    have hcont : ContinuousAt (fun y : ℝ => f y - z0) x := by
      have h1 : ContinuousOn (fun y : ℝ => f y - z0) (Ioo (-R) R) :=
        (hfc.comp continuous_ofReal.continuousOn hax).sub continuousOn_const
      exact h1.continuousAt (Ioo_mem_nhds hxR.1 hxR.2)
    have hnear1 : ∀ᶠ y : ℝ in 𝓝 x, f y - z0 ∉ e.η '' Icc t1 q :=
      hcont.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds (by rw [← hηx]; exact hη1))
    have hnear2 : ∀ᶠ y : ℝ in 𝓝 x, y ∈ Ioo (-ρ) ρ := Ioo_mem_nhds hx.1 hx.2
    have hnear : ∀ᶠ y : ℝ in 𝓝 x, f y - z0 ∉ e.η '' Icc t1 q ∧ y ∈ Ioo (-ρ) ρ := hnear1.and hnear2
    obtain ⟨δ1, hδ1, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
    have hnear' : ∀ y ∈ Ioo (x - δ1) (x + δ1), f y - z0 ∉ e.η '' Icc t1 q ∧ y ∈ Ioo (-ρ) ρ := by
      intro y hy
      refine hnear ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    set δ2 := min δ1 (ρ - |x|) with hδ2
    have hxρ : |x| < ρ := abs_lt.2 ⟨hx.1, hx.2⟩
    have hδ2pos : 0 < δ2 := lt_min hδ1 (by linarith)
    have hI : Ioo (x - δ2) (x + δ2) ⊆ Ioo (x - δ1) (x + δ1) :=
      Ioo_subset_Ioo (by linarith [min_le_left δ1 (ρ - |x|)]) (by linarith [min_le_left δ1 (ρ - |x|)])
    have hbH : ball (x : ℂ) δ2 ∩ IGBlueprint.H ⊆ halfDisk ρ := by
      rintro w ⟨hw, hwH⟩
      refine ⟨hwH, mem_ball_zero_iff.2 ?_⟩
      have h1 : ‖w - x‖ < ρ - |x| := by
        rw [← dist_eq_norm]
        exact (mem_ball.1 hw).trans_le (min_le_right _ _)
      have h2 := norm_le_norm_sub_add w (x : ℂ)
      rw [norm_real, Real.norm_eq_abs] at h2
      linarith
    have hforce : ∀ m, u < m → m < r → e.inv m (cpt (-(e.V m))) ≠ pt (e.η t) := by
      intro m hum hmr
      have hut1 : e.η t ∉ e.trace u := by
        exact disjoint_left.1 hfr ⟨t, ⟨hut, htt.le⟩, rfl⟩
      exact force_ne_fresh (canonicalTo_to hp (hmr.le.trans hrT)) hsu hum hmr hinj hηc
        (fun v hv => hne v (hv.trans hmr.le)) hut1
    have hpersist := mean_persist_half hgood (e := e) hg (s := t1) (t := q) htq hqT
      (canonicalTo_to hp hqT).2.1 (f := f) (z0 := z0) hρ.1 (hfd.mono hsub) hext (x0 := x) (δ := δ2) hδ2pos hbH
      (fun y hy => (hnear' y (hI hy)).2) (τ := τ)
      (fun y hy => by
        have hy' := (hnear' y (hI hy)).2
        obtain ⟨h1, -, h3⟩ := hτ y hy'
        refine le_of_not_gt fun h4 => (hnear' y (hI hy)).1 ⟨τ y, ⟨h4.le, h1.2.le⟩, h3⟩)
      (fun y hy => by
        have hy' := (hnear' y (hI hy)).2
        rw [(hτ y hy').2.2]
        have hyR : y ∈ Ioo (-R) R := ⟨by linarith [hy'.1, hρ.2], by linarith [hy'.2, hρ.2]⟩
        exact ((hfc _ (hax y hyR)).mono (hsub.trans subset_closure)).sub tendsto_const_nhds)
      (fun v hv h => hη1 ⟨v, hv, h.symm⟩)
      (hforce t1 (hut.trans htt) ht1r) (hforce q (hut.trans (htt.trans htq)) hqr)
    rw [nhdsWithin_halfDisk' hx] at hpersist
    have hsum := hpersist.add hhalf
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    rw [← nhdsWithin_halfDisk' hx]
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h1 : f w - (e.η s + z0) = f w - z0 - e.η s := by ring
    simp only [D, (hmean w hw).1, (hmean w hw).2, h1]
    ring

end IGBlueprint.PrintedP5
