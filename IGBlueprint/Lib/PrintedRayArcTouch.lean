import IGBlueprint.Lib.PrintedRayArcExterior
import IGBlueprint.Lib.PrintedRayArcJump
import IGBlueprint.Lib.N79_1RingUnique

/-!
# Touch points of the diameter

The difference of the two means is continuous up to a multiple of the argument at every point of the diameter and tends
to zero at the fresh points, which are dense; hence it tends to zero everywhere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

/-- Times read on the diameter sweep a fresh time between any two of them. -/
theorem exists_fresh_between {e : PlaneRay} {Tm : ℝ} (hg : e.geometricTo Tm) {s q : ℝ} (hqT : q ≤ Tm)
    (hinj : InjOn e.η (Icc s q)) (hc : ContinuousOn e.η (Icc s q)) {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) {τ : ℝ → ℝ} (hτ : ∀ x ∈ Icc a b, τ x ∈ Icc s q ∧ e.η (τ x) = h x)
    (hne : τ a < τ b ∨ τ b < τ a) : ∃ x ∈ Icc a b, h x ∉ e.trace s := by
  have key : ∀ x0 ∈ Icc a b, ∀ x1 ∈ Icc a b, τ x0 < τ x1 → ∃ x ∈ Icc a b, h x ∉ e.trace s := by
    intro x0 hx0 x1 hx1 hlt
    haveI : CompactSpace (Icc s q) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hemb : Topology.IsClosedEmbedding (fun t : Icc s q => e.η t) :=
      (hc.restrict).isClosedEmbedding fun t t' h => Subtype.ext (hinj t.2 t'.2 h)
    set τ' : Icc a b → Icc s q := fun x => ⟨τ x, (hτ x x.2).1⟩ with hτ'
    have hτc : Continuous τ' := by
      rw [hemb.isEmbedding.continuous_iff]
      have : (fun t : Icc s q => e.η t) ∘ τ' = (Icc a b).restrict h := funext fun x => (hτ x x.2).2
      rw [this]
      exact hh.restrict
    obtain ⟨t, ht, htf⟩ := fresh_dense hg (s := s) (a := τ x0) (b := τ x1) (hτ x0 hx0).1.1 hlt
      ((hτ x1 hx1).1.2.trans hqT)
    haveI : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    obtain ⟨x, hx⟩ := intermediate_value_univ (⟨x0, hx0⟩ : Icc a b) ⟨x1, hx1⟩
      (continuous_subtype_val.comp hτc) (show t ∈ Icc (τ x0) (τ x1) from ⟨ht.1.le, ht.2.le⟩)
    refine ⟨x, x.2, ?_⟩
    have hx' : τ x = t := hx
    rw [← (hτ x x.2).2, hx']
    exact htf
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  rcases hne with h1 | h1
  · exact key a ha b hb h1
  · exact key b hb a ha h1

theorem ray_arc_exterior_all (hN : RaySidesNamedStmt) (hC : SameRayConicStmt) {k α β : ℝ} (hk : flowing k)
    (hα : -chi k < α) {e : PlaneRay} {Tm : ℝ} (hg : e.geometricTo Tm) (hp : e.canonicalTo Tm) {s r : ℝ}
    (hsr : s < r) (hrT : r ≤ Tm) (hinj : InjOn e.η (Icc s r)) (hne : ∀ t ≤ r, e.η t ≠ 0) {E : PlaneRay} {T' : ℝ}
    (hE : E.canonicalTo T') (hEb : E.hasBanks (Seed.flow k 0 0) T')
    (hpre : E.prefixTo T' = N28_2Fin.arc (fun m => e.η m + -(e.η s)) s r) :
    ∃ n : ℤ, ∀ (z0 : ℂ) (f G : ℂ → ℂ) (R : ℝ), 0 < R → ContinuousOn f (closure (halfDisk R)) →
      InjOn f (closure (halfDisk R)) →
      DifferentiableOn ℂ f (halfDisk R) → (∀ w ∈ halfDisk R, f w - z0 ∉ e.trace r) →
      ContinuousOn G (closure (halfDisk R)) → (∀ w ∈ closure (halfDisk R), Complex.exp (G w) = f w - z0) →
      ∀ q : ℝ, s < q → q < r → ∀ ρ ∈ Ioo 0 R,
        (∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s q, G y = e.tipLog t) →
        (∀ w ∈ halfDisk ρ, f w - z0 ∈ e.exterior q) →
        let D : ℂ → ℝ := fun w => (e.absolute q).mean (.flow k α β) q (f w - z0)
          - (E.mean (Seed.flow k 0 0) T' (f w - (e.η s + z0)) + α * (G w).im + β * (G w).re + n * period k)
        Harmonic (halfDisk ρ) D ∧ ∀ x ∈ Ioo (-ρ) ρ, Tendsto D (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨n, hn⟩ := ray_arc_exterior hN hC hk hα hg hp hsr hrT hinj hne hE hEb hpre
  refine ⟨n, fun z0 f G R hR hfc hfi hfd hfm hGc hexp q hsq hqr ρ hρ hGt hext => ?_⟩
  intro D
  obtain ⟨hh, hz⟩ := hn z0 f G R hR hfc hfd hfm hGc hexp q hsq hqr ρ hρ hGt hext
  refine ⟨hh, fun y hy => ?_⟩
  have hqT : q ≤ Tm := hqr.le.trans hrT
  have hsub : halfDisk ρ ⊆ halfDisk R := fun w hw => ⟨hw.1, ball_subset_ball hρ.2.le hw.2⟩
  have hηc : ContinuousOn e.η (Icc s r) := hg.2.2.1.mono fun t ht => mem_Iic.2 (ht.2.trans hrT)
  have hax : ∀ x ∈ Ioo (-R) R, (x : ℂ) ∈ closure (halfDisk R) := fun x hx =>
    mem_closure_iff_nhdsWithin_neBot.2 (neBot_halfDisk' hx)
  have hρR : ∀ x ∈ Ioo (-ρ) ρ, x ∈ Ioo (-R) R := fun x hx =>
    ⟨by linarith [hx.1, hρ.2], by linarith [hx.2, hρ.2]⟩
  -- the times read on the diameter
  have hτ : ∀ x : ℝ, ∃ t : ℝ, x ∈ Ioo (-ρ) ρ → t ∈ Ioo s q ∧ G x = e.tipLog t ∧ e.η t = f x - z0 := by
    intro x
    by_cases hx : x ∈ Ioo (-ρ) ρ
    · obtain ⟨t, ht, hGx⟩ := hGt x hx
      refine ⟨t, fun _ => ⟨ht, hGx, ?_⟩⟩
      have htr' : t ≤ r := (ht.2.trans hqr).le
      rw [← N29_1.exp_tipLog (hg.2.2.2 t (htr'.trans hrT)).2.1 (hne t htr'), ← hGx]
      exact hexp _ (hax x (hρR x hx))
    · exact ⟨0, fun h => absurd h hx⟩
  choose τ hτ using hτ
  -- the two hulls
  have hK1 := hull_trace hg hqT
  have hr1 := ray_trace hg hqT
  have hK2 := hull_trace hE.1 (le_refl T')
  have hr2 := ray_trace hE.1 (le_refl T')
  have H : Along E T' (fun m => e.η m + -(e.η s)) s r :=
    ⟨hE.1, hsr, hηc.add continuousOn_const, fun m hm n hn h => hinj hm hn (add_right_cancel h), hpre⟩
  have htr : E.trace T' = (fun m => e.η m + -(e.η s)) '' Icc s r := by
    obtain ⟨σ, -, hσm, hσ, hσs⟩ := along_clock H
    obtain ⟨m, hm, h⟩ := hσs T' le_rfl
    have hr : r ∈ Ioc s r := ⟨hsr, le_rfl⟩
    have hmr : m = r := by
      refine le_antisymm hm.2 (le_of_not_gt fun hlt => ?_)
      have h1 := hσm hm hr hlt
      rw [h] at h1
      exact (hσ r hr).1.not_gt h1
    rw [← h, (hσ m hm).2.2, hmr]
  have hcompl : IsPreconnected (E.trace T')ᶜ := by
    rw [htr]
    exact (InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc hsr
      (hηc.add continuousOn_const) fun m hm n hn h => hinj hm hn (add_right_cancel h)).isPreconnected
  have hext2 : E.exterior T' = (E.trace T')ᶜ := by
    rw [hr2.2.1]
    exact ext_eq_compl hK2.comp hcompl
  -- translate to the point
  set r0 := ρ - |y| with hr0
  have hyρ : |y| < ρ := abs_lt.2 ⟨hy.1, hy.2⟩
  have hr0pos : 0 < r0 := by rw [hr0]; linarith
  have hmove : ∀ w ∈ halfDisk r0, (y : ℂ) + w ∈ halfDisk ρ := by
    intro w hw
    refine ⟨show 0 < ((y : ℂ) + w).im by simpa using (show 0 < w.im from hw.1), mem_ball_zero_iff.2 ?_⟩
    have h1 := norm_add_le (y : ℂ) w
    have h2 : ‖w‖ < ρ - |y| := mem_ball_zero_iff.1 hw.2
    rw [norm_real, Real.norm_eq_abs] at h1
    linarith
  have hreal : ∀ x ∈ Ioo (-r0) r0, y + x ∈ Ioo (-ρ) ρ := by
    intro x hx
    have h1 := neg_abs_le y
    have h2 := le_abs_self y
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmaps : ∀ x ∈ Ioo (-r0) r0, Tendsto (fun w => f ((y : ℂ) + w) - z0) (𝓝[IGBlueprint.H] (x : ℂ))
      (𝓝 (f ((y + x : ℝ) : ℂ) - z0)) := by
    intro x hx
    have hx' := hρR _ (hreal x hx)
    refine Tendsto.sub_const ?_ z0
    refine (hfc _ (hax _ hx')).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [ofReal_add]
      exact ((continuous_const.add continuous_id).tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
    · have h1 : ∀ᶠ w in 𝓝[IGBlueprint.H] (x : ℂ), w ∈ ball (0 : ℂ) r0 := by
        refine mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ?_)
        rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
        exact abs_lt.2 ⟨hx.1, hx.2⟩
      filter_upwards [self_mem_nhdsWithin, h1] with w hw hwr
      exact subset_closure (hsub (hmove w ⟨hw, hwr⟩))
  set φ1 : ℂ → ℂ := fun w => f ((y : ℂ) + w) - z0 with hφ1
  set φ2 : ℂ → ℂ := fun w => f ((y : ℂ) + w) - (e.η s + z0) with hφ2
  have hfdm : DifferentiableOn ℂ (fun w => f ((y : ℂ) + w)) (halfDisk r0) :=
    (hfd.mono hsub).comp (differentiableOn_id.const_add _) hmove
  have hmem1 : ∀ w ∈ halfDisk r0, φ1 w ∈ e.exterior q := fun w hw => hext _ (hmove w hw)
  have hmem2 : ∀ w ∈ halfDisk r0, φ2 w ∈ E.exterior T' := by
    intro w hw
    rw [hext2, htr]
    rintro ⟨m, hm, h2⟩
    dsimp only [φ2] at h2
    have h3 : e.η m = f ((y : ℂ) + w) - z0 := by linear_combination h2
    exact hfm _ (hsub (hmove w hw))
      (h3 ▸ (show e.η m ∈ e.trace r from mem_insert_of_mem _ ⟨m, hm.2, rfl⟩))
  obtain ⟨s1, hs1, hs1r, Φ1, hΦ1, hre1, hd1, he1, hj1⟩ := side_reflect hK1 (φ := φ1) hr0pos
    (hfdm.sub_const z0) (fun w hw => hr1.2.1 ▸ hmem1 w hw) (fun x hx => by
      obtain ⟨ht, -, hη⟩ := hτ _ (hreal x hx)
      refine ⟨_, ?_, hmaps x hx⟩
      rw [← hη]
      exact mem_insert_of_mem _ ⟨_, mem_Iic.2 ht.2.le, rfl⟩)
  obtain ⟨s2, hs2, hs2r, Φ2, hΦ2, hre2, hd2, he2, hj2⟩ := side_reflect hK2 (φ := φ2) hr0pos
    (hfdm.sub_const _) (fun w hw => hr2.2.1 ▸ hmem2 w hw) (fun x hx => by
      obtain ⟨ht, -, hη⟩ := hτ _ (hreal x hx)
      refine ⟨f ((y + x : ℝ) : ℂ) - z0 - e.η s, ?_, ?_⟩
      · rw [htr, ← hη]
        exact ⟨_, ⟨ht.1.le, (ht.2.trans hqr).le⟩, (sub_eq_add_neg _ _).symm⟩
      · refine ((hmaps x hx).sub_const (e.η s)).congr fun w => ?_
        dsimp only [φ2]
        ring)
  set s0 := min s1 s2 with hs0
  have hs0pos : 0 < s0 := lt_min hs1 hs2
  have h01 : halfDisk s0 ⊆ halfDisk s1 := Lib.N30_2Fin.halfDisk_mono (min_le_left _ _)
  have h02 : halfDisk s0 ⊆ halfDisk s2 := Lib.N30_2Fin.halfDisk_mono (min_le_right _ _)
  have h0r : halfDisk s0 ⊆ halfDisk r0 := h01.trans (Lib.N30_2Fin.halfDisk_mono hs1r)
  have hball : ∀ {t : ℝ}, 0 < t → ∀ᶠ w in 𝓝[IGBlueprint.H] (0 : ℂ), w ∈ halfDisk t := fun ht =>
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ ht))
  -- the point itself
  obtain ⟨ht, hGy, hηy⟩ := hτ y hy
  have h0I : (0 : ℝ) ∈ Ioo (-r0) r0 := ⟨neg_lt_zero.2 hr0pos, hr0pos⟩
  have hl1 : Tendsto φ1 (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (e.η (τ y))) := by
    have := hmaps 0 h0I
    rwa [ofReal_zero, add_zero, ← hηy] at this
  have hl2 : Tendsto φ2 (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (e.η (τ y) - e.η s)) := by
    refine (hl1.sub_const (e.η s)).congr fun w => ?_
    dsimp only [φ1, φ2]
    ring
  have hb1 : e.η (τ y) ≠ 0 := hne _ (ht.2.trans hqr).le
  have hb2 : e.η (τ y) - e.η s ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have := hinj ⟨ht.1.le, (ht.2.trans hqr).le⟩ (left_mem_Icc.2 hsr.le) h
    linarith [ht.1]
  -- the two logarithms of the exterior chart
  have hf1 := IGBlueprint.Lib.N24_3Fin.ray_spec hg hqT
  have hf2 := IGBlueprint.Lib.N24_3Fin.ray_spec hE.1 (le_refl T')
  have hQ1 := IGBlueprint.Lib.N21_3.extLog_Q_spec hf1
  have hQ2 := IGBlueprint.Lib.N21_3.extLog_Q_spec hf2
  have hL1 := IGBlueprint.Lib.N21_3.extLog_L_spec hf1
  have hL2 := IGBlueprint.Lib.N21_3.extLog_L_spec hf2
  dsimp only at hQ1 hQ2 hL1 hL2
  set Q1 := e.extLog q (fun x => x * e.jCoord q x / Real.exp q) with hQ1d
  set Q2 := E.extLog T' (fun x => x * E.jCoord T' x / Real.exp T') with hQ2d
  set M1 := e.extLog q (fun x => -x ^ 2 * deriv (e.jCoord q) x / Real.exp q) with hM1d
  set M2 := E.extLog T' (fun x => -x ^ 2 * deriv (E.jCoord T') x / Real.exp T') with hM2d
  have hc1 : DifferentiableOn ℂ φ1 (halfDisk s0) := (hfdm.sub_const z0).mono h0r
  have hc2 : DifferentiableOn ℂ φ2 (halfDisk s0) := (hfdm.sub_const _).mono h0r
  have hm1 : MapsTo φ1 (halfDisk s0) (e.exterior q) := fun w hw => hmem1 w (h0r hw)
  have hm2 : MapsTo φ2 (halfDisk s0) (E.exterior T') := fun w hw => hmem2 w (h0r hw)
  have hΦc1 : ContinuousOn Φ1 (halfDisk s0) := fun w hw =>
    (hΦ1 w (h01 hw).2).continuousAt.continuousWithinAt
  have hΦc2 : ContinuousOn Φ2 (halfDisk s0) := fun w hw =>
    (hΦ2 w (h02 hw).2).continuousAt.continuousWithinAt
  have hΦl1 : Tendsto Φ1 (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (Φ1 0)) :=
    (hΦ1 0 (mem_ball_self hs1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hΦl2 : Tendsto Φ2 (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (Φ2 0)) :=
    (hΦ2 0 (mem_ball_self hs2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hQlim : ∀ {Q Φ φ : ℂ → ℂ} {b : ℂ} {τ0 : ℝ}, ContinuousOn (fun w => Q (φ w)) (halfDisk s0) →
      ContinuousOn Φ (halfDisk s0) → Tendsto Φ (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (Φ 0)) →
      Tendsto φ (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 b) → b ≠ 0 →
      (∀ w ∈ halfDisk s0, exp (Q (φ w)) = φ w * exp (Φ w) / Real.exp τ0) →
      ∃ L, Tendsto (fun w => Q (φ w)) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 L) := by
    intro Q Φ φ b τ0 hQc hΦc hΦl hφl hb0 hQe
    obtain ⟨L, hL⟩ := tendsto_of_exp (h := fun w => Q (φ w) - Φ w) hs0pos (hQc.sub hΦc)
      (c := b / Real.exp τ0) (div_ne_zero hb0 (ofReal_ne_zero.2 (Real.exp_pos _).ne')) (by
        refine (hφl.div_const _).congr' ?_
        filter_upwards [hball hs0pos] with w hw
        rw [exp_sub, hQe w hw]
        field_simp [exp_ne_zero]
        try ring)
    exact ⟨_, (hL.add hΦl).congr fun w => by ring⟩
  obtain ⟨LQ1, hLQ1⟩ := hQlim (Q := Q1) (Φ := Φ1) (φ := φ1) (b := e.η (τ y)) (τ0 := q)
    (hQ1.1.continuousOn.comp hc1.continuousOn hm1) hΦc1 hΦl1 hl1 hb1 (fun w hw => by
      rw [hQ1.2.2 _ (hm1 hw), he1 w (h01 hw), hr1.2.2])
  obtain ⟨LQ2, hLQ2⟩ := hQlim (Q := Q2) (Φ := Φ2) (φ := φ2) (b := e.η (τ y) - e.η s) (τ0 := T')
    (hQ2.1.continuousOn.comp hc2.continuousOn hm2) hΦc2 hΦl2 hl2 hb2 (fun w hw => by
      rw [hQ2.2.2 _ (hm2 hw), he2 w (h02 hw), hr2.2.2])
  -- the difference of the logarithms of the derivatives
  have hdl : ∀ {Φ : ℂ → ℂ} {t : ℝ}, 0 < t → AnalyticOnNhd ℂ Φ (ball 0 t) →
      Tendsto (deriv Φ) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (deriv Φ 0)) := fun ht hΦ =>
    (hΦ.deriv 0 (mem_ball_self ht)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd10 : deriv Φ1 0 ≠ 0 := fun h => by rw [h] at hd1; exact lt_irrefl _ hd1.2
  have hd20 : deriv Φ2 0 ≠ 0 := fun h => by rw [h] at hd2; exact lt_irrefl _ hd2.2
  have hfne : ∀ w ∈ halfDisk s0, deriv φ1 w ≠ 0 ∧ deriv φ2 w = deriv φ1 w := by
    intro w hw
    have hin : InjOn φ1 (halfDisk r0) := by
      intro a ha b hb h
      have h1 : f ((y : ℂ) + a) = f ((y : ℂ) + b) := sub_left_inj.1 h
      exact add_left_cancel (hfi (subset_closure (hsub (hmove a ha))) (subset_closure (hsub (hmove b hb))) h1)
    refine ⟨IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn (Lib.N30_2Fin.isOpen_halfDisk r0)
      (hfdm.sub_const z0) hin (h0r hw), ?_⟩
    simp only [φ1, φ2, deriv_sub_const]
  have hq1 : ∀ w ∈ halfDisk s0, deriv Φ1 w ≠ 0 ∧ deriv Φ2 w ≠ 0 := by
    intro w hw
    have hO := Lib.N30_2Fin.isOpen_halfDisk s0
    have key : ∀ {K : Set ℂ} (hK : Hull K) {φ Φ : ℂ → ℂ}, φ w ∈ ext K →
        deriv (J K) (φ w) * deriv φ w = exp (Φ w) * deriv Φ w → deriv φ w ≠ 0 → deriv Φ w ≠ 0 := by
      intro K hK φ Φ hm hj hφ h
      rw [h, mul_zero] at hj
      rcases mul_eq_zero.1 hj with h1 | h1
      · rw [(hK.J_deriv hm).deriv, inv_eq_zero] at h1
        have h2 := hK.F_J hm
        exact hK.deriv_F_ne (hK.J_mem hm) h1
      · exact hφ h1
    exact ⟨key hK1 (hr1.2.1 ▸ hm1 hw) (hj1 w (h01 hw)) (hfne w hw).1,
      key hK2 (hr2.2.1 ▸ hm2 hw) (hj2 w (h02 hw)) ((hfne w hw).2 ▸ (hfne w hw).1)⟩
  have hMlim : ∃ L, Tendsto (fun w => M1 (φ1 w) - M2 (φ2 w)) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 L) := by
    set h : ℂ → ℂ := fun w => (M1 (φ1 w) - M2 (φ2 w)) - (Φ1 w - Φ2 w) with hh
    have hhc : ContinuousOn h (halfDisk s0) :=
      ((hL1.1.continuousOn.comp hc1.continuousOn hm1).sub (hL2.1.continuousOn.comp hc2.continuousOn hm2)).sub
        (hΦc1.sub hΦc2)
    set c : ℂ := (e.η (τ y)) ^ 2 * deriv Φ1 0 * Real.exp T' /
      ((e.η (τ y) - e.η s) ^ 2 * deriv Φ2 0 * Real.exp q) with hc
    have hexpne : ∀ t : ℝ, ((Real.exp t : ℝ) : ℂ) ≠ 0 := fun t => ofReal_ne_zero.2 (Real.exp_pos t).ne'
    have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb1) hd10) (hexpne _))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb2) hd20) (hexpne _))
    have hlim : Tendsto (fun w => (φ1 w) ^ 2 * deriv Φ1 w * Real.exp T' /
        ((φ2 w) ^ 2 * deriv Φ2 w * Real.exp q)) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 c) :=
      (((hl1.pow 2).mul (hdl hs1 hΦ1)).mul_const _).div (((hl2.pow 2).mul (hdl hs2 hΦ2)).mul_const _)
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb2) hd20) (hexpne _))
    obtain ⟨L, hL⟩ := tendsto_of_exp (h := h) hs0pos hhc hc0 (hlim.congr' (by
      filter_upwards [hball hs0pos] with w hw
      have hφ := (hfne w hw).1
      have hφ' := (hfne w hw).2
      have e1 : deriv (e.jCoord q) (φ1 w) = exp (Φ1 w) * deriv Φ1 w / deriv φ1 w := by
        rw [hr1.2.2, eq_div_iff hφ]
        exact hj1 w (h01 hw)
      have e2 : deriv (E.jCoord T') (φ2 w) = exp (Φ2 w) * deriv Φ2 w / deriv φ1 w := by
        rw [hr2.2.2, eq_div_iff hφ, ← hφ']
        exact hj2 w (h02 hw)
      have h20 : φ2 w ≠ 0 := by
        intro h0
        have := hmem2 w (h0r hw)
        rw [hext2, h0] at this
        exact this (mem_insert _ _)
      have h10 : φ1 w ≠ 0 := by
        intro h0
        have := Hull.ext_disjoint (hr1.2.1 ▸ hm1 hw)
        rw [h0] at this
        exact this hK1.zero
      simp only [hh]
      rw [exp_sub, exp_sub, exp_sub, hL1.2.2 _ (hm1 hw), hL2.2.2 _ (hm2 hw), e1, e2]
      have := (hq1 w hw).2
      field_simp [exp_ne_zero, hexpne]
      try ring))
    exact ⟨_, (hL.add (hΦl1.sub hΦl2)).congr fun w => by simp only [hh]; ring⟩
  obtain ⟨LM, hLM⟩ := hMlim
  -- the difference as a function with an argument jump
  have hJ1 : ∀ t : ℝ, ArgJump fun w => arg (1 - e.jCoord q (φ1 w) * cis (-t)) :=
    argJump_coord hs1 hΦ1 hre1 hd1 fun w hw => by rw [he1 w hw, hr1.2.2]
  have hJ2 : ∀ t : ℝ, ArgJump fun w => arg (1 - E.jCoord T' (φ2 w) * cis (-t)) :=
    argJump_coord hs2 hΦ2 hre2 hd2 fun w hw => by rw [he2 w hw, hr2.2.2]
  have hre : ∀ {F : ℂ → ℂ} {L : ℂ}, Tendsto F (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 L) →
      ArgJump (fun w => (F w).re) ∧ ArgJump (fun w => (F w).im) := fun h =>
    ⟨argJump_of_tendsto ((continuous_re.tendsto _).comp h), argJump_of_tendsto ((continuous_im.tendsto _).comp h)⟩
  have hGl : Tendsto (fun w => G ((y : ℂ) + w)) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (G y)) := by
    refine (hGc _ (hax _ (hρR y hy))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 : Tendsto (fun w : ℂ => (y : ℂ) + w) (𝓝 0) (𝓝 (y : ℂ)) :=
        Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [hball hr0pos] with w hw
      exact subset_closure (hsub (hmove w hw))
  have hq : (Seed.flow k α β).q = (Seed.flow k 0 0).q := rfl
  have hσ : (Seed.flow k α β).σ = (Seed.flow k 0 0).σ := rfl
  have hD : ArgJump fun w => D ((y : ℂ) + w) := by
    set p := Seed.flow k α β with hp'
    set p0 := Seed.flow k 0 0 with hp0
    have hW1 := ArgJump.harmonic hJ1 (e.lifted p.ρ q) p.q p.C
    have hW2 := ArgJump.harmonic hJ2 (E.lifted p0.ρ T') p0.q p0.C
    have hC : ArgJump fun w =>
        (p.a * (Q1 (φ1 w)).im - p0.a * (Q2 (φ2 w)).im) - p.σ * (M1 (φ1 w) - M2 (φ2 w)).im
          + (p.b * (Q1 (φ1 w)).re - p0.b * (Q2 (φ2 w)).re) + (p.b * q - p0.b * T') :=
      (((((hre hLQ1).2.const_mul _).sub ((hre hLQ2).2.const_mul _)).sub ((hre hLM).2.const_mul _)).add
        (((hre hLQ1).1.const_mul _).sub ((hre hLQ2).1.const_mul _))).add (argJump_const _)
    have hall := (((hW1.sub hW2).add hC).sub (((hre hGl).2.const_mul α).add ((hre hGl).1.const_mul β))).sub
      (argJump_const (n * period k))
    obtain ⟨C, L, hl⟩ := hall
    refine ⟨C, L, hl.congr' ?_⟩
    filter_upwards [hball hs0pos] with w hw
    have hwρ := hmove w (h0r hw)
    have h1 : (e.absolute q).mean p q (φ1 w) = e.extMean p q (φ1 w) := by
      have h2 : (e.absolute q).exterior q = e.exterior q := by
        rw [IGBlueprint.Lib.N22_1.exterior_absolute, min_self]
      unfold PlaneRay.mean
      rw [if_pos (by rw [h2]; exact hm1 hw), IGBlueprint.Lib.N22_1.extMean_absolute le_rfl]
    have h3 : E.mean p0 T' (φ2 w) = E.extMean p0 T' (φ2 w) := if_pos (hm2 hw)
    have h4 : D ((y : ℂ) + w) = (e.absolute q).mean p q (φ1 w)
        - (E.mean p0 T' (φ2 w) + α * (G ((y : ℂ) + w)).im + β * (G ((y : ℂ) + w)).re + n * period k) := rfl
    have h5 : p.σ = p0.σ := hσ
    rw [h4, h1, h3]
    unfold PlaneRay.extMean PlaneRay.chartTerm
    simp only [← hQ1d, ← hQ2d, ← hM1d, ← hM2d, sub_im, ← h5]
    ring
  -- back to the point, and density of the fresh points
  obtain ⟨C, L, hl⟩ := hD
  have hback : Tendsto (fun z : ℂ => z - y) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝[IGBlueprint.H] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun z : ℂ => z - (y : ℂ)) (𝓝 (y : ℂ)) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show 0 < (z - y).im
      simpa using (show 0 < z.im from hz)
  have hl' : Tendsto (fun z => D z - C * arg (z - y)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 L) := by
    refine (hl.comp hback).congr fun z => ?_
    simp only [Function.comp_apply, add_sub_cancel]
  refine tendsto_zero_of_dense (δ := r0) hr0pos (Z := {x | f x - z0 ∉ e.trace s}) ?_ hl' fun x hx => ?_
  swap
  · have h1 : x ∈ Ioo (-ρ) ρ := by
      have h2 := neg_abs_le y
      have h3 := le_abs_self y
      exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    exact hz x h1 hx.2
  intro x0 hx0
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set d := min ε (min (x0 - (y - r0)) (y + r0 - x0)) / 2 with hd
  have hdpos : 0 < d := half_pos (lt_min hε (lt_min (by linarith [hx0.1]) (by linarith [hx0.2])))
  have hdε : d < ε := (half_lt_self (lt_min hε (lt_min (by linarith [hx0.1]) (by linarith [hx0.2])))).trans_le
    (min_le_left _ _)
  have hdl' : d < x0 - (y - r0) := (half_lt_self (lt_min hε (lt_min (by linarith [hx0.1])
    (by linarith [hx0.2])))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdr : d < y + r0 - x0 := (half_lt_self (lt_min hε (lt_min (by linarith [hx0.1])
    (by linarith [hx0.2])))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hIρ : ∀ x ∈ Icc (x0 - d) (x0 + d), x ∈ Ioo (y - r0) (y + r0) ∧ x ∈ Ioo (-ρ) ρ := by
    intro x hx
    have h1 : x ∈ Ioo (y - r0) (y + r0) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := neg_abs_le y
    have h3 := le_abs_self y
    exact ⟨h1, by linarith [h1.1], by linarith [h1.2]⟩
  have hab : x0 - d ≤ x0 + d := by linarith
  have hhc : ContinuousOn (fun x : ℝ => f x - z0) (Icc (x0 - d) (x0 + d)) :=
    (hfc.comp continuous_ofReal.continuousOn fun x hx => hax x (hρR x (hIρ x hx).2)).sub continuousOn_const
  have hτne : τ (x0 - d) ≠ τ (x0 + d) := by
    intro h
    have ha := (hIρ _ (left_mem_Icc.2 hab)).2
    have hb := (hIρ _ (right_mem_Icc.2 hab)).2
    have h1 : f ((x0 - d : ℝ) : ℂ) = f ((x0 + d : ℝ) : ℂ) := by
      have h2 := (hτ _ ha).2.2
      rw [h, (hτ _ hb).2.2] at h2
      exact (sub_left_inj.1 h2).symm
    have h3 := ofReal_injective (hfi (hax _ (hρR _ ha)) (hax _ (hρR _ hb)) h1)
    linarith
  obtain ⟨x, hx, hxf⟩ := exists_fresh_between hg hqT (hinj.mono (Icc_subset_Icc_right hqr.le))
    (hηc.mono (Icc_subset_Icc_right hqr.le)) hab hhc (τ := τ) (fun x hx => by
      have h1 := hτ x (hIρ x hx).2
      exact ⟨⟨h1.1.1.le, h1.1.2.le⟩, h1.2.2⟩) (lt_or_gt_of_ne hτne)
  refine ⟨x, ⟨(hIρ x hx).1, hxf⟩, lt_of_le_of_lt ?_ hdε⟩
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

end IGBlueprint.PrintedP5
