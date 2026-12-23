import IGBlueprint.Lib.N72_9FinTchTst
import IGBlueprint.Lib.N72_9FinTchArc
import IGBlueprint.Lib.N72_9FinSwpFil
import IGBlueprint.Lib.N53_2FinTra

/-!
# Node 72.9: `TouchStep`

`touch_det`: a path which visits its swallowed points, whose free points come from the arc, and which is in the chart of a pole a prefix of a `Dent`
chord, comes close to the circle only at the closed arc. `touchStep`: **`TouchStep`**.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinTch
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Free)
open IGBlueprint.Lib.N72_2Fin (Whole)
open IGBlueprint.Lib.N72_9FinSwp (Fl)

theorem disc_cl : closure disc = pt '' closedBall 0 1 := by
  rw [show disc = pt '' ball 0 1 from rfl, ← N46_3Fin.ball_cl]
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) (image_closure_subset_closure_image OnePoint.continuous_coe)
  rw [N46_3Fin.ball_cl]
  exact ((isCompact_closedBall 0 1).image OnePoint.continuous_coe).isClosed

/-- **The deterministic part.** `F` is the chart of the disk from the opening to the pole `e`. -/
theorem touch_det {r : Radial} {t : ℝ≥0} {F : SphereMap} {e : ℝ} {c : Curve} {τ : ℝ} (hr : Whole r) (he : e ∈ Ioo (0 : ℝ) fullTurn)
    (hF : ChordChart F disc (pt 1) (cpt e)) (hFi : InjOn F (closure half)) (hpole : cis e ∉ r.trace t) (hc : Dent c) (hcl : c.trace = closure half)
    (hτ : τ ∈ Icc (0:ℝ) 1) (harc : pt '' r.trace t = F '' past c τ) {y : ℝ} (hy : cis y ∈ closure (r.dom t))
    (hN : ∃ N ∈ 𝓝 (cis y), ∀ b : ℝ, cis b ∈ N → cis b ∈ r.trace t) : False := by
  have hFc : ContinuousOn F (closure half) := hF.1.2
  have hpc : past c τ ⊆ closure half := by rw [← hcl]; exact image_mono (Icc_subset_Icc_right hτ.2)
  obtain ⟨θ, hθ⟩ := N72_11Fin.chartStep F e he hF
  have hline : ∀ z : ℝ, realPt z ∈ closure half := N9_8.realPt_mem_closure_half
  have hcirc : ∀ z : ℝ, ∃ b : ℝ, F (realPt z) = cpt b := fun z => by
    by_cases h : z = 0
    · refine ⟨0, ?_⟩
      rw [h, show realPt 0 = pt 0 by simp [realPt], hF.2.1]; simp [cpt, cis]
    · exact ⟨_, (hθ.mem z h).2⟩
  have hbij : F '' half = disc := hF.1.1.2.2.1.image_eq
  have hcD : ∀ b : ℝ, cpt b ∉ disc := fun b ⟨u, hu, h⟩ => by
    have h1 : u = cis b := OnePoint.coe_injective h
    have h2 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
    rw [h1, show ‖cis b‖ = 1 from Complex.norm_exp_ofReal_mul_I b] at h2
    exact lt_irrefl _ h2
  obtain ⟨N, hN, hNt⟩ := hN
  -- the point of the line below `cis y`
  obtain ⟨q, hq, hqy⟩ : cpt y ∈ F '' past c τ := harc ▸ ⟨_, hNt y (mem_of_mem_nhds hN), rfl⟩
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, q = realPt x := by
    induction q using OnePoint.rec with
    | infty =>
      exfalso
      have h1 : cpt y = cpt e := hqy.symm.trans hF.2.2
      exact hpole ((OnePoint.coe_injective h1 : cis y = cis e) ▸ hNt y (mem_of_mem_nhds hN))
    | coe z =>
      have h1 : 0 ≤ z.im := N9_4Fin.mem_shut.1 (hpc hq)
      rcases eq_or_lt_of_le h1 with h2 | h2
      · exact ⟨z.re, congrArg pt (Complex.ext rfl (by simpa using h2.symm))⟩
      · exact (hcD y (hqy ▸ hbij ▸ mem_image_of_mem F ⟨z, h2, rfl⟩)).elim
  -- a whole interval of the line about it is visited
  obtain ⟨a, b, hab, hI⟩ : ∃ a b : ℝ, x ∈ Ioo a b ∧ ∀ z ∈ Ioo a b, realPt z ∈ past c τ := by
    have h1 : Continuous fun z : ℝ => F (realPt z) := hFc.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hline
    have h2 : pt '' N ∈ 𝓝 (F (realPt x)) := by rw [hqy]; exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hN
    obtain ⟨a, b, hab, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 (h1.continuousAt.preimage_mem_nhds h2)
    refine ⟨a, b, hab, fun z hz => ?_⟩
    obtain ⟨b', hb'⟩ := hcirc z
    obtain ⟨n, hn, e1⟩ : F (realPt z) ∈ pt '' N := h3 hz
    have e2 : n = cis b' := OnePoint.coe_injective (e1.trans hb')
    obtain ⟨p, hp, e3⟩ : cpt b' ∈ F '' past c τ := harc ▸ ⟨_, hNt b' (e2 ▸ hn), rfl⟩
    rw [← hFi (hpc hp) (hline z) (e3.trans hb'.symm)]; exact hp
  obtain ⟨O, hO, hxO, hOp⟩ := hc.fat τ hτ a b x hab.1 hab.2 hI
  -- the rest of the closed half-plane goes to a compact set which misses `cis y`
  have hZ : IsClosed (F '' (closure half \ O)) :=
    ((isClosed_closure.isCompact.diff hO).image_of_continuousOn (hFc.mono sdiff_subset)).isClosed
  have hyZ : cis y ∈ pt ⁻¹' (F '' (closure half \ O))ᶜ := by
    rintro ⟨p, hp, h⟩
    have := hFi hp.1 (hline x) (h.trans hqy.symm)
    exact hp.2 (this ▸ hxO)
  obtain ⟨u, hu, hud⟩ := mem_closure_iff.1 hy _ (hZ.isOpen_compl.preimage OnePoint.continuous_coe) hyZ
  have hud' : u ∈ D \ r.trace t := by
    rw [N72_2Fin.Fo.w_dom hr] at hud; exact connectedComponentIn_subset _ _ hud
  obtain ⟨p, hp, hpu⟩ : pt u ∈ F '' half := by rw [hbij]; exact mem_image_of_mem pt hud'.1
  have hpO : p ∈ O := by
    by_contra h
    exact hu ⟨p, ⟨subset_closure hp, h⟩, hpu⟩
  obtain ⟨v, hv, h⟩ : pt u ∈ pt '' r.trace t := by rw [harc, ← hpu]; exact mem_image_of_mem F (hOp ⟨hpO, hp⟩)
  exact hud'.2 (OnePoint.coe_injective h ▸ hv)

/-- **`TouchStep`.** -/
theorem touchStep : N72_9FinCov.TouchStep := by
  have hp : boundaryConeExample.good := N72_9Fin.Cut.ex_good (half_pos N72_9Fin.Cut.period_pos)
  have hc : -2 < boundaryConeExample.c := by rw [N72_9FinCov.ex_c]; norm_num
  obtain ⟨E, hE, hgood, hae⟩ := N72_2Fin.Fo.followStep boundaryConeExample hp hc
  have h1 : ∀ᵐ x ∂boundaryConeExample.markedLaw, ∀ d ∈ E, Dent (d.path 8 x.2) ∧ (d.path 8 x.2).start = pt 0 ∧ (d.path 8 x.2).trace = closure half := by
    refine (ae_ball_iff hE).2 fun d hd => ?_
    have g := hgood d hd
    obtain ⟨θ, hθ⟩ := N72_11Fin.chartStep _ _ g.mem g.chart
    have hcum : ∀ s r, 0 ≤ r → d.word.cum s r = 0 := fun s r hr => by
      obtain ⟨r', h4, h5⟩ := ((N72_9FinSwp.cum_right_near d.word s r).and self_mem_nhdsWithin).exists
      rw [← h4]; exact N72_9FinSwp.frame_cum g hθ s (hr.trans_lt h5)
    have hw : d.word.filling 8 := ⟨g.legal, fun s r hr => by rw [hcum s r hr]; unfold crit; norm_num⟩
    exact ae_of_ae_map g.meas (g.law.ae_le (dent_ae le_rfl hw fun s r hr => (hcum s r hr).ge))
  filter_upwards [hae, h1, N72_2Fin.lifeStep _ hp hc, N72_2Fin.spanStep _ hp hc, arc_marked hp hc, N72_9FinSwp.fl_marked]
    with x hx hd hl hs ⟨hA, hW0, hfree⟩ hfl t ht y hy
  obtain ⟨d, hdE, -, -, hde, τ, hτ, harc⟩ := hx t (hs t (N72_2Fin.before_of_lt ht))
  have g := hgood d hdE
  obtain ⟨d1, -, d3⟩ := hd d hdE
  by_contra hn
  refine touch_det hl.1 g.mem g.chart g.inj hde.2 d1 d3 hτ ?_ hy ⟨_, isClosed_closure.isOpen_compl.mem_nhds hn, fun b hb => ?_⟩
  · have h2 : ((d.path 8 x.2).part 0 τ).trace = past (d.path 8 x.2) τ := N15_1.trace_part _ le_rfl hτ.1 hτ.2
    rw [← hl.1.arc_trace, harc, ← h2]
    refine N53_2Fin.trace_map_on (g.cont.mono ?_)
    rw [← d3]
    exact N6_4Fin.trace_part_sub le_rfl hτ.1 hτ.2
  · by_contra hbt
    by_cases h3 : cis b ∈ closure (x.1.dom t)
    · refine hb (subset_closure (hfree t b ⟨fun s hs' h => hbt ⟨s, ⟨bot_le, hs'⟩, h⟩, h3⟩))
    · by_cases h4 : cis b = 1
      · refine hbt ⟨0, ⟨le_rfl, bot_le⟩, ?_⟩
        show radialTip x.1.W 0 = _
        rw [N38_3Fin.tip_zero hA, hW0, h4]; simp [cis]
      · exact hbt (hfl t d.e b hde h3 h4)

end IGBlueprint.Lib.N72_9FinTch
