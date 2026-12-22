import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N25_6ObservationCaps
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N5_4CalibratedChart
import IGBlueprint.Lib.N27_1_WallStart
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data

/-! Piece 4.06 of the first half of node 27.1: a flat chart of the observation disk and one
launch cap for every rational index of the chart. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Half

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025
  N20_0 N22_1 N21_3 N25_6 LQGMetric
open InteractingSLE.WangWu (jordanIn)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- A normalized flat chart of a Jordan observation at a launch point of its boundary. The pole
goes to a top point of the boundary, so no second real point is needed. -/
theorem flat_chart {V Γ : Set ℂ} (hΓ : JordanMap.IsJordanCurve Γ) (hV : V = jordanIn Γ)
    (hVo : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (h0Γ : (0:ℂ) ∈ Γ) {ρ : ℝ} (hρ : 0 < ρ)
    (hcol : ball (0:ℂ) ρ ∩ IGBlueprint.H ⊆ V) :
    ∃ G : SphereMap, ContinuousOn G (closure half) ∧ InjOn G (closure half) ∧
      G '' closure half = pt '' closure V ∧ G (pt 0) = pt 0 ∧
      IsConformalBijection (localCoord G) IGBlueprint.H V ∧ MapsTo G half half ∧
      ∃ d > 0, ∃ a : ℂ → ℝ, Lift IGBlueprint.H (localCoord G) a ∧
        (∀ t ∈ Ioo (-d) d, G (realPt t) = realPt (localCoord G t).re) ∧
        (∀ t ∈ Ioo (-d) d, Tendsto a (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0)) := by
  have hfr : frontier V = Γ := by rw [hV, InteractingSLE.WangWu.frontier_jordanIn hΓ]
  have hbd : Bornology.IsBounded V := hV.symm ▸ InteractingSLE.WangWu.isBounded_jordanIn hΓ
  have hK : IsCompact (closure V) := hbd.isCompact_closure
  have hρ2 : ((ρ/2 : ℝ) : ℂ) * Complex.I ∈ V := by
    refine hcol ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · show 0 < (((ρ/2 : ℝ) : ℂ) * Complex.I).im
      simp
      linarith
  -- a top point of the closure lies on the boundary, off the real line
  obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn ⟨_, subset_closure hρ2⟩
    Complex.continuous_im.continuousOn
  have hpim : 0 < p.im :=
    lt_of_lt_of_le (show 0 < (((ρ/2 : ℝ) : ℂ) * Complex.I).im by simp; linarith)
      (hpmax (subset_closure hρ2))
  have hpV : p ∉ V := by
    intro h
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hVo p h
    have h1 : p + ((ε/2 : ℝ) : ℂ) * Complex.I ∈ V := by
      refine hsub ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have h2 : (p + ((ε/2 : ℝ) : ℂ) * Complex.I).im ≤ p.im := hpmax (subset_closure h1)
    simp at h2
    linarith
  have hpΓ : p ∈ Γ := by
    rw [← hfr, hVo.frontier_eq]
    exact ⟨hp, hpV⟩
  have h0p : (0:ℂ) ≠ p := fun h => by
    rw [← h] at hpim
    exact lt_irrefl _ hpim
  have htwo := N25_6.exists_two_ended_jordan_chart hΓ h0Γ hpΓ h0p
  dsimp only at htwo
  rw [← hV] at htwo
  obtain ⟨G, hGc, hGi, hGim, hG0, hGp, hG⟩ := htwo
  obtain ⟨hfin, -, -⟩ := N5_4.coord_on_closed_half hGc hGi hGim
  have hinH (z : ℂ) (hz : 0 ≤ z.im) : pt z ∈ closure half := by
    refine image_closure_subset_closure_image (show Continuous pt from OnePoint.continuous_coe)
      (mem_image_of_mem pt ?_)
    have e : closure IGBlueprint.H = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOf_lt_im 0
    rw [e]
    exact hz
  have hreal (t : ℝ) : realPt t ∈ closure half := hinH t (by simp)
  have h00 : realPt 0 = pt 0 := by
    show pt ((0:ℝ):ℂ) = pt 0
    rw [Complex.ofReal_zero]
  set G' := Function.invFunOn G (closure half) with hG'
  have hm (z : ℂ) (hz : z ∈ closure V) : G' (pt z) ∈ closure half ∧ G (G' (pt z)) = pt z := by
    have h : pt z ∈ G '' closure half := hGim.symm ▸ mem_image_of_mem pt hz
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hleft (w : Sph) (hw : w ∈ closure half) : G' (G w) = w := hGi.leftInvOn_invFunOn hw
  have hG'c : ContinuousOn G' (pt '' closure V) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨G '' (C ∩ closure half), ((IsClosed.isCompact isClosed_closure).inter_left
      hC |>.image_of_continuousOn (hGc.mono inter_subset_right)).isClosed, ?_⟩
    ext u
    constructor
    · rintro ⟨huC, z, hz, rfl⟩
      exact ⟨⟨G' (pt z), ⟨huC, (hm z hz).1⟩, (hm z hz).2⟩, z, hz, rfl⟩
    · rintro ⟨⟨w, ⟨hwC, hw⟩, rfl⟩, hu⟩
      refine ⟨?_, hu⟩
      show G' (G w) ∈ C
      rw [hleft w hw]
      exact hwC
  set Ψ : ℂ → ℂ := fun z => value (G' (pt z)) with hΨ
  have hpt (z : ℂ) (hz : z ∈ closure V) (hzp : z ≠ p) : pt (Ψ z) = G' (pt z) := by
    have h : G' (pt z) ≠ OnePoint.infty := by
      intro h
      have h1 := (hm z hz).2
      rw [h] at h1
      exact hzp (OnePoint.coe_injective (h1.symm.trans hGp))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h
    show pt (value (G' (pt z))) = G' (pt z)
    rw [← hw]
    rfl
  have hInv : ∀ z ∈ closure V, z ≠ p → G (pt (Ψ z)) = pt z := by
    intro z hz hzp
    rw [hpt z hz hzp]
    exact (hm z hz).2
  have hΨc : ContinuousOn Ψ (closure V \ {p}) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun u => G' (pt u)) (closure V \ {p}) z :=
      (hG'c (pt z) (mem_image_of_mem pt hz.1)).comp
        (show Continuous pt from OnePoint.continuous_coe).continuousWithinAt
        (fun u hu => mem_image_of_mem pt hu.1)
    have h2 : ContinuousAt value (G' (pt z)) := by
      rw [← hpt z hz.1 hz.2]
      refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff
        (g := value) (x := Ψ z)).1 ?_
      exact continuousAt_id
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun u => G' (pt u))
      (x := z) h2 h1
  have hΨm : MapsTo Ψ V IGBlueprint.H := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hG.2.surjOn hz
    have hwc : pt w ∈ closure half := subset_closure (mem_image_of_mem pt hw)
    obtain ⟨u, -, hu⟩ : G (pt w) ∈ pt '' closure V := hGim ▸ mem_image_of_mem G hwc
    have huz : u = z := by
      rw [← he]
      show u = value (G (pt w))
      rw [← hu]
      rfl
    have h1 : G' (pt z) = pt w := by
      rw [← huz, hu]
      exact hleft _ hwc
    show value (G' (pt z)) ∈ IGBlueprint.H
    rw [h1]
    exact hw
  have hΨ0 : Ψ ((0:ℝ):ℂ) = ((0:ℝ):ℂ) := by
    have h1 : G' (pt 0) = pt 0 := by
      have h := hleft (pt 0) (h00 ▸ hreal 0)
      rwa [hG0] at h
    show value (G' (pt ((0:ℝ):ℂ))) = ((0:ℝ):ℂ)
    rw [Complex.ofReal_zero, h1]
    rfl
  have h0V : (0:ℂ) ∈ closure V := by
    have h : (0:ℂ) ∈ frontier V := hfr.symm ▸ h0Γ
    exact frontier_subset_closure h
  have h₀ : UpperCollar IGBlueprint.H G 0 :=
    N5_4.chart_upperCollar hVH hGc hGi hGim hG hΨc hΨm hInv hpV hpim hΨ0
      (by rwa [Complex.ofReal_zero]) hρ (by rwa [Complex.ofReal_zero])
  -- a second real point inside the collar at the origin
  obtain ⟨δ, hδ, -, -, -, hcr, hcm⟩ := id h₀
  have hcont : Continuous fun t : ℝ => G (realPt t) :=
    hGc.comp_continuous ((show Continuous pt from OnePoint.continuous_coe).comp
      Complex.continuous_ofReal) hreal
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), G (realPt t) ∈ pt '' ball (0:ℂ) ρ := by
    refine hcont.continuousAt.preimage_mem_nhds
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ?_)
    rw [h00, hG0]
    exact mem_image_of_mem pt (mem_ball_self hρ)
  obtain ⟨b, ⟨hbρ, hbδ⟩, hb0⟩ : ∃ b : ℝ,
      (G (realPt b) ∈ pt '' ball (0:ℂ) ρ ∧ b < δ) ∧ 0 < b :=
    (((hnear.and (eventually_lt_nhds hδ)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  set x : ℝ := (value (G (realPt b))).re with hx
  have hbx : G (realPt b) = realPt x := hcr b ⟨by linarith, by linarith⟩
  have hx0 : 0 < x := by
    have h := hcm (show (0:ℝ) ∈ Ioo (0-δ) (0+δ) from ⟨by linarith, by linarith⟩)
      (show b ∈ Ioo (0-δ) (0+δ) from ⟨by linarith, by linarith⟩) hb0
    have h1 : (value (G (realPt 0))).re = 0 := by
      rw [h00, hG0]
      simp [value, pt]
    simpa only [h1] using h
  have hxρ : |x| < ρ := by
    obtain ⟨z, hz, he⟩ := hbρ
    rw [hbx] at he
    have h : z = (x:ℂ) := OnePoint.coe_injective he
    rw [h, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
    exact hz
  have hΨx : Ψ (x:ℂ) = (b:ℂ) := by
    have h1 : G' (pt (x:ℂ)) = realPt b := by
      have h := hleft (realPt b) (hreal b)
      rw [hbx] at h
      exact h
    show value (G' (pt (x:ℂ))) = (b:ℂ)
    rw [h1]
    rfl
  have hxV : (x:ℂ) ∈ closure V := by
    obtain ⟨u, hu, he⟩ : G (realPt b) ∈ pt '' closure V :=
      hGim ▸ mem_image_of_mem G (hreal b)
    rw [hbx] at he
    exact (show u = (x:ℂ) from OnePoint.coe_injective he) ▸ hu
  have hxcol : ball (x:ℂ) (ρ - |x|) ∩ IGBlueprint.H ⊆ V := by
    rintro z ⟨hz, hzH⟩
    refine hcol ⟨?_, hzH⟩
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hz
    have h := norm_le_norm_sub_add z (x:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  have h₁ : UpperCollar IGBlueprint.H G b :=
    N5_4.chart_upperCollar hVH hGc hGi hGim hG hΨc hΨm hInv hpV hpim hΨx hxV
      (sub_pos.2 hxρ) hxcol
  obtain ⟨d, hd, -, a, ha, ha0, -, hr0, -⟩ :=
    N5_4.calibrate_ordered_inverse hx0 hb0 hVH hGc hGi hGim hG hG0 hbx h₀ h₁
  have hhalf : MapsTo G half half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hfin z (show 0 < z.im from hz).le]
    exact mem_image_of_mem pt (hVH (hG.2.mapsTo hz))
  exact ⟨G, hGc, hGi, hGim, hG0, hG, hhalf, d, hd, a, ha, hr0, ha0⟩

variable {k d y : ℝ} {e : Side} {i : ℕ} {s : ℚ} {r : Rec}
    {f : ℂ → ℂ} {a m : ℂ → ℝ} {obs : Window} {I J : Set ℝ}

theorem capFamily (hk : flowing k) (hr : ReadyAt i s k e r y f a)
    (hw : Choice k d e r y f a m obs I J) :
    ∃ p : Set Cap, p.Countable ∧ (∀ b ∈ p, b.ok k e i s r y f a obs) ∧
    ∃ G ε, flatMap obs J G ε ∧ chartCaps p G ε := by
  obtain ⟨hr1, -, -, -, c, j, q, d', U, F, S, -, -, -, -, hld⟩ := hr
  obtain ⟨-, -, hrec, o, r₁, g, Gd, R, δ, θ, ho, hov, hu, hr₁, hsrc, hR, hgd, hgi, hgm, hgc,
    hGd, hGde, hGdr, hGd0, hPhys, hPc, hPm, hδ, hδarg, hθ, hδ0, hθ0, hα, -, -⟩ := hld
  obtain ⟨h, hhc, hhi, hh0, hh1, -, hjd⟩ := hw.disk
  obtain ⟨ρ, hρ, hsub, hdisj⟩ := hw.launch
  have hΓ : JordanMap.IsJordanCurve (h '' sphere 0 1) :=
    ⟨h, hhc.mono sphere_subset_closedBall, hhi.mono sphere_subset_closedBall, rfl⟩
  have hm1 : (-1:ℂ) ∈ sphere (0:ℂ) 1 := by simp
  have h1m : (1:ℂ) ∈ sphere (0:ℂ) 1 := by simp
  have hfit := hw.fit
  have hobs : IsOpen (points obs) := hfit.2.2.2.1.1
  have hobsH : points obs ⊆ IGBlueprint.H := hw.window.2.2.1
  obtain ⟨G, hGc, hGi, hGim, hG0, hG, hGH, d₀, hd₀, b, hb, hreal, hbB⟩ :=
    flat_chart hΓ hjd hobs hobsH ⟨-1, hm1, hh0⟩ hρ hsub
  have hrealm (t : ℝ) : realPt t ∈ closure half := by
    refine image_closure_subset_closure_image (show Continuous pt from OnePoint.continuous_coe)
      (mem_image_of_mem pt ?_)
    have e : closure IGBlueprint.H = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOf_lt_im 0
    rw [e]
    show 0 ≤ ((t:ℝ):ℂ).im
    simp
  have hcont : Continuous fun t : ℝ => G (realPt t) :=
    hGc.comp_continuous ((show Continuous pt from OnePoint.continuous_coe).comp
      Complex.continuous_ofReal) hrealm
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), G (realPt t) ∈ pt '' ball (0:ℂ) ρ := by
    refine hcont.continuousAt.preimage_mem_nhds
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ?_)
    have h00 : realPt 0 = pt 0 := by
      show pt ((0:ℝ):ℂ) = pt 0
      rw [Complex.ofReal_zero]
    rw [h00, hG0]
    exact mem_image_of_mem pt (mem_ball_self hρ)
  obtain ⟨ε₁, hε₁, hn⟩ := Metric.eventually_nhds_iff.1 hnear
  set d₁ := min d₀ ε₁ with hd₁
  have hd₁0 : 0 < d₁ := lt_min hd₀ hε₁
  have hsubd : Ioo (-d₁) d₁ ⊆ Ioo (-d₀) d₀ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hyray : y ∈ e.ray := by
    obtain ⟨_, _, hrc⟩ := hw.read y hw.target.2.1
    exact hrc.1
  have hy0 : y ≠ 0 := by
    intro hy
    have h2 : h 1 = h (-1) := by rw [hh1, hh0, hy, Complex.ofReal_zero]
    have h3 := hhi (sphere_subset_closedBall h1m) (sphere_subset_closedBall hm1) h2
    norm_num at h3
  have htgt : ∀ t ∈ Ioo (-(|y|/2)) (|y|/2), t ≠ 0 → t ∉ (wallWordA k e y).marks ∧
      (wallWordA k e y).heights k t = if t < 0 then -lam k else lam k := fun t ht ht0 =>
    N27_1.WallStart hyray ht0 (abs_lt.2 ht)
  have hgood : (Seed.flow k 0 0).good := Lib.PlaneTurn.flow_good hk
  have hEx : Exhausts WallU (exhauster WallU) :=
    exhausts_exhauster n22_1 hgood (properData_aroundI 0)
  have hAU : cutResidual WallU r ≤ WallU := by
    show interior (points WallU \ r.2.trace r.1) ⊆ points WallU
    exact interior_subset.trans diff_subset
  obtain ⟨ε, hε, hεd, -, hcap⟩ :=
    N25_6.observation_mapped_caps_window (U := WallU) (A := cutResidual WallU r) (V := obs)
      hAU hk hw.ready (C := Corridor.mk hWin obs 0 y f a) hfit (e := r.2) (s := (s:ℝ)) hrec ho
      hov hu hEx i (le_refl obs) (G := G) (d := d₁) hd₁0 hGc hGi hGim hG0 hG hGH
      (fun t ht => hreal t (hsubd ht)) hb (fun t ht => hbB t (hsubd ht)) (r₁ := r₁)
      (r₂ := |y|/2) hr₁ (half_pos (abs_pos.2 hy0)) hsrc htgt (g := g) (Gd := Gd) (R := R) hR
      hgd hgi hgm hgc hGd hGde hGdr hGd0 hPhys hPc hPm (δ := δ) (θ := θ) hδ hδarg hθ hδ0 hθ0 hα
  have hex (q : {q : ℚ × ℚ × ℕ × ℕ // N37_3Mu.GoodM (Ioo (-ε) ε) q.1 q.2.1 q.2.2.1}) :
      ∃ b : Cap, b.ok k e i s r y f a obs ∧
        b.B.embed '' closure (onSphere b.N.inner.inside) =
          G '' closure (onSphere (N37_3Mu.pNest q.1).inner.inside) ∧
        b.B.embed '' b.N.inner.edge.trace = G '' (N37_3Mu.pNest q.1).inner.edge.trace := by
    obtain ⟨N, B, n, hN, hB, hmatch, hword, hmaps, hcl, hedge, hphys, hfield⟩ := hcap q.1 q.2
    refine ⟨⟨n, o, N, B⟩, ⟨ho, hN, hu, hB, hmatch, hword, hmaps, hphys, ?_⟩, hcl, hedge⟩
    intro x hx H hH
    exact hfield hx hH
  choose c' hc' using hex
  refine ⟨range c', countable_range c', ?_, G, ε, ⟨hε, hG0, hGc, hGi, hGim, hG, ?_⟩,
    fun q hq => ⟨c' ⟨q, hq⟩, mem_range_self _, (hc' ⟨q, hq⟩).2⟩⟩
  · rintro _ ⟨q, rfl⟩
    exact (hc' q).1
  · rintro u hu ⟨x', hx', he⟩
    have huε : |u| < ε := abs_lt.2 hu
    have h1 := hn (show dist u 0 < ε₁ by
      rw [Real.dist_eq, sub_zero]
      exact huε.trans_le (hεd.trans (min_le_right _ _)))
    obtain ⟨z, hz, hze⟩ := h1
    rw [← he] at hze
    have h2 : z = (x':ℂ) := OnePoint.coe_injective hze
    rw [h2, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
    exact Set.disjoint_left.1 hdisj (abs_lt.1 hz) hx'

end IGBlueprint.Lib.N27_1.Q025.Half
