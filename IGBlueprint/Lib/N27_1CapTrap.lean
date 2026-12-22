import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N27_1OpeningLift
import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N27_1RayRead

/-! Node 27.1 (board draft, igc-c2): **the cap trap.**

A path in the closed upper half-plane that starts in the closure of a cap window stays there
until it meets the cap edge (`mem_closure_of_isPreconnected`). Only the component clause
`IsComp (half \ edge.trace) (onSphere inside)` of `Cap.valid` is used, together with the
closedness of the edge trace.

Applied to the opening-coordinate tip `o.inv (r.tip t)` of a valid radial path, up to the exit
clock of the inner cap (`before_exit`), this gives the per-cap side conditions of the map-back:
* the tip never meets the pole image of the opening before the exit, because `‖o.inv v‖ → ∞` as
  `v → poleImage` while the curve stays in the bounded closed cap (`pole ∉ closure`);
* the opening-coordinate curve lies in the closed cap, hence in a fixed closed half-disc of
  radius `R`, before the exit.
The initial conditions hold at a stop where `o.a.w` is the tip angle (`inv_cis_w`,
`cis_w_ne_poleImage`, and `realPt 0` on the cap frontier). -/

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapTrap

/-- Points of a window that is a component of `half \ E` lie in the open upper half-plane. -/
theorem im_pos_of_mem {W : Window} {E : Set Sph} (hW : IsComp (half \ E) (onSphere W)) {w : ℂ}
    (hw : w ∈ points W) : 0 < w.im := by
  obtain ⟨z0, -, hWe⟩ := hW
  have h1 : pt w ∈ onSphere W := mem_image_of_mem _ hw
  rw [hWe] at h1
  obtain ⟨w', hw', he⟩ := (connectedComponentIn_subset _ _ h1).1
  have hww : w' = w := OnePoint.coe_injective he
  rw [← hww]
  exact hw'

/-- **Local trap.** Near a point of the closed window off the edge, every point of the closed
upper half-plane is in the closed window. -/
theorem local_mem_closure {W : Window} {E : Set Sph} (hW : IsComp (half \ E) (onSphere W))
    (hE : IsClosed (pt ⁻¹' E)) {x : ℂ} (hx : x ∈ closure (points W)) (hxE : pt x ∉ E) :
    ∃ ε > 0, ∀ y : ℂ, dist y x < ε → 0 ≤ y.im → y ∈ closure (points W) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hE.isOpen_compl x hxE
  refine ⟨ε, hε, ?_⟩
  obtain ⟨z0, hz0, hWe⟩ := hW
  have hVc : IsPreconnected (ball x ε ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_ball x ε).inter (convex_halfSpace_im_gt 0)).isPreconnected
  obtain ⟨b, hbW, hbx⟩ := Metric.mem_closure_iff.1 hx ε hε
  have hbH : 0 < b.im := im_pos_of_mem ⟨z0, hz0, hWe⟩ hbW
  have hsub : pt '' (ball x ε ∩ {z : ℂ | 0 < z.im}) ⊆ half \ E := by
    rintro _ ⟨z, ⟨hzb, hzH⟩, rfl⟩
    exact ⟨⟨z, hzH, rfl⟩, hball hzb⟩
  have hbmem : pt b ∈ pt '' (ball x ε ∩ {z : ℂ | 0 < z.im}) := by
    refine mem_image_of_mem _ ⟨?_, hbH⟩
    rw [mem_ball, dist_comm]
    exact hbx
  have hcc : pt '' (ball x ε ∩ {z : ℂ | 0 < z.im}) ⊆ onSphere W := by
    have h1 := (hVc.image pt (OnePoint.continuous_coe : Continuous pt).continuousOn).subset_connectedComponentIn
      hbmem hsub
    have h2 : pt b ∈ connectedComponentIn (half \ E) z0 := by
      rw [← hWe]
      exact mem_image_of_mem _ hbW
    rw [hWe, connectedComponentIn_eq h2]
    exact h1
  have hVW : ball x ε ∩ {z : ℂ | 0 < z.im} ⊆ points W := by
    intro z hz
    obtain ⟨z', hz', he⟩ := hcc (mem_image_of_mem _ hz)
    have hzz : z' = z := OnePoint.coe_injective he
    rw [← hzz]
    exact hz'
  intro y hy hyi
  refine closure_mono hVW ?_
  have hlim : Tendsto (fun δ : ℝ => y + (δ : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous (fun δ : ℝ => y + (δ : ℂ) * Complex.I) := by fun_prop
    have h := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hd : 0 < ε - dist y x := sub_pos.2 hy
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  have hnorm : dist (y + (δ : ℂ) * Complex.I) y = δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ.1]
  have him : (y + (δ : ℂ) * Complex.I).im = y.im + δ := by simp
  refine ⟨?_, ?_⟩
  · rw [mem_ball]
    have htri := dist_triangle (y + (δ : ℂ) * Complex.I) y x
    linarith [hδ.2]
  · show 0 < (y + (δ : ℂ) * Complex.I).im
    rw [him]
    linarith [hδ.1]

/-- **The trap.** A continuous path on a preconnected parameter set, in the closed upper
half-plane and off the edge, that meets the closed window once stays in it. -/
theorem mem_closure_of_isPreconnected {W : Window} {E : Set Sph}
    (hW : IsComp (half \ E) (onSphere W)) (hE : IsClosed (pt ⁻¹' E)) {α : Type*}
    [TopologicalSpace α] {S : Set α} (hS : IsPreconnected S) {γ : α → ℂ}
    (hγ : ContinuousOn γ S) (him : ∀ u ∈ S, 0 ≤ (γ u).im) (hnE : ∀ u ∈ S, pt (γ u) ∉ E)
    {u0 : α} (hu0 : u0 ∈ S) (h0 : γ u0 ∈ closure (points W)) :
    ∀ u ∈ S, γ u ∈ closure (points W) := by
  haveI := Subtype.preconnectedSpace hS
  have hc : Continuous (S.restrict γ) := hγ.restrict
  obtain ⟨T, hT⟩ : ∃ T : Set S, T = (S.restrict γ) ⁻¹' closure (points W) := ⟨_, rfl⟩
  have hcl : IsClosed T := by
    rw [hT]
    exact isClosed_closure.preimage hc
  have hop : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    rw [hT] at hu ⊢
    have hu' : γ u ∈ closure (points W) := hu
    obtain ⟨ε, hε, hloc⟩ := local_mem_closure hW hE hu' (hnE u u.2)
    have hnb : S.restrict γ ⁻¹' ball (γ u) ε ∈ 𝓝 u :=
      hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
    filter_upwards [hnb] with v hv
    have hv' : dist (γ v) (γ u) < ε := hv
    exact hloc (γ v) hv' (him v v.2)
  have hne : T.Nonempty := ⟨⟨u0, hu0⟩, by rw [hT]; exact h0⟩
  have huniv : T = univ := IsClopen.eq_univ ⟨hcl, hop⟩ hne
  intro u hu
  have hmem : (⟨u, hu⟩ : S) ∈ T := by
    rw [huniv]
    exact mem_univ _
  rw [hT] at hmem
  exact hmem

/-- **A closed window missing the pole is bounded.** -/
theorem exists_norm_le_of_pole {W : Window} (hp : pole ∉ closure (onSphere W)) :
    ∃ R, ∀ x ∈ closure (points W), ‖x‖ ≤ R := by
  have hmem : (closure (onSphere W))ᶜ ∈ 𝓝 (OnePoint.infty : Sph) :=
    isClosed_closure.isOpen_compl.mem_nhds hp
  obtain ⟨s, ⟨-, hsc⟩, hss⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hmem
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hsc.isBounded
  refine ⟨R, fun x hx => hR x ?_⟩
  by_contra hxs
  have h1 : pt x ∈ closure (onSphere W) :=
    image_closure_subset_closure_image (OnePoint.continuous_coe : Continuous pt) (mem_image_of_mem _ hx)
  exact hss (Or.inl ⟨x, hxs, rfl⟩) h1

/-- **The opening inverse blows up at the pole image.** -/
theorem tendsto_norm_inv (o : Opening) (hz : 0 < o.z.im) :
    Tendsto (fun v => ‖o.inv v‖) (𝓝[≠] o.poleImage) atTop := by
  have hP : o.poleImage ≠ 0 := OpeningLift.poleImage_ne_zero o hz
  have hD : star o.z - o.z ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h'
    linarith
  have hC : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ := by
    rw [← mul_sub]
    exact norm_pos_iff.2 (mul_ne_zero hP hD)
  have hnum : Tendsto (fun v => ‖v * star o.z - o.poleImage * o.z‖) (𝓝[≠] o.poleImage)
      (𝓝 ‖o.poleImage * star o.z - o.poleImage * o.z‖) := by
    have hc : Continuous fun v : ℂ => ‖v * star o.z - o.poleImage * o.z‖ := by fun_prop
    exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun v => ‖v - o.poleImage‖⁻¹) (𝓝[≠] o.poleImage) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Continuous fun v : ℂ => ‖v - o.poleImage‖ := by fun_prop
      have h := hc.tendsto o.poleImage
      rw [sub_self, norm_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun v hv => ?_
      have hv' : v ≠ o.poleImage := hv
      exact norm_pos_iff.2 (sub_ne_zero.2 hv')
  refine (Tendsto.pos_mul_atTop hC hnum hden).congr fun v => ?_
  show ‖v * star o.z - o.poleImage * o.z‖ * ‖v - o.poleImage‖⁻¹ = ‖o.inv v‖
  unfold Opening.inv
  rw [norm_div, div_eq_mul_inv]

/-- **The trap for the opening-coordinate tip.** Up to a time `T` before which the curve
`pt (o.inv (τ t))` avoids the edge of a valid cap, a continuous path `τ` in the closed disc that
starts off the pole image, in the closed cap, never meets the pole image and stays in the closed
cap, up to and including `T`. -/
theorem trap (o : Opening) (hz : 0 < o.z.im) {A : Cap} (hA : A.valid) {τ : ℝ≥0 → ℂ}
    (hτ : Continuous τ) (h1 : ∀ t, ‖τ t‖ ≤ 1) (h0P : τ 0 ≠ o.poleImage)
    (h0 : o.inv (τ 0) ∈ closure (points A.inside)) {T : ℝ≥0}
    (hT : ∀ t < T, pt (o.inv (τ t)) ∉ A.edge.trace) :
    ∀ t ≤ T, τ t ≠ o.poleImage ∧ o.inv (τ t) ∈ closure (points A.inside) := by
  have hW : IsComp (half \ A.edge.trace) (onSphere A.inside) := hA.2.2.2.2.2.1
  have hcpt : IsCompact A.edge.trace := isCompact_Icc.image (N17_2Window.continuous_run A.edge)
  have hE : IsClosed (pt ⁻¹' A.edge.trace) := hcpt.isClosed.preimage (OnePoint.continuous_coe : Continuous pt)
  obtain ⟨R, hR⟩ := exists_norm_le_of_pole hA.2.2.2.2.2.2.2
  -- membership on an initial interval where the tip avoids the pole image and the edge
  have hmem : ∀ u, (∀ v ≤ u, τ v ≠ o.poleImage) →
      (∀ v ≤ u, pt (o.inv (τ v)) ∉ A.edge.trace) →
      o.inv (τ u) ∈ closure (points A.inside) := by
    intro u hP hE'
    refine mem_closure_of_isPreconnected hW hE (S := Icc 0 u) isPreconnected_Icc
      (γ := fun v => o.inv (τ v)) ?_ (fun v hv => ?_) (fun v hv => hE' v hv.2) (u0 := 0)
      ⟨le_rfl, zero_le⟩ h0 u ⟨zero_le, le_rfl⟩
    · intro v hv
      exact ((OpeningLift.continuousAt_inv o (hP v hv.2)).comp_of_eq hτ.continuousAt rfl).continuousWithinAt
    · exact OpeningLift.im_inv_nonneg o hz (h1 v) (hP v hv.2)
  -- the tip never meets the pole image up to `T`
  have hnoP : ∀ t ≤ T, τ t ≠ o.poleImage := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨t, htT, htP⟩ := hcon
    obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ≥0, Z = Iic T ∩ τ ⁻¹' {o.poleImage} := ⟨_, rfl⟩
    have hZc : IsClosed Z := by
      rw [hZ]
      exact isClosed_Iic.inter (isClosed_singleton.preimage hτ)
    have hZne : Z.Nonempty := ⟨t, by rw [hZ]; exact ⟨htT, htP⟩⟩
    obtain ⟨t1, ht1e⟩ : ∃ t1, t1 = sInf Z := ⟨_, rfl⟩
    have ht1 : t1 ∈ Z := by
      rw [ht1e]
      exact hZc.csInf_mem hZne (OrderBot.bddBelow Z)
    rw [hZ] at ht1
    have ht1T : t1 ≤ T := ht1.1
    have ht1P : τ t1 = o.poleImage := ht1.2
    have hbefore : ∀ v < t1, τ v ≠ o.poleImage := by
      intro v hv hvP
      have hvZ : v ∈ Z := by
        rw [hZ]
        exact ⟨hv.le.trans ht1T, hvP⟩
      have hlt : v < sInf Z := by
        rw [← ht1e]
        exact hv
      exact notMem_of_lt_csInf hlt (OrderBot.bddBelow Z) hvZ
    have ht1pos : 0 < t1 := pos_iff_ne_zero.2 fun h => h0P (h ▸ ht1P)
    have hbd : ∀ v < t1, ‖o.inv (τ v)‖ ≤ R := fun v hv =>
      hR _ (hmem v (fun w hw => hbefore w (hw.trans_lt hv))
        (fun w hw => hT w ((hw.trans_lt hv).trans_le ht1T)))
    haveI : (𝓝[<] t1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht1pos⟩
    have htend : Tendsto τ (𝓝[<] t1) (𝓝[≠] o.poleImage) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := hτ.tendsto t1
        rw [ht1P] at h
        exact h.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun v hv => ?_
        have hv' : v < t1 := hv
        exact hbefore v hv'
    have hblow := ((tendsto_norm_inv o hz).comp htend).eventually_gt_atTop R
    have hleft : ∀ᶠ v in 𝓝[<] t1, v < t1 := self_mem_nhdsWithin
    obtain ⟨v, hv1, hv2⟩ := (hblow.and hleft).exists
    have hv1' : R < ‖o.inv (τ v)‖ := hv1
    exact absurd (hbd v hv2) (not_le.2 hv1')
  intro t ht
  refine ⟨hnoP t ht, ?_⟩
  rcases eq_or_lt_of_le ht with h | h
  · rw [h]
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with h0' | hpos
    · rw [← h0']
      exact h0
    · haveI : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      have hc : ContinuousAt (fun v => o.inv (τ v)) T :=
        (OpeningLift.continuousAt_inv o (hnoP T le_rfl)).comp_of_eq hτ.continuousAt rfl
      have hlim : Tendsto (fun v => o.inv (τ v)) (𝓝[<] T) (𝓝 (o.inv (τ T))) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      refine isClosed_closure.mem_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hv' : v < T := hv
      exact hmem v (fun w hw => hnoP w (hw.trans hv'.le)) (fun w hw => hT w (hw.trans_lt hv'))
  · exact hmem t (fun w hw => hnoP w (hw.trans ht)) (fun w hw => hT w (hw.trans_lt h))

/-- The tip of a valid radial path of infinite life is continuous. -/
theorem continuous_tip {r : Radial} (hv : r.valid) (hl : r.life = ⊤) : Continuous r.tip := by
  have h := hv.1
  rw [hl] at h
  have hu : {t : ℝ≥0 | (t : ENNReal) < ⊤} = univ := by
    ext t
    simp
  rwa [hu, continuousOn_univ] at h

/-- **Before the exit.** Up to and including the exit clock of the inner cap, the tip of a valid
radial path avoids the pole image and its opening coordinate lies in the closed inner cap. -/
theorem before_exit (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid) {r : Radial}
    (hv : r.valid) (hl : r.life = ⊤) (h0P : r.tip 0 ≠ o.poleImage)
    (h0 : o.inv (r.tip 0) ∈ closure (points N.inner.inside)) :
    ∀ t ≤ o.exitClock N r,
      r.tip t ≠ o.poleImage ∧ o.inv (r.tip t) ∈ closure (points N.inner.inside) := by
  refine trap o hz hN (continuous_tip hv hl) (MapBack.tip_norm_le_one hv hl) h0P h0 ?_
  intro t ht
  unfold Opening.exitClock at ht
  have hn := notMem_of_lt_csInf ht (OrderBot.bddBelow _)
  exact hn

/-- **Bounded edge before the exit.** There is a radius `R` with `‖o.inv (r.tip t)‖ ≤ R` and
`0 ≤ (o.inv (r.tip t)).im` up to the exit clock: the edge points lie in the compact
`pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ R}` (MapBackCode's set `K`). -/
theorem bound_before_exit (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    {r : Radial} (hv : r.valid) (hl : r.life = ⊤) (h0P : r.tip 0 ≠ o.poleImage)
    (h0 : o.inv (r.tip 0) ∈ closure (points N.inner.inside)) :
    ∃ R, ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage ∧
      0 ≤ (o.inv (r.tip t)).im ∧ ‖o.inv (r.tip t)‖ ≤ R := by
  obtain ⟨R, hR⟩ := exists_norm_le_of_pole hN.2.2.2.2.2.2.2
  refine ⟨R, fun t ht => ?_⟩
  obtain ⟨hP, hm⟩ := before_exit o hz N hN hv hl h0P h0 t ht
  exact ⟨hP, OpeningLift.im_inv_nonneg o hz (MapBack.tip_norm_le_one hv hl t) hP, hR _ hm⟩

/-! ### Initial conditions at a stop -/

/-- The opening inverse sends the tip angle to `0`. -/
theorem inv_cis_w (o : Opening) (hz : 0 < o.z.im) : o.inv (cis o.a.w) = 0 := by
  have hz0 : o.z ≠ 0 := OpeningLift.z_ne_zero o hz
  unfold Opening.inv Opening.poleImage
  rw [div_mul_cancel₀ _ hz0, sub_self, zero_div]

/-- The tip angle is not the pole image (`z` is off the real line). -/
theorem cis_w_ne_poleImage (o : Opening) (hz : 0 < o.z.im) : cis o.a.w ≠ o.poleImage := by
  intro h
  have hz0 : o.z ≠ 0 := OpeningLift.z_ne_zero o hz
  have hc : cis o.a.w ≠ 0 := Complex.exp_ne_zero _
  unfold Opening.poleImage at h
  rw [eq_div_iff hz0] at h
  have h2 := mul_left_cancel₀ hc h
  have h3 := congrArg Complex.im h2
  rw [Complex.star_def, Complex.conj_im] at h3
  linarith

/-- **Before the exit, from the stop data.** If the radial tip starts at the tip angle of the
opening (`r.tip 0 = cis o.a.w`, e.g. by `N20_2.radialTip_time_zero` with `r.W 0 = o.a.w`), the
initial conditions of `before_exit` hold. -/
theorem bound_before_exit_of_start (o : Opening) (hz : 0 < o.z.im) (N : Nest)
    (hN : N.inner.valid) {r : Radial} (hv : r.valid) (hl : r.life = ⊤)
    (h0 : r.tip 0 = cis o.a.w) :
    ∃ R, ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage ∧
      0 ≤ (o.inv (r.tip t)).im ∧ ‖o.inv (r.tip t)‖ ≤ R := by
  refine bound_before_exit o hz N hN hv hl (h0 ▸ cis_w_ne_poleImage o hz) ?_
  rw [h0, inv_cis_w o hz]
  exact zero_mem_closure_points hN

/-- The radial tip at time `0` is the boundary point of the driver. -/
theorem tip_zero {r : Radial} (hv : r.valid) (hl : r.life = ⊤) : r.tip 0 = cis (r.W 0) :=
  N20_2.radialTip_time_zero (hv.2 0 (by rw [hl]; exact ENNReal.coe_lt_top))

/-- **The map-back side conditions of a cap step, from the stop data.** For a valid radial path
of infinite life starting at the tip angle of the opening, the tip avoids the pole image up to the
exit clock (MapBack's `hne`), and every point of the raw edge curve lies in the compact
`pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ R}` (MapBack's `hK` with MapBackCode's `K`). -/
theorem edgeRaw_mem (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    {r : Radial} (hv : r.valid) (hl : r.life = ⊤) (h0 : r.tip 0 = cis o.a.w) :
    ∃ R, ∃ hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage,
      ∀ u, MapBack.edgeRaw o N r (continuous_tip hv hl) hne u ∈
        pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} := by
  obtain ⟨R, hR⟩ := bound_before_exit_of_start o hz N hN hv hl h0
  refine ⟨R, fun t ht => (hR t ht).1, fun u => ?_⟩
  have hle := MapBack.toNNReal_mul_le (o.exitClock N r) u
  exact ⟨o.inv (r.tip ((o.exitClock N r : ℝ) * (u : ℝ)).toNNReal),
    ⟨(hR _ hle).2.1, (hR _ hle).2.2⟩, rfl⟩

end CapTrap

end IGBlueprint.Lib.N27_1
