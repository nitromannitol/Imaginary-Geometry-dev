import IGBlueprint.Lib.PrintedEscapeMeet
import IGBlueprint.Lib.PrintedP8bRule

/-!
# A tail of the line is not a tail of a loop

The line from `exp u` is not eventually a change of time of a periodic followed path (`Loop`). A
second line is started at a rational point beside the loop. It runs into the loop (`Fl.chart`), is
followed backwards (`back_meet`), and meets the line from `exp u` there and one period of the loop
later (`two_meets`). The turning number of the loop is odd (`Loop.turning`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.PrintedIV (conic_off_rule_every)

/-- The inverse of an increasing function on an interval. -/
theorem inv_Icc {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (fc : ContinuousOn f (Icc a b))
    (fm : StrictMonoOn f (Icc a b)) : ∃ g : ℝ → ℝ, ContinuousOn g (Icc (f a) (f b)) ∧
      StrictMonoOn g (Icc (f a) (f b)) ∧ (∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y) ∧
      ∀ r ∈ Icc a b, g (f r) = r := by
  have img : f '' Icc a b = Icc (f a) (f b) := fc.image_Icc_of_monotoneOn ab fm.monotoneOn
  set g := Function.invFunOn f (Icc a b) with hg
  have val : ∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y := by
    intro y hy
    rw [← img] at hy
    exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have left : ∀ r ∈ Icc a b, g (f r) = r := fun r hr => fm.injOn.leftInvOn_invFunOn hr
  have mono : StrictMonoOn g (Icc (f a) (f b)) := by
    intro y hy y' hy' h
    by_contra hc
    have := fm.monotoneOn (val y' hy').1 (val y hy).1 (not_lt.1 hc)
    rw [(val y hy).2, (val y' hy').2] at this
    exact absurd h (not_lt.2 this)
  refine ⟨g, ?_, mono, val, left⟩
  have m : MapsTo f (Icc a b) (Icc (f a) (f b)) := fun r hr => img ▸ mem_image_of_mem f hr
  let F : Icc a b → Icc (f a) (f b) := fun x => ⟨f x, m x.2⟩
  have Fc : Continuous F := fc.restrict.subtype_mk _
  have Fb : Function.Bijective F := by
    refine ⟨fun x y e => Subtype.ext (fm.injOn x.2 y.2 (congrArg Subtype.val e)), fun y => ?_⟩
    exact ⟨⟨g y, (val y y.2).1⟩, Subtype.ext (val y y.2).2⟩
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  set E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F Fb) Fc with hE
  rw [continuousOn_iff_continuous_restrict]
  refine (continuous_subtype_val.comp E.symm.continuous).congr fun y => ?_
  have e1 : F (E.symm y) = y := E.apply_symm_apply y
  have e2 : f (E.symm y : ℝ) = y := congrArg Subtype.val e1
  show (E.symm y : ℝ) = g y
  rw [← e2, left _ (E.symm y).2]

/-- Uniform lifts of the short secants of a passage along an increasing change of time. -/
theorem chord_arg {A : Passage} {ψ : ℝ → ℝ} {a τ δ : ℝ} (ψc : Continuous ψ) (ψm : StrictMono ψ)
    (τpos : 0 < τ) (δpos : 0 < δ) (loc : ∀ r ∈ Icc a (a + τ), A.localArc (ψ r)) :
    ∃ h1, 0 < h1 ∧ h1 ≤ δ ∧
      ContinuousOn (fun x : ℝ × ℝ => A.arg (ψ x.1) (ψ (x.1 + x.2)))
        (Icc a (a + τ) ×ˢ Ioc 0 h1) ∧
      ∀ r ∈ Icc a (a + τ), ∀ h ∈ Ioc 0 h1,
        ArgOf (A.arg (ψ r) (ψ (r + h))) (A.pos (ψ (r + h)) - A.pos (ψ r)) := by
  have pick : ∀ r0 ∈ Icc a (a + τ), ∃ ρ > 0, ∃ d > 0,
      liftedSecants (Icc (ψ r0 - d) (ψ r0 + d)) A.pos A.arg ∧
        ∀ r ∈ Icc (r0 - 2 * ρ) (r0 + 2 * ρ), ψ r ∈ Icc (ψ r0 - d) (ψ r0 + d) := by
    intro r0 hr0
    obtain ⟨d, hd, -, -, -, hl⟩ := loc r0 hr0
    have : ψ ⁻¹' Icc (ψ r0 - d) (ψ r0 + d) ∈ 𝓝 r0 :=
      ψc.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.1 this
    refine ⟨e / 4, by linarith, d, hd, hl, fun r hr => hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  choose! ρ ρpos d dpos lift near using pick
  obtain ⟨t, ht, cover⟩ := (isCompact_Icc (a := a) (b := a + τ)).elim_nhds_subcover
    (fun r => ball r (ρ r)) fun r hr => ball_mem_nhds _ (ρpos r hr)
  have tne : t.Nonempty := by
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (cover (left_mem_Icc.2 (by linarith : a ≤ a + τ)))
    exact ⟨i, hi⟩
  obtain ⟨m, hm, mle⟩ := t.exists_min_image ρ tne
  set h1 := min δ (ρ m) with hh1
  have h1pos : 0 < h1 := lt_min δpos (ρpos m (ht m hm))
  -- on the part of one centre
  have key : ∀ r0 ∈ t, ∀ r ∈ ball r0 (ρ r0), ∀ h ∈ Ioc 0 h1,
      (ψ r, ψ (r + h)) ∈ secantDomain (Icc (ψ r0 - d r0) (ψ r0 + d r0)) := by
    intro r0 h0 r hr h hh
    have h0' := ht r0 h0
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    have hρ : h ≤ ρ r0 := (hh.2.trans (min_le_right _ _)).trans (mle r0 h0)
    have := ρpos r0 h0'
    exact ⟨near r0 h0' r ⟨by linarith, by linarith⟩,
      near r0 h0' (r + h) ⟨by linarith [hh.1], by linarith⟩, ψm (by linarith [hh.1])⟩
  refine ⟨h1, h1pos, min_le_left _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨r0, h0, hr⟩ := mem_iUnion₂.1 (cover hx.1)
    set S := Icc a (a + τ) ×ˢ Ioc (0 : ℝ) h1 with hS
    have c1 : ContinuousOn (fun x : ℝ × ℝ => A.arg (ψ x.1) (ψ (x.1 + x.2)))
        (S ∩ ball r0 (ρ r0) ×ˢ univ) := by
      have cm : Continuous fun x : ℝ × ℝ => (ψ x.1, ψ (x.1 + x.2)) :=
        (ψc.comp continuous_fst).prodMk (ψc.comp (continuous_fst.add continuous_snd))
      exact (lift r0 (ht r0 h0)).1.comp cm.continuousOn fun y hy =>
        key r0 h0 y.1 hy.2.1 y.2 hy.1.2
    refine (c1 x ⟨hx, hr, trivial⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (isOpen_ball.mem_nhds hr) univ_mem))
  · intro r hr h hh
    obtain ⟨r0, h0, hr'⟩ := mem_iUnion₂.1 (cover hr)
    exact (lift r0 (ht r0 h0)).2 _ (key r0 h0 r hr' h hh)

/-- **The line from `exp u` has no tail which runs round a loop.** -/
theorem ae_no_tail_loop {p : Seed} (hp : p.good) (hk : p.q < 4) (hf : flowing p.q)
    (hb : (Background.plane p.r).fits p) (hG : PlaneGraph (sd p.q))
    {F : WPField (sd p.q).r → PlaneRay} (hF : PlaneVersion (sd p.q) F) (u : ℂ) (v φ : ℝ)
    (hφ : φ * (sd p.q).σ = v) :
    ∀ᵐ h ∂(Background.plane p.r).law,
      ∀ (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray) (l : ℝ → ℂ) (τ : ℝ),
        Loop hf hG F φ (Complex.exp u) h Φ S l τ → ∀ (s : ℝ) (ψ : ℝ → ℝ), Continuous ψ →
          StrictMono ψ → (∀ r ≥ s, l r = (offGraph (.plane p.r) p u v h).u (ψ r)) → False := by
  have h273 : Frozen27_3 := IGBlueprint.Lib.N29_12Fin.frozen27_3
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  set w := Complex.exp u with hw
  have part := fun x : ℂ => (part_one h273 h27 h28 hp hk hb (u := x) v (by trivial)).2
  have h0U : (0 : ℂ) ∈ points (Background.plane p.r).U := trivial
  have conic : ∀ᵐ h ∂(Background.plane p.r).law, ∀ (L : Lab) (j : ℕ),
      w ≠ Complex.exp (L.sh.log (rs j)) → ∃ i : ℤ, ∀ m : ℤ,
        let X := offGraph (.plane p.r) p u v h
        let Y := offGraph (.plane p.r) p (L.sh.log (rs j)) v h
        let A : Passage := { X.passage with
          offset := -v - m * (p.r - period p.q) + i * period p.q }
        let B : Passage := { Y.passage with offset := -v }
        ∀ s t, 0 < s → 0 < t → deck m (X.u s) = Y.u t →
          (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
          (¬ A.sameIn B s t → A.rule B p.q s t) := by
    refine ae_all_iff.2 fun L => ae_all_iff.2 fun j => ?_
    by_cases hne : w = Complex.exp (L.sh.log (rs j))
    · exact ae_of_all _ fun _ h => absurd hne h
    filter_upwards [conic_off_rule_every (.plane p.r) p u (L.sh.log (rs j)) v v hp hk hb h0U
      (by trivial) (by trivial) hne] with h hh _ using hh
  have others : ∀ᵐ h ∂(Background.plane p.r).law, ∀ (L : Lab) (j : ℕ),
      (offGraph (.plane p.r) p (L.sh.log (rs j)) v h).continuation p (L.sh.log (rs j)) v h :=
    ae_all_iff.2 fun L => ae_all_iff.2 fun j =>
      (part (L.sh.log (rs j))).mono fun _ h => h.1
  have hQ : ∀ᵐ g ∂plaw (sd p.q), Gd hf hG F φ w g ∧ (∀ i, Gd hf hG F φ (rs i) g) ∧
      (∀ i j, rs i ≠ rs j → ∀ s, ln F φ (rs i) g s ≠ rs j) := by
    have a1 := ae_gd h273 h27 h28 hf hG hF φ w
    have a2 := ae_all_iff.2 fun i => ae_gd h273 h27 h28 hf hG hF φ (rs i)
    have a3 : ∀ᵐ g ∂plaw (sd p.q), ∀ i j, rs i ≠ rs j → ∀ s, ln F φ (rs i) g s ≠ rs j := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      by_cases h : rs i = rs j
      · exact ae_of_all _ fun _ h' => absurd h h'
      filter_upwards [IGBlueprint.Lib.N28_4Fin.ae_ne hf hF φ h] with g hg _ using hg
    filter_upwards [a1, a2, a3] with g g1 g2 g3 using ⟨g1, g2, g3⟩
  filter_upwards [part u, others, conic, ae_gh h273 h27 h28 hp hf hb hG hF φ w,
    ae_lift hf hp hb hQ] with h c1 cY crule gh gT
  intro Φ S l τ O s ψ ψc ψm hl
  set X := offGraph (.plane p.r) p u v h with hX
  obtain ⟨s0, -, δ, δpos, -, -, θ, θc, θa, ⟨j2, θt⟩, short⟩ := O.turning
  have τpos := O.pos
  -- the loop is simple for a short time, and is not one point
  have cloc : ∀ r, ∃ d > 0, InjOn (expc l) (Icc (r - d) (r + d)) := fun r => by
    obtain ⟨d, hd, -, hi⟩ := (O.fl r).locArc
    exact ⟨d, hd, hi⟩
  have lloc : ∀ r, ∃ d > 0, InjOn l (Icc (r - d) (r + d)) := fun r => by
    obtain ⟨d, hd, hi⟩ := cloc r
    exact ⟨d, hd, fun x hx y hy e => hi hx hy (congrArg Complex.exp e)⟩
  obtain ⟨b, hbu⟩ : ∃ b, Complex.exp (l b) ≠ w := by
    by_contra hc
    push_neg at hc
    obtain ⟨d, hd, hi⟩ := cloc 0
    have := hi (x₁ := 0) (x₂ := d) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ((hc 0).trans (hc d).symm)
    linarith
  set x := Complex.exp (l b) with hx0
  -- a disc about the point, and a plane field there
  obtain ⟨L, -, -, -, -, hL, -, -, hx, hlog, -⟩ := O.fl b
  have xpos : 0 < ‖x‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  obtain ⟨r0, r0pos, hball⟩ := Metric.isOpen_iff.1 L.win.isOpen x hx
  set r1 := min r0 (‖x‖ / 4) with hr1
  have r1pos : 0 < r1 := lt_min r0pos (by linarith)
  have r1L : ball x r1 ⊆ points L.win := (ball_subset_ball (min_le_left _ _)).trans hball
  have r1x : r1 ≤ ‖x‖ / 4 := min_le_right _ _
  set ε := min (r1 / 16) (‖w - x‖ / 2) with hε
  have wx : 0 < ‖w - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hbu))
  have εpos : 0 < ε := lt_min (by linarith) (by linarith)
  have ε1 : ε ≤ r1 / 16 := min_le_left _ _
  have ε2 : ε ≤ ‖w - x‖ / 2 := min_le_right _ _
  obtain ⟨g, ⟨q1, q2, -⟩, n, hn⟩ := gT L hL
  obtain ⟨j, vA, vA', vv, -, germ, small⟩ :=
    (O.fl b).chart hL q1 ⟨n, hn⟩ hx hlog εpos
  set w' := rs j with hw'
  have rdg : Ridge (ln F φ w' g) w' := ((q2 j).rd 0).ridge
  have w'x : dist w' x ≤ ε := by
    have : w' ∈ closedBall x ε := by
      refine isClosed_closedBall.mem_of_tendsto rdg.bot ?_
      filter_upwards [eventually_le_atBot vA'] with q hq
      exact ball_subset_closedBall (small q hq)
    exact mem_closedBall.1 this
  have w'L : w' ∈ points L.win := r1L (mem_ball.2 (by linarith))
  set u' := L.sh.log w' with hu'
  have eu' : Complex.exp u' = w' := (hL.over.2 _ w'L).trans (sub_zero _)
  have wne : w ≠ Complex.exp u' := by
    rw [eu']
    intro e
    rw [e, ← dist_eq_norm] at ε2 wx
    linarith
  obtain ⟨i0, rule⟩ := crule L j wne
  have cont' := cY L j
  set Y := offGraph (.plane p.r) p u' v h with hY
  have Y0 : Y.u 0 = u' := cont'.1.2.1 0 le_rfl
  -- the second line starts off the loop
  have off : ∀ r, l r ≠ Y.u 0 := by
    intro r e
    have ew : Complex.exp (l r) = w' := by rw [e, Y0, eu']
    obtain ⟨Lr, -, -, -, -, hLr, -, -, hxr, hlr, -⟩ := O.fl r
    obtain ⟨gr, ⟨p1, p2, p3⟩, nr, hnr⟩ := gT Lr hLr
    obtain ⟨i, vr, -, -, -, gm, -⟩ := (O.fl r).chart hLr p1 ⟨nr, hnr⟩ hxr hlr one_pos
    have e1 : ln F φ (rs i) gr vr = rs j := gm.pos.trans ew
    by_cases h : rs i = rs j
    · rw [← h] at e1
      exact ((p2 i).rd 0).nice.ne_seed vr e1
    · exact p3 i j h vr e1
  -- the travel disc at the rational point
  obtain ⟨n0, hn0⟩ : ∃ n0, dist x (rs n0) < r1 / 16 :=
    Metric.denseRange_iff.1 rs_dense x (r1 / 16) (by linarith)
  obtain ⟨qr, qr1, qr2⟩ := exists_rat_btwn (show r1 / 4 < r1 / 3 by linarith)
  set d : TravelDisk := ⟨rs n0, (qr : ℝ)⟩ with hd0
  have din : points d.inside = ball (rs n0) (qr : ℝ) := points_ball _ _
  have dcol : points d.collar = ball (rs n0) (2 * (qr : ℝ)) := points_ball _ _
  have dout : points d.outer = ball (rs n0) (3 * (qr : ℝ)) := points_ball _ _
  have z0x : dist (rs n0) x < r1 / 16 := by rwa [dist_comm]
  have dallow : d.allowed (Background.plane p.r).U := by
    have rp : ratPoint (rs n0) := by
      obtain ⟨q, hq⟩ : ∃ q : ℚ × ℚ, rs n0 = ratC q := ⟨_, rfl⟩
      exact ⟨q.1, q.2, by rw [hq]; exact Complex.ext (by simp [ratC]) (by simp [ratC])⟩
    refine ⟨?_, rp, ⟨qr, rfl⟩, fun z hz => ⟨trivial, fun h0 => ?_⟩⟩
    · show (0 : ℝ) < qr
      linarith
    rw [dout] at hz
    have h1 := closure_ball_subset_closedBall hz
    rw [mem_singleton_iff] at h0
    rw [h0, mem_closedBall] at h1
    have h2 := dist_triangle (0 : ℂ) (rs n0) x
    rw [dist_zero_left] at h2
    linarith
  have inin : closedBall x ε ⊆ points d.inside := by
    intro y hy
    rw [din, mem_ball]
    have h1 := dist_triangle y x (rs n0)
    rw [dist_comm x] at h1
    have h2 := mem_closedBall.1 hy
    linarith
  have colL : points d.collar ⊆ points L.win := by
    intro y hy
    refine r1L (mem_ball.2 ?_)
    rw [dcol, mem_ball] at hy
    have h1 := dist_triangle y (rs n0) x
    linarith
  have incol : points d.inside ⊆ points d.collar := by
    rw [din, dcol]
    exact ball_subset_ball (by linarith)
  have w'in : w' ∈ points d.inside := inin (mem_closedBall.2 w'x)
  have hover : L.sh.over d.collar := over_mono (show d.collar ≤ L.win from colL) hL.over
  -- the second line begins with the ordinary line
  obtain ⟨t, tpos, hfr⟩ := cont'.2.1 d dallow (by rw [eu']; exact w'in) L.sh rfl hover
    (by rw [eu'])
  rw [eu'] at hfr
  obtain ⟨L', g', hL', hg', hf', hwin, hlogs, hread⟩ := reading (hk := hf) (hG := hG) hφ gh
    dallow (l := L.sh) rfl hover
  obtain ⟨T, H⟩ := hread (j + 1) w'in
  change Rdg hf hG F φ w h d L.sh w' (d.read p w' v L.sh h) L' g' T at H
  -- the two plane fields agree on the collar
  have colne : w' ∈ points d.collar := incol w'in
  have same : fieldCongr (sd p.q).r (restrictField d.collar g) (restrictField d.collar g') := by
    have h1 : d.collar ≤ L.win := colL
    have h2 : d.collar ≤ L'.win := by rw [hwin]
    have h3 := sheet_eqOn (l := L.sh) (l' := L'.sh) rfl (over_mono h1 hL.over)
      (over_mono h2 hL'.over) (by rw [dcol]; exact (convex_ball _ _).isPreconnected) colne
      (hlogs colne)
    have h4 := hf'.restrict hL' h2
    have h6 : fieldCongr (sd p.q).r (L.sh.field d.collar p h) (restrictField d.collar g') :=
      (congrArg (fun H => fieldCongr (sd p.q).r H (restrictField d.collar g'))
        (field_eq h3 p h)).mpr h4
    exact fc_trans (fc_symm (Fits.restrict ⟨n, hn⟩ hL h1)) h6
  obtain ⟨T1, T1', vT, e, he⟩ := start_same ((q2 j).rd 0) ((hg'.rd (j + 1))) same colne
    (t := vA') (fun q hq => incol (inin (ball_subset_closedBall (small q hq))))
  change ∀ r : Iic T1, ln F φ w' g' (e r : ℝ) = ln F φ w' g (r : ℝ) at he
  set em : ℝ → ℝ := fun q => (e ⟨min q T1, mem_Iic.2 (min_le_right _ _)⟩ : ℝ) with hem
  have emc : Continuous em := continuous_subtype_val.comp
    (e.continuous.comp ((continuous_id.min continuous_const).subtype_mk _))
  have emm : StrictMonoOn em (Iic T1) := by
    intro a ha b' hb' h
    refine Subtype.coe_lt_coe.2 (e.strictMono (Subtype.coe_lt_coe.1 ?_))
    show min a T1 < min b' T1
    rwa [min_eq_left ha, min_eq_left hb']
  have emln : ∀ q ≤ T1, ln F φ w' g' (em q) = ln F φ w' g q := by
    intro q hq
    have := he ⟨min q T1, mem_Iic.2 (min_le_right _ _)⟩
    simp only [hem]
    rw [this]
    show ln F φ w' g (min q T1) = _
    rw [min_eq_left hq]
  have vAT : vA' ≤ T1 := vT.le
  have rdg' : Ridge (ln F φ w' g') w' := ((hg'.rd (j + 1))).ridge
  -- the exit is after this piece
  have inY : ∀ q' ≤ em vA', ln F φ w' g' q' ∈ points d.inside := by
    intro q' hq'
    have hq'' : q' ≤ (e ⟨T1, mem_Iic.2 le_rfl⟩ : ℝ) :=
      hq'.trans (e.monotone (show (⟨min vA' T1, mem_Iic.2 (min_le_right _ _)⟩ : Iic T1) ≤ ⟨T1, mem_Iic.2 le_rfl⟩ from
        min_le_right vA' T1))
    have hmem : q' ∈ Iic T1' := hq''.trans (e ⟨T1, mem_Iic.2 le_rfl⟩).2
    set r := e.symm ⟨q', hmem⟩ with hr
    have er : e r = ⟨q', hmem⟩ := e.apply_symm_apply _
    have h1 := he r
    rw [er] at h1
    have rv : (r : ℝ) ≤ vA' := by
      by_contra hc
      have : (⟨min vA' T1, mem_Iic.2 (min_le_right _ _)⟩ : Iic T1) < r := by
        show min vA' T1 < (r : ℝ)
        rw [min_eq_left vAT]
        exact not_le.1 hc
      have := e.strictMono this
      rw [er] at this
      exact absurd hq' (not_le.2 this)
    change ln F φ w' g' q' = _ at h1
    rw [h1]
    exact inin (ball_subset_closedBall (small _ rv))
  have Tex : em vA' < T := by
    by_contra hc
    exact H.exit (inY T (not_lt.1 hc))
  -- the common initial arc
  have Yc : Continuous fun r => Complex.exp (Y.u r) := Complex.continuous_exp.comp cont'.1.1
  have Yloc : ∀ q > 0, LocArc (fun r => Complex.exp (Y.u r)) q := fun q hq =>
    locArc_of (cont'.1.2.2.2.1 q hq)
  have harc : arc (ini w' (ln F φ w' g') T) 0 1 = arc (fun r => Complex.exp (Y.u r)) 0 t :=
    H.read.symm.trans hfr.symm
  obtain ⟨ς, ς0, ς1, fol⟩ := fol_of_arcs zero_lt_one tpos
    (ini_continuous rdg' T).continuousOn (fun q hq => ini_arc rdg' hq.1) Yc.continuousOn
    (fun q hq => Yloc q hq.1) harc
  -- the germ of the loop at `b`
  have germ0 := germ
  obtain ⟨ε0, ε0pos, σg, σgb, gfol⟩ := germ
  set b1 := b - ε0 / 2 with hb1
  have b1b : b1 < b := by linarith
  have sub : Icc b1 b ⊆ Icc (b - ε0) (b + ε0) := Icc_subset_Icc (by linarith) (by linarith)
  have σgv : ∀ r ∈ Icc b1 b, σg r ≤ vA := fun r hr => by
    rw [← σgb]
    exact gfol.mono.monotoneOn (sub hr) (sub ⟨b1b.le, le_rfl⟩) hr.2
  have σgv' : ∀ r ∈ Icc b1 b, σg r ≤ vA' := fun r hr => (σgv r hr).trans vv.le
  set ρ : ℝ → ℝ := fun r => Real.exp (em (σg r) - T) with hρ
  have ρ1 : ∀ r ∈ Icc b1 b, ρ r ∈ Ioc (0 : ℝ) 1 := by
    intro r hr
    refine ⟨Real.exp_pos _, ?_⟩
    have h1 : em (σg r) ≤ em vA' := by
      rcases (σgv' r hr).lt_or_eq with h | h
      · exact (emm (show σg r ∈ Iic T1 from (σgv' r hr).trans vAT) vAT h).le
      · rw [h]
    refine Real.exp_le_one_iff.2 (by linarith)
  have ρc : ContinuousOn ρ (Icc b1 b) := Real.continuous_exp.comp_continuousOn
    ((emc.comp_continuousOn (gfol.cont.mono sub)).sub continuousOn_const)
  have ρm : StrictMonoOn ρ (Icc b1 b) := by
    intro r hr r' hr' h
    refine Real.exp_lt_exp.2 (sub_lt_sub_right ?_ T)
    exact emm (show σg r ∈ Iic T1 from (σgv' r hr).trans vAT) ((σgv' r' hr').trans vAT)
      (gfol.mono (sub hr) (sub hr') h)
  set Ψ : ℝ → ℝ := fun r => ς (ρ r) with hΨ
  have maps : MapsTo ρ (Icc b1 b) (Icc 0 1) := fun r hr => ⟨(ρ1 r hr).1.le, (ρ1 r hr).2⟩
  have Ψc : ContinuousOn Ψ (Icc b1 b) := fol.cont.comp ρc maps
  have Ψm : StrictMonoOn Ψ (Icc b1 b) := fun r hr r' hr' h =>
    fol.mono (maps hr) (maps hr') (ρm hr hr' h)
  have Ψpos : ∀ r ∈ Icc b1 b, Complex.exp (Y.u (Ψ r)) = Complex.exp (l r) := by
    intro r hr
    have h1 : Complex.exp (Y.u (ς (ρ r))) = ini w' (ln F φ w' g') T (ρ r) :=
      fol.pos _ (maps hr)
    have h2 : ln F φ w' g (σg r) = Complex.exp (l r) := gfol.pos r (sub hr)
    have h3 : T + Real.log (ρ r) = em (σg r) := by
      simp only [hρ, Real.log_exp]; ring
    show Complex.exp (Y.u (ς (ρ r))) = _
    rw [h1, ini_pos (ρ1 r hr).1, h3, emln _ ((σgv' r hr).trans vAT), h2]
  have Ψ0 : ∀ r ∈ Icc b1 b, 0 ≤ Ψ r := fun r hr => by
    have := fol.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ (maps hr) (maps hr).1
    rwa [ς0] at this
  set tb := Ψ b with htb
  have bmem : b ∈ Icc b1 b := ⟨b1b.le, le_rfl⟩
  have b1mem : b1 ∈ Icc b1 b := ⟨le_rfl, b1b.le⟩
  have e0tb : Ψ b1 < tb := Ψm b1mem bmem b1b
  -- the logarithms: up to `tb` the second line stays in the disc
  have Yin : ∀ q ∈ Icc 0 tb, Complex.exp (Y.u q) ∈ points L.win := by
    intro q hq
    have hρb := maps bmem
    have qt : q ∈ Icc (ς 0) (ς (ρ b)) := by rw [ς0]; exact hq
    obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc hρb.1
      (fol.cont.mono (Icc_subset_Icc le_rfl hρb.2)) qt
    have h1 : Complex.exp (Y.u (ς r)) = ini w' (ln F φ w' g') T r :=
      fol.pos _ ⟨hr.1, hr.2.trans hρb.2⟩
    rw [← hrq, h1]
    rcases hr.1.lt_or_eq with r0' | r0'
    · rw [ini_pos r0']
      refine colL (incol (inY _ ?_))
      have h2 : Real.log r ≤ Real.log (ρ b) := Real.log_le_log r0' hr.2
      have h3 : Real.log (ρ b) = em (σg b) - T := Real.log_exp _
      have h4 : em (σg b) ≤ em vA' := by
        rw [σgb]; exact (emm (show vA ∈ Iic T1 from vv.le.trans vAT) vAT vv).le
      linarith
    · rw [ini_nonpos (le_of_eq r0'.symm)]; exact w'L
  have Ylog : EqOn Y.u (fun q => L.sh.log (Complex.exp (Y.u q))) (Icc 0 tb) := by
    have tb0 : 0 ≤ tb := Ψ0 b bmem
    refine log_eqOn isPreconnected_Icc cont'.1.1.continuousOn
      (hL.over.1.continuousOn.comp Yc.continuousOn Yin) (fun q hq => ((hL.over.2 _ (Yin q hq)).trans (sub_zero _)).symm)
      (a := 0) ⟨le_rfl, tb0⟩ ?_
    show Y.u 0 = L.sh.log (Complex.exp (Y.u 0))
    rw [Y0, eu']
  have Ytb : Y.u tb = l b := by
    rw [Ylog ⟨Ψ0 b bmem, le_rfl⟩]
    show L.sh.log (Complex.exp (Y.u (Ψ b))) = l b
    rw [Ψpos b bmem]
    exact hlog
  obtain ⟨σ0, σ0c, σ0m, σ0val, σ0left⟩ := inv_Icc b1b.le Ψc Ψm
  have σ0tb : σ0 tb = b := σ0left b bmem
  have p0 : ∀ q ∈ Icc (Ψ b1) tb, l (σ0 q) = Y.u q := by
    have eq1 : EqOn (fun r => Y.u (Ψ r)) l (Icc b1 b) := by
      refine log_eqOn isPreconnected_Icc (cont'.1.1.comp_continuousOn Ψc) O.cont.continuousOn
        Ψpos (a := b) bmem ?_
      exact Ytb
    intro q hq
    have h1 := eq1 (σ0val q hq).1
    change Y.u (Ψ (σ0 q)) = l (σ0 q) at h1
    rw [(σ0val q hq).2] at h1
    exact h1.symm
  -- follow backwards
  obtain ⟨t1, σ, t1pos, t1tb, σtb, σc, σm, σp, noback⟩ := back_meet O.cont O.per τpos lloc
    cont'.1.1 off (Ψ0 b1 b1mem) e0tb σ0c σ0m p0
  set a1 := σ t1 with ha1
  -- move to a late period
  obtain ⟨k, hk'⟩ : ∃ k : ℤ, s + 1 - a1 ≤ k * τ := by
    refine ⟨⌈(s + 1 - a1) / τ⌉, ?_⟩
    have := Int.le_ceil ((s + 1 - a1) / τ)
    rwa [div_le_iff₀ τpos] at this
  set a := a1 + k * τ with ha
  have as1 : s + 1 ≤ a := by linarith
  have lper : ∀ y, l (y + k * τ) = l y := fun y => (O.per.int_mul k) y
  have ca : expc l a = Complex.exp (Y.u t1) := by
    show Complex.exp (l (a1 + k * τ)) = _
    rw [lper, σp t1 ⟨le_rfl, t1tb.le⟩]
  -- the change of time is positive there
  have ψpos : ∀ r, s + 1 ≤ r → 0 < ψ r := by
    intro r hr
    by_contra hc
    have hc' := not_lt.1 hc
    have con : ∀ y ∈ Icc s r, l y = u := by
      intro y hy
      rw [hl y hy.1]
      exact (c1.1).1.2.1 _ ((ψm.monotone hy.2).trans hc')
    obtain ⟨d', hd', hi⟩ := lloc s
    set d1 := min d' 1 with hd1
    have d1pos : 0 < d1 := lt_min hd' one_pos
    have d1d : d1 ≤ d' := min_le_left _ _
    have d11 : d1 ≤ 1 := min_le_right _ _
    have := hi (x₁ := s) (x₂ := s + d1) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ((con s ⟨le_rfl, by linarith⟩).trans (con (s + d1) ⟨by linarith, by linarith⟩).symm)
    linarith
  set A : Passage := { X.passage with offset := -v - (0 : ℤ) * (p.r - period p.q) + i0 * period p.q }
    with hA
  set B : Passage := { Y.passage with offset := -v } with hB
  have arcX : ∀ q > 0, X.passage.localArc q := c1.1.1.2.2.2.1
  have arcY : ∀ q > 0, Y.passage.localArc q := cont'.1.2.2.2.1
  have Xz : Continuous fun q => Complex.exp (X.u q) := Complex.continuous_exp.comp c1.1.1.1
  have Ac : ∀ r, s ≤ r → A.pos (ψ r) = expc l r := fun r hr => by
    show Complex.exp (X.u (ψ r)) = Complex.exp (l r)
    rw [hl r hr]
  -- the chords of the receiver
  have Aloc : ∀ r ∈ Icc a (a + τ), A.localArc (ψ r) := fun r hr =>
    arcX _ (ψpos r (as1.trans hr.1))
  obtain ⟨h1, h1pos, h1δ, Pc, Pa⟩ := chord_arg (A := A) ψc ψm τpos δpos Aloc
  have trans := turn_transfer (c := expc l) (s0 := s0) (a := a) (j := 2 * j2 + 1) O.ccont O.cper
    τpos δpos short θc θa (by rw [θt]; push_cast; ring) h1pos h1δ Pc (fun r hr y hy => by
      have h := (Pa r hr y hy).2
      rw [Ac (r + y) (by linarith [hr.1, hy.1]), Ac r (by linarith [hr.1])] at h
      exact h)
  have angle : ∀ᶠ y in 𝓝[>] (0 : ℝ), A.arg (ψ (a + τ)) (ψ (a + τ + y)) =
      A.arg (ψ a) (ψ (a + y)) + 2 * π * ((2 * j2 + 1 : ℤ) : ℝ) := by
    filter_upwards [Ioc_mem_nhdsGT h1pos] with y hy using trans y hy
  -- the rule at the two meetings
  have rule0 := rule 0
  have mk : ∀ (r : ℝ) (m : ℤ), r = a + m * τ → s + 1 ≤ r → l r = Y.u t1 →
      A.rule B p.q (ψ r) t1 := by
    intro r m hm hr lr
    have hd : deck 0 (X.u (ψ r)) = Y.u t1 := by
      rw [show deck 0 (X.u (ψ r)) = X.u (ψ r) by simp [deck], ← hl r (by linarith), lr]
    refine (rule0 (ψ r) t1 (ψpos r hr) t1pos hd).2 ?_
    rintro ⟨u1, hu1, v1, hv1, u1r, v1t, harc'⟩
    change arc (fun q => Complex.exp (X.u q)) u1 (ψ r) =
      arc (fun q => Complex.exp (Y.u q)) v1 t1 at harc'
    have u1pos : 0 < u1 := hu1
    have v1pos : 0 < v1 := hv1
    obtain ⟨ς2, ς2a, ς2b, fol2⟩ := fol_of_arcs v1t u1r Yc.continuousOn
      (fun q hq => Yloc q (v1pos.trans hq.1)) Xz.continuousOn
      (fun q hq => locArc_of (arcX q (u1pos.trans hq.1))) harc'.symm
    -- close to the meeting the old line is on the loop
    have c2 : Tendsto ς2 (𝓝[<] t1) (𝓝 (ψ r)) := by
      have h := (fol2.cont t1 ⟨v1t.le, le_rfl⟩).tendsto
      rw [ς2b] at h
      exact h.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT v1t))
    have low : ψ (r - 1 / 2) < ψ r := ψm (by linarith)
    obtain ⟨v2, hv2, hv3⟩ := ((show ∀ᶠ q in 𝓝[<] t1, q ∈ Ioo v1 t1 from
      Ioo_mem_nhdsLT v1t).and (c2.eventually (Ioi_mem_nhds low))).exists
    have sub2 : Icc v2 t1 ⊆ Icc v1 t1 := Icc_subset_Icc hv2.1.le le_rfl
    have rng : ∀ q ∈ Icc v2 t1, ς2 q ∈ Icc (ψ (r - 1 / 2)) (ψ r) := by
      intro q hq
      refine ⟨hv3.le.trans (fol2.mono.monotoneOn (sub2 ⟨le_rfl, hv2.2.le⟩) (sub2 hq) hq.1), ?_⟩
      rw [← ς2b]
      exact fol2.mono.monotoneOn (sub2 hq) ⟨v1t.le, le_rfl⟩ hq.2
    obtain ⟨χ, χc, χm, χval, χleft⟩ := inv_Icc (show r - 1 / 2 ≤ r by linarith)
      ψc.continuousOn (ψm.strictMonoOn _)
    set σ' : ℝ → ℝ := fun q => χ (ς2 q) + (a1 - r) with hσ'
    have σ'c : ContinuousOn σ' (Icc v2 t1) :=
      (χc.comp (fol2.cont.mono sub2) rng).add continuousOn_const
    have σ'm : StrictMonoOn σ' (Icc v2 t1) := by
      intro q hq q' hq' h
      have := χm (rng q hq) (rng q' hq') (fol2.mono (sub2 hq) (sub2 hq') h)
      simp only [hσ']
      linarith
    have σ't : σ' t1 = a1 := by
      simp only [hσ', ς2b]
      rw [χleft r ⟨by linarith, le_rfl⟩]
      ring
    refine noback v2 (v1pos.trans hv2.1) hv2.2 σ' σ'c σ'm σ't ?_
    have cr' : ∀ y, expc l (y + (a1 - r)) = expc l y := by
      intro y
      have e : y + (a1 - r) = y + ((-(k + m) : ℤ) : ℝ) * τ := by
        rw [hm, ha]; push_cast; ring
      rw [e]
      exact (O.cper.int_mul _) y
    have eq1 : EqOn (fun q => l (σ' q)) Y.u (Icc v2 t1) := by
      refine log_eqOn isPreconnected_Icc (O.cont.comp_continuousOn σ'c) cont'.1.1.continuousOn
        (fun q hq => ?_) (a := t1) ⟨hv2.2.le, le_rfl⟩ ?_
      · show expc l (σ' q) = Complex.exp (Y.u q)
        have h1 := χval (ς2 q) (rng q hq)
        have h2 : Complex.exp (X.u (ς2 q)) = Complex.exp (Y.u q) := fol2.pos q (sub2 hq)
        have h3 : expc l (χ (ς2 q)) = Complex.exp (Y.u q) := by
          rw [← Ac _ (by linarith [h1.1.1])]
          show Complex.exp (X.u (ψ (χ (ς2 q)))) = _
          rw [h1.2, h2]
        simp only [hσ']
        rw [cr', h3]
      · show l (σ' t1) = Y.u t1
        rw [σ't]
        exact σp t1 ⟨le_rfl, t1tb.le⟩
    exact fun q hq => eq1 hq
  have lat : l a = Y.u t1 := by
    show l (a1 + k * τ) = _
    rw [lper]
    exact σp t1 ⟨le_rfl, t1tb.le⟩
  have r1' := mk a 0 (by simp) as1 lat
  have r2' := mk (a + τ) 1 (by simp) (by linarith) (by rw [O.per]; exact lat)
  -- the second line after the meeting
  have σ2c : ContinuousOn (fun q => σ q + k * τ) (Icc t1 tb) := σc.add continuousOn_const
  have σ2m : StrictMonoOn (fun q => σ q + k * τ) (Icc t1 tb) := fun q hq q' hq' h => by
    have := σm hq hq' h
    show σ q + k * τ < σ q' + k * τ
    linarith
  refine two_meets (A := A) (B := B) (k := p.q) (a := a) (t := t1) (τ := τ) (v := tb) (η := 1)
    (c := expc l) (ψ := ψ) (σ := fun q => σ q + k * τ) (T := 2 * j2 + 1) O.cper τpos one_pos ψc ψm
    (fun r hr => Ac r (by linarith [hr.1])) (Aloc a ⟨le_rfl, by linarith⟩)
    (Aloc (a + τ) ⟨by linarith, le_rfl⟩) (arcY t1 t1pos) ca.symm t1tb σ2c σ2m rfl
    (fun q hq => ?_) angle r1' r2' (by omega) ?_
  · show Complex.exp (l (σ q + k * τ)) = Complex.exp (Y.u q)
    rw [lper, σp q hq]
  · have h1 : chi p.q ≠ 0 := σ_ne (p := sd p.q) (good hf) hk
    unfold period
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h1

end IGBlueprint.Lib.PrintedEscape
