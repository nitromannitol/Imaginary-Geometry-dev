import IGBlueprint.Lib.N63_5FinOne
import IGBlueprint.Lib.N63_5FinHit

/-!
# Node 63.5: the loop at the target winds once about the points of the common disk

`Com d`: the common disk in the coordinate of the upper disk. The stopped arms miss it (they are parts of the rays from the second label), and it comes close to a real point
of the fresh shore between the feet of the arms. So `dip_wind` applies (`prec_one`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N68_3Fin (Foot foot_of bks_of feet_ends feet_pic cover_closed)

variable {d : Host} {s : Side} {F : Sph → ℂ}

/-- The common disk in the coordinate of the upper disk. -/
def Cmd (d : Host) (p : Sph) : Sph := exchange (common d p)

theorem cmd_cont (h : Hs d) : ContinuousOn (Cmd d) (closure half) :=
  N17_2Rev.continuous_exchange.comp_continuousOn (N63_1Fin.com_inc h.X h.hc h.R).cont

theorem cmd_half (h : Hs d) {p : Sph} (hp : p ∈ half) : Cmd d p ∈ half := N63_1Fin.exch_up (N63_1Fin.com_up h.X h.hc h.R hp)

theorem cmd_cl (h : Hs d) {p : Sph} (hp : p ∈ closure half) : Cmd d p ∈ closure half := N63_1Fin.exch_cl (N63_1Fin.com_spec h.X h.R hp).1

theorem cmd_out (h : Hs d) {p : Sph} (hp : p ∈ closure half) : d.inC (Cmd d p) = outD d p := (N63_1Fin.com_spec h.X h.R hp).2

theorem cmd_pole (h : Hs d) {p : Sph} (hp : p ∈ closure half) : Cmd d p ≠ pole := fun e => by
  have h1 := congrArg exchange e
  rw [Cmd, N63_1Fin.exch_exch, N17_2Ends.exchange_pole] at h1
  exact N63_1Fin.com_nz h.X h.R hp h1

/-- The points of the common disk. -/
def Com (d : Host) : Set ℂ := (fun p => value (Cmd d p)) '' half

theorem com_pt (h : Hs d) {v : ℂ} (hv : v ∈ Com d) : ∃ p ∈ half, pt v = Cmd d p := by
  obtain ⟨p, hp, rfl⟩ := hv
  exact ⟨p, hp, N47_2Fin.pt_value (cmd_pole h (subset_closure hp))⟩

theorem com_conn (h : Hs d) : IsPreconnected (Com d) := by
  have h1 : IsPreconnected (half : Set Sph) := ((convex_halfSpace_im_gt 0).isPreconnected).image pt OnePoint.continuous_coe.continuousOn
  refine h1.image _ ?_
  exact fun p hp => (WindSwap.continuousAt_value (cmd_pole h (subset_closure hp))).comp_continuousWithinAt ((cmd_cont h p (subset_closure hp)).mono subset_closure)

/-- The stopped arms are parts of the rays, so they miss the open lower disk. -/
theorem arm_mis (R : Rd d s) (hh : Hit d s) (hA : ContinuousOn d.inC (stoppedArm d.K .bare d.q d.g s).trace) {x : Sph} (hx : x ∈ (stoppedArm d.K .bare d.q d.g s).trace) :
    d.inC x ∉ onSphere (d.V.window d.u) := by
  have h1 : d.inC x ∈ ((stoppedArm d.K .bare d.q d.g s).map d.inC).trace := by
    rw [N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl hA]; exact ⟨x, hx, rfl⟩
  have h2 : d.inC x ∈ (d.b.arm d.j s).trace := by
    obtain ⟨t, ht, e⟩ := hh.arm
    rw [← e, N60_4Fin.part_tr _ le_rfl ht.1 ht.2] at h1
    exact image_mono (Icc_subset_Icc_right ht.2) h1
  exact disjoint_left.1 R.mis h2

/-- **A fresh real point between the feet**, close to `0`. -/
theorem fresh_near (h : Hs d) (hF : Lif d F) {δ : ℝ} (hδ : 0 < δ) : ∃ (p : Sph) (x₀ : ℝ), p ∈ closure half ∧ Cmd d p = realPt x₀ ∧ x₀ ≠ 0 ∧ |x₀| < δ ∧
    outD d p ∈ onSphere (d.V.window d.u) := by
  obtain ⟨s, hs⟩ : ∃ s, foot d s ≠ pole := by
    by_contra hn
    push Not at hn
    have h1 := (N63_1Fin.ft_pole (e := depth d) .left).1 (hn .left)
    have h2 := (N63_1Fin.ft_pole (e := depth d) .right).1 (hn .right)
    have h3 := (N63_1Fin.depths h.R).lt
    have h1' : depth d .right = 0 := h1
    have h2' : depth d .left = 0 := h2
    rw [h1', h2'] at h3; exact lt_irrefl _ h3
  have hq := h.S.q_mem
  have hne : (F (foot d s)).im ≠ 0 := N56_9Fin.ray_ne (hF.foot_line h hs)
  -- the cover is continuous on the line close to `0`
  have hc : ContinuousAt (fun y : ℝ => coverIn d.q (up (y * Complex.I))) 0 := by
    refine ContinuousAt.comp (g := coverIn d.q) (N56_9Fin.coverIn_at hq (up_ne _)) ?_
    exact (up_cont.comp (by fun_prop : Continuous fun y : ℝ => (y : ℂ) * Complex.I)).continuousAt
  have h0 : coverIn d.q (up (((0 : ℝ) : ℂ) * Complex.I)) = pt 0 := by rw [Complex.ofReal_zero, zero_mul]; exact cov_zero hq
  have hU : (fun y : ℝ => coverIn d.q (up (y * Complex.I))) ⁻¹' (pt '' ball 0 δ) ∈ 𝓝 (0 : ℝ) := by
    refine hc.preimage_mem_nhds ?_
    rw [h0]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hδ, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  -- an interval between `0` and the switch
  obtain ⟨α, β, hab, h1, h2⟩ : ∃ α β : ℝ, α < β ∧ Ioo α β ⊆ uIcc (F (foot d s)).im 0 ∧ Ioo α β ⊆ ball 0 ε := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · refine ⟨max (F (foot d s)).im (-ε), 0, max_lt h1 (by linarith), fun y hy => ?_, fun y hy => ?_⟩
      · rw [uIcc_of_le h1.le]; exact ⟨(le_max_left _ _).trans hy.1.le, hy.2.le⟩
      · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact ⟨(le_max_right _ _).trans_lt hy.1, hy.2.trans hε⟩
    · refine ⟨0, min (F (foot d s)).im ε, lt_min h1 hε, fun y hy => ?_, fun y hy => ?_⟩
      · rw [uIcc_of_ge h1.le]; exact ⟨hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
      · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hy.1], hy.2.trans_le (min_le_right _ _)⟩
  obtain ⟨x, x1, x2, x3⟩ := hF.fresh_val h hs hab h1
  have e1 := hF.over_im (realPt_mem x) (hF.fresh_re h x1)
  obtain ⟨z, hz, ez⟩ := hb (h2 x3)
  obtain ⟨y, hy, e2⟩ := h.ray s x1
  have hy0 := N56_9Fin.ray_ne hy
  have e3 : Cmd d (realPt x) = realPt (-y⁻¹) := by show exchange _ = _; rw [← e2, N9_4Fin.exch_real hy0]
  refine ⟨realPt x, -y⁻¹, realPt_mem x, e3, neg_ne_zero.2 (inv_ne_zero hy0), ?_, x2⟩
  have e4 : pt z = realPt (-y⁻¹) := ez.trans (e1.trans e3)
  have e5 : z = ((-y⁻¹ : ℝ) : ℂ) := OnePoint.coe_injective e4
  rw [e5, mem_ball_zero_iff, Complex.norm_real] at hz
  exact hz

/-- **The loop at the target winds once about the points of the common disk.** -/
theorem prec_one (h : Hs d) (R : ∀ s, Rd d s) (hh : ∀ s, Hit d s) (St : Stx d.K d.q d.g) {v : ℂ} (hv : v ∈ Com d) : stoppedPrecedes d.K .bare d.g v d.q := by
  have hq := h.S.q_mem
  obtain ⟨F, hF⟩ := exists_lif h
  choose τ α x hf using foot_of hq St.stp.shape St.stp.law
  have hB := bks_of hq St.stp.shape
  have hend := feet_ends hB hf St.awy
  have a2 := arm_awy hq St.stp.shape St.stp.law St.awy
  set Y := stoppedArm d.K .bare d.q d.g with hY
  have a1 : ∀ s, (Y s).trace ⊆ closure half := fun s => by
    have h1 := N67_2Fin.part_facts (N56_9Fin.ban_of St.stp.shape hq s).cont le_rfl (hf s).time.1.le (hf s).time.2.le
    rw [show (Y s).trace = _ from (congrArg Curve.trace (hf s).arm).trans h1.2.2]
    rintro _ ⟨y, ⟨t, ht, rfl⟩, rfl⟩
    exact cover_closed hq (hB.sub s ⟨t, ⟨ht.1, ht.2.trans (hf s).time.2.le⟩, rfl⟩)
  have hC : ContinuousOn d.inC (closure half) := h.X.extC.2
  have mis : ∀ s, ∀ y ∈ (Y s).trace, d.inC y ∉ onSphere (d.V.window d.u) := fun s y hy => arm_mis (R s) (hh s) (hC.mono (a1 s)) hy
  have hxl : 0 < x .left := by have := (hf .left).pos; simpa only [Side.opp, Side.sign, one_mul] using this
  have hxr : x .right < 0 := by have := (hf .right).pos; simp only [Side.opp, Side.sign] at this; linarith
  obtain ⟨p, x₀, p1, p2, p3, p4, p5⟩ := fresh_near h hF (lt_min hxl (neg_pos.2 hxr))
  obtain ⟨q1, q2⟩ := abs_lt.1 p4
  have hb : x₀ < x .left := q2.trans_le (min_le_left _ _)
  have ha : x .right < x₀ := by linarith [min_le_right (x .left) (-x .right)]
  have hx0 : ∀ s, realPt x₀ ∉ (Y s).trace := fun s hy => mis s _ hy (by rw [← p2, cmd_out h p1]; exact p5)
  obtain ⟨r, hr, hw⟩ := dip_wind a1 a2 (fun s => (hend s).1.trans (hend s.opp).1.symm) (hend .right).2 (hend .left).2 ha hb p3 hx0
  -- a point of the common disk close to `x₀`
  obtain ⟨m, hm, hmr⟩ : ∃ m ∈ Com d, m ∈ ball (x₀ : ℂ) r := by
    have h1 : ContinuousWithinAt (fun p => value (Cmd d p)) (closure half) p :=
      (WindSwap.continuousAt_value (cmd_pole h p1)).comp_continuousWithinAt (cmd_cont h p p1)
    have h2 := (h1.mono subset_closure).mem_closure_image p1
    have h3 : value (Cmd d p) = (x₀ : ℂ) := by rw [p2]; rfl
    rw [h3] at h2
    obtain ⟨m, hm, h4⟩ := Metric.mem_closure_iff.1 h2 r hr
    exact ⟨m, hm, by rw [mem_ball, dist_comm]; exact h4⟩
  have hwm := hw m hmr
  -- the common disk is off the loop
  have hE : N68_2Fin.Ext Y (dip (x .right) (x .left)) := ⟨fun s => (hend s).1.trans (hend s.opp).1.symm, (dip_ends _ _).1.trans (hend .right).2.symm,
    (dip_ends _ _).2.trans (hend .left).2.symm, (dip_ext hxr hxl).2.2⟩
  have hoff : ∀ v ∈ Com d, pt v ∉ (N68_2Fin.loop Y (dip (x .right) (x .left))).trace := fun v hv ht => by
    obtain ⟨p', hp', e⟩ := com_pt h hv
    have hV : d.inC (pt v) ∈ onSphere (d.V.window d.u) := by
      rw [e, cmd_out h (subset_closure hp')]; exact (N63_1Fin.outD_mem h.R hp').2
    rcases hE.trace ht with (ht | ⟨t, ht, e'⟩) | ht
    · exact mis _ _ ht hV
    · obtain ⟨r', hr', e''⟩ := dip_run (a := x .right) (b := x .left) ht
      have h1 := (dipF_val ha hb p3 hr').1
      rw [← e'', e', e] at h1
      obtain ⟨z, hz, ez⟩ := cmd_half h hp'
      rw [← ez] at h1
      exact absurd (show 0 < z.im from hz) (not_lt.2 h1)
    · exact mis _ _ ht hV
  obtain ⟨n, hn⟩ := N31_7Fin.winds_exists hwm.1 hwm.2.1 (hoff v hv)
  have e1 := N31_7Fin.winds_const (com_conn h) (disjoint_left.2 fun v hv => hoff v hv) hm hv hwm hn
  refine ⟨dip (x .right) (x .left), ⟨hE.one, hE.two, (dip_ext hxr hxl).1, (dip_ext hxr hxl).2.1, hE.pole⟩, ?_⟩
  rw [e1]; exact hn

end IGBlueprint.Lib.N63_5Fin
