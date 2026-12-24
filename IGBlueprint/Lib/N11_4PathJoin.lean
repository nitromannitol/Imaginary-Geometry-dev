import IGBlueprint.Lib.N11_4PathWays

/-! # Node 11.4: the past reaches a deep point off one side

Everything is in the coordinates of the past, at the base height `D₀` of the new chord.  `tfull t` is the side `t`
with a flank label: what is beyond its cut, its closing, and the levels near the end.  The point of the past and a
point near the end are joined off `tfull t`: along the past to the crossing, along the crossing and the straight piece
in the box to the face of the side `s = t.opp`, then along the curve of that side, and from there back to the end —
along the flank of `s` and its closing where `s` has a label, along its physical ray where it is a wall — and by an
arc about the end. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Path

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4.Choice IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2

theorem turn_lift (e : End) (h : ℝ) (z : Sph) : e.turn (lift e h z) = dilation (Real.exp (-h)) (e.turn z) := by
  unfold lift
  rw [turn_dil e (Real.exp_pos _)]
  congr 2
  cases e
  · rw [if_pos rfl]
    congr 1
    change (-1 : ℝ) * h = -h
    ring
  · rw [if_neg (by decide), ← Real.exp_neg]
    congr 1
    change -((1 : ℝ) * h) = -h
    ring

theorem ne_pole_of (e : End) {z : Sph} {a b : ℝ} (h1 : z ∈ e.near a) (h2 : z ∉ e.near b) : z ≠ pole := by
  intro k
  cases e with
  | bottom => exact End.noConfusion ((near_pole _ _).1 (k ▸ h1))
  | top => exact h2 (k ▸ (near_pole _ _).2 rfl)

theorem im_of_turn (e : End) {z : Sph} {w : ℂ} (hz : z ∈ closure half) (h : e.turn z = pt w) : 0 ≤ w.im := by
  rcases turn_mem_upper e (closure_half_subset_upper hz) with ⟨v, hv, hv'⟩ | hv
  · rw [h] at hv'
    rwa [← OnePoint.coe_injective hv']
  · rw [h] at hv
    exact absurd hv (OnePoint.coe_ne_infty w)

theorem turn_polar_closed (e : End) {w : ℂ} (hw : 0 ≤ w.im) : e.turn (pt w) ∈ closure half :=
  turn_pt_upper e hw

theorem polar_im {r φ : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi) :
    0 ≤ ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).im := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)

theorem polar_norm {r φ : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

theorem polar_arg {r φ : ℝ} (hr : 0 < r) (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = φ := by
  rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

/-! ### The flanks of the two sides -/

section Two

variable {J : Junction} (hJ : J.OK) {t s : Side} (hts : t ≠ s) (ht : Gated J t) (hs : Gated J s)
  (C : Cuts J t) (E : Cuts J s)
include hJ hts ht hs

theorem other_all {w : Sph} (hw : w ∈ E.all) (near : w ∈ J.e.near (-(20 * J.L))) (hw0 : w ≠ J.e.turn (pt 0))
    (h : w ∈ C.all) : False := by
  rcases h with h | h <;> rcases hw with hw | hw
  · exact arm_arm hJ hts ht hs C E h hw near
  · exact arm_set hJ hts ht hs C E h hw
  · exact arm_set hJ hts.symm hs ht E C hw h
  · exact set_set hJ hts ht hs C E h hw hw0

end Two

/-! ### The side with its closing -/

section Side'

variable (J : Junction) (C : ∀ t, Gated J t → Cuts J t)

/-- The side `t`: what is beyond its cut, its closing, and `zed`. -/
def tfull (t : Side) (h : Gated J t) : Set Sph :=
  zed J ∪ lift J.e (Cuts.overH J) '' ((C t h).b.run '' Icc (C t h).σ 1) ∪ lift J.e (Cuts.overH J) '' (C t h).set

variable {J C}

theorem isClosed_tfull (hJ : J.OK) (t : Side) (h : Gated J t) : IsClosed (tfull J C t h) := by
  have σ0 : 0 ≤ (C t h).σ := ((C t h).new.τpos.trans (C t h).new.τσ).le
  have σ00 : 0 ≤ (C t h).τ₀ := (C t h).fixed.τpos.le
  refine ((isClosed_zone _ _).union ?_).union ?_
  · have cont : ContinuousOn (C t h).b.run (Icc (C t h).σ 1) := (run_cont' _).mono (Icc_subset_Icc σ0 le_rfl)
    exact ((isCompact_Icc.image_of_continuousOn cont).image (continuous_lift _ _)).isClosed
  · refine (IsCompact.image ?_ (continuous_lift _ _)).isClosed
    rw [(C t h).set_eq]
    refine (IsCompact.union ?_ ?_).union ?_
    · have cont : ContinuousOn (C t h).b₀.run (Icc (C t h).τ₀ (C t h).σ₀) :=
        (run_cont' _).mono (Icc_subset_Icc σ00 (C t h).fixed.σ1.le)
      exact isCompact_Icc.image_of_continuousOn cont
    · exact isCompact_range (continuous_endRay _ _)
    · exact isCompact_Icc.image (continuous_vPoint ((C t h).valid hJ h) |>.comp (by fun_prop :
        Continuous fun u : ℝ => ((vHeight (C t h).box ((C t h).b₀.run (C t h).σ₀),
          vHeight (C t h).box ((C t h).b.run (C t h).σ)), u)))

/-- A point near the end off `zed` which, seen in the label, is off the flank and the closing, is off `tfull`. -/
theorem good (hJ : J.OK) (t : Side) (h : Gated J t) {z : Sph} (hc : z ∈ closure half)
    (near : z ∈ J.e.near (-(14 * J.L))) (hp : z ≠ pole) (no : lift J.e (-(Cuts.overH J)) z ∉ (C t h).all) :
    z ∈ closure half \ (tfull J C t h ∪ {pole}) := by
  have back : lift J.e (Cuts.overH J) (lift J.e (-(Cuts.overH J)) z) = z := by
    rw [lift_lift, add_neg_cancel, lift_zero]
  have inj : Function.Injective (lift J.e (Cuts.overH J)) := (liftHomeo J.e _).injective
  refine ⟨hc, ?_⟩
  rintro (((k | k) | k) | k)
  · exact k.1 near
  · obtain ⟨y, hy, ey⟩ := far_split C hJ t h near k
    exact no (inj (ey.trans back.symm) ▸ Or.inl hy)
  · obtain ⟨y, hy, ey⟩ := k
    exact no (inj (ey.trans back.symm) ▸ Or.inr hy)
  · exact hp k

end Side'

/-! ### The arc about the end, and the way back along a side -/

section Ways

variable {J : Junction} {x x₀ : MidChord} {C : ∀ t, Gated J t → Cuts J t}
  (hC : ∀ t h, (C t h).D = x.D₀ ∧ (C t h).D₀ = x₀.D₀ ∧ (C t h).c = x.c t ∧ (C t h).c₀ = x₀.c t)
include hC

/-- The direction of a labelled side is that of the foot of its fixed flank, seen in the label. -/
theorem dir_foot (hJ : J.OK) {s : Side} (hs : Gated J s) :
    ∃ u : ℂ, u ≠ 0 ∧ 0 ≤ u.im ∧ J.e.turn ((C s hs).b₀.run (C s hs).τ₀) = pt u ∧ Real.log ‖u‖ = -(10 * J.L) ∧
      dirOf J .redraw x₀ x.D₀ s = u.arg := by
  obtain ⟨u, u0, hu, lu⟩ := turn_level J.e _ ((C s hs).foot_level hJ)
  have cl : (C s hs).b₀.run (C s hs).τ₀ ∈ closure half := (C s hs).tail_closed hJ ((C s hs).foot_tail hJ)
  refine ⟨u, u0, im_of_turn J.e cl hu, hu, lu, ?_⟩
  have fl : J.flank .redraw s = some (J.edgePiece s) := flank_gated hs
  obtain ⟨hD, hD0, -, hc0⟩ := hC s hs
  have fin : (farTail J .redraw (x₀.c s) x₀.D₀ s (J.edgePiece s)).finish
      = lift J.e (x₀.D₀ + Cuts.overH J) ((C s hs).b₀.run (C s hs).τ₀) := by
    have h := (C s hs).fixed.tailEnd
    rw [hD0, hc0] at h
    change _ = lift J.e (C s hs).h₀ _ at h
    rwa [(C s hs).h₀_eq, hD0] at h
  unfold dirOf
  rw [fl]
  dsimp only
  rw [fin]
  change Complex.arg (value (J.e.turn (lift J.e (x.D₀ - x₀.D₀) (lift J.e (x₀.D₀ + Cuts.overH J) _)))) = _
  rw [lift_lift, turn_lift, hu]
  change Complex.arg (((Real.exp _ : ℝ) : ℂ) * u) = _
  rw [Complex.arg_real_mul _ (Real.exp_pos _)]

/-- **The arc about the end** misses the labelled side `t`, if it stays off the direction of its foot. -/
theorem arc_way (hJ : J.OK) {t : Side} (ht : Gated J t) {ρ a c : ℝ} (ρ0 : 0 < ρ)
    (deep : Real.log ρ < -(12 * J.L)) (a0 : 0 ≤ a) (a1 : a ≤ Real.pi) (c0 : 0 ≤ c) (c1 : c ≤ Real.pi)
    (off : dirOf J .redraw x₀ x.D₀ t ∉ uIcc a c) :
    JoinedIn (closure half \ (tfull J C t ht ∪ {pole}))
      (J.e.turn (pt ((ρ : ℂ) * Complex.exp ((a : ℂ) * Complex.I))))
      (J.e.turn (pt ((ρ : ℂ) * Complex.exp ((c : ℂ) * Complex.I)))) := by
  have L := hJ.pos
  have ov0 : 0 ≤ Cuts.overH J := mul_nonneg (Nat.cast_nonneg _) L.le
  have ov1 : Cuts.overH J ≤ J.L := by
    have : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
    unfold Cuts.overH
    nlinarith
  set f : ℝ → Sph := fun φ => J.e.turn (pt ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) with hf
  have cont : Continuous f := (N11_4.continuous_turn J.e).comp
    (OnePoint.continuous_coe.comp (by fun_prop))
  have path : IsPathConnected (f '' uIcc a c) :=
    ((convex_uIcc a c).isPathConnected ⟨a, left_mem_uIcc⟩).image cont
  refine (path.joinedIn _ ⟨a, left_mem_uIcc, rfl⟩ _ ⟨c, right_mem_uIcc, rfl⟩).mono ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have φ0 : 0 ≤ φ := le_trans (le_min a0 c0) hφ.1
  have φ1 : φ ≤ Real.pi := le_trans hφ.2 (max_le a1 c1)
  set w : ℂ := (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) with hw
  have wn : ‖w‖ = ρ := polar_norm ρ0.le
  have w0 : w ≠ 0 := fun k => by
    rw [k, norm_zero] at wn
    exact ρ0.ne wn
  have tz : J.e.turn (f φ) = pt w := turn_turn_end _ _
  have dz : ∀ d, f φ ∈ J.e.near d ↔ Real.log ρ < -d := fun d => by
    rw [mem_near_turn J.e d w0 tz, wn]
  refine good hJ t ht (turn_polar_closed J.e (polar_im ρ0.le φ0 φ1)) ((dz _).2 (by linarith))
    (ne_pole_of J.e ((dz (12 * J.L)).2 deep) (b := -Real.log ρ) fun h => by
      have := (dz _).1 h
      linarith) ?_
  set y := lift J.e (-(Cuts.overH J)) (f φ) with hy
  have ty : J.e.turn y = pt ((Real.exp (Cuts.overH J) : ℂ) * w) := by
    rw [hy, turn_lift, neg_neg, tz]
    rfl
  have yw0 : (Real.exp (Cuts.overH J) : ℂ) * w ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') w0
  have dy : ∀ d, y ∈ J.e.near d ↔ Cuts.overH J + Real.log ρ < -d := fun d => by
    rw [mem_near_turn J.e d yw0 ty, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      wn, Real.log_mul (Real.exp_pos _).ne' ρ0.ne', Real.log_exp]
  have yd : y ∈ J.e.near (11 * J.L) := (dy _).2 (by linarith)
  rintro (h | h)
  · exact (C t ht).arm_shallow hJ h (subset_closure (near_mono J.e (by linarith) yd))
  rw [(C t ht).set_eq] at h
  rcases h with (h | h) | h
  · exact (C t ht).tail_shallow hJ h (near_mono J.e (by linarith) yd)
  · obtain ⟨u, u0, -, hu, -, dir⟩ := dir_foot hC hJ ht
    rcases endRay_cases J.e ((C t ht).foot_level hJ) h with e | ⟨r, r0, -, v, v0, hv, -, hv'⟩
    · have : J.e.turn y = pt 0 := by rw [e, turn_turn_end]
      rw [ty] at this
      exact yw0 (OnePoint.coe_injective this)
    · have vu : v = u := OnePoint.coe_injective (hv.symm.trans hu)
      rw [ty, vu] at hv'
      have eq := OnePoint.coe_injective hv'
      have a1 : Complex.arg ((r : ℂ) * u) = u.arg := Complex.arg_real_mul _ r0
      have a2 : Complex.arg ((Real.exp (Cuts.overH J) : ℂ) * w) = φ := by
        rw [Complex.arg_real_mul _ (Real.exp_pos _), hw, polar_arg ρ0 φ0 φ1]
      rw [eq, a1, ← dir] at a2
      exact off (a2 ▸ hφ)
  · exact ((C t ht).gate_near hJ ht h).2 (near_mono J.e (by linarith) yd)

/-- **The way back along a labelled side.** -/
theorem back_gated (hJ : J.OK) {t s : Side} (hts : t ≠ s) (ht : Gated J t) (hs : Gated J s) {ρ τ' : ℝ}
    (ρ0 : 0 < ρ) (deep : Real.log ρ < -(12 * J.L)) {y : ℂ}
    (hy : (C s hs).b.run τ' = (J.edgePiece s).X.B.F y) (τ'1 : (C s hs).σ ≤ τ') (τ'2 : τ' ≤ 1)
    (ya : y ∈ EndBox.frame) :
    JoinedIn (closure half \ (tfull J C t ht ∪ {pole}))
      (lift J.e (Cuts.overH J) ((J.edgePiece s).X.B.F y))
      (J.e.turn (pt ((ρ : ℂ) * Complex.exp ((dirOf J .redraw x₀ x.D₀ s : ℂ) * Complex.I)))) := by
  have L := hJ.pos
  have ov0 : 0 ≤ Cuts.overH J := mul_nonneg (Nat.cast_nonneg _) L.le
  have ov1 : Cuts.overH J ≤ J.L := by
    have : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
    unfold Cuts.overH
    nlinarith
  set E := C s hs with hE
  -- a point of the side `s` in its label
  have point : ∀ w ∈ E.all, w ∈ closure half → w ∈ J.e.near (-(8 * J.L)) → w ∉ J.e.near (11 * J.L) →
      w ≠ J.e.turn (pt 0) → lift J.e (Cuts.overH J) w ∈ closure half \ (tfull J C t ht ∪ {pole}) := by
    intro w wE wc near shal w0
    have n14 : lift J.e (Cuts.overH J) w ∈ J.e.near (-(14 * J.L)) := by
      rw [lift_near]
      exact near_mono J.e (by linarith) near
    have hi : lift J.e (Cuts.overH J) w ∉ J.e.near (Cuts.overH J + 11 * J.L) := by
      rw [lift_near, add_sub_cancel_left]
      exact shal
    refine good hJ t ht (map_mem_closure (continuous_lift _ _) wc fun _ h => dil_half (Real.exp_pos _) h)
      n14 (ne_pole_of J.e n14 hi) ?_
    have back : lift J.e (-(Cuts.overH J)) (lift J.e (Cuts.overH J) w) = w := by
      rw [lift_lift, neg_add_cancel, lift_zero]
    rw [back]
    exact other_all hJ hts ht hs (C t ht) E wE (near_mono J.e (by linarith) near) w0
  have σ0 : 0 ≤ E.σ := (E.new.τpos.trans E.new.τσ).le
  have valid : E.box.valid := E.valid hJ hs
  have Fy : (J.edgePiece s).X.B.F y ∈ E.box.area := ⟨y, ya, rfl⟩
  have Fn := E.gate_near_area hJ hs Fy
  -- the point of the flank is on its arm
  have τ's : τ' ≤ E.s₁ := by
    by_contra h
    exact E.new.far τ' ⟨(not_le.1 h).le, τ'2⟩ (hy ▸ near_mono J.e (by linarith) Fn.1)
  have armw : ∀ r ∈ Icc E.σ τ', E.b.run r ∈ E.arm := fun r hr => ⟨r, ⟨hr.1, hr.2.trans τ's⟩, rfl⟩
  have arm8 : ∀ r ∈ Icc E.σ τ', E.b.run r ∈ J.e.near (-(8 * J.L)) := by
    intro r hr
    by_contra h
    have := E.new.stay r ⟨hr.1, hr.2.trans τ's⟩ τ' ⟨hr.2, τ's⟩ h
    exact this (hy ▸ near_mono J.e (by linarith) Fn.1)
  have p1 : JoinedIn (closure half \ (tfull J C t ht ∪ {pole}))
      (lift J.e (Cuts.overH J) ((J.edgePiece s).X.B.F y)) (lift J.e (Cuts.overH J) (E.b.run E.σ)) := by
    have cont : ContinuousOn (fun r => lift J.e (Cuts.overH J) (E.b.run r)) (Icc E.σ τ') :=
      (continuous_lift _ _).comp_continuousOn ((run_cont' _).mono (Icc_subset_Icc σ0 τ'2))
    have path := ((convex_Icc E.σ τ').isPathConnected (nonempty_Icc.2 τ'1)).image' cont
    rw [← hy]
    refine (path.joinedIn _ ⟨τ', right_mem_Icc.2 τ'1, rfl⟩ _ ⟨E.σ, left_mem_Icc.2 τ'1, rfl⟩).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    have a := armw r hr
    have sh : E.b.run r ∉ J.e.near (11 * J.L) := fun h =>
      E.arm_shallow hJ a (subset_closure (near_mono J.e (by linarith) h))
    refine point _ (Or.inl a) (E.arm_closed hJ a) (arm8 r hr) sh fun k => ?_
    exact sh (k ▸ end_near J.e _)
  have setpoint : ∀ w ∈ E.set, w ∈ closure half → w ∈ J.e.near (-(8 * J.L)) → w ∉ J.e.near (11 * J.L) →
      lift J.e (Cuts.overH J) w ∈ closure half \ (tfull J C t ht ∪ {pole}) := fun w a b c d =>
    point w (Or.inr a) b c d fun k => d (k ▸ end_near J.e _)
  -- along the gate
  have p2 : JoinedIn (closure half \ (tfull J C t ht ∪ {pole}))
      (lift J.e (Cuts.overH J) (E.b.run E.σ)) (lift J.e (Cuts.overH J) (E.b₀.run E.σ₀)) := by
    have hc : Continuous fun u : ℝ => lift J.e (Cuts.overH J)
        (vPoint E.box (vHeight E.box (E.b₀.run E.σ₀)) (vHeight E.box (E.b.run E.σ)) u) :=
      (continuous_lift _ _).comp ((continuous_vPoint valid).comp (by fun_prop :
        Continuous fun u : ℝ => ((vHeight E.box (E.b₀.run E.σ₀), vHeight E.box (E.b.run E.σ)), u)))
    have val : ∀ w ∈ vMid E.box, ∀ h, h = vHeight E.box w → E.box.F ⟨0, max (-4) (min 4 h)⟩ = w := by
      rintro _ ⟨z, ⟨fz, re, im⟩, rfl⟩ h rfl
      rw [N11_4.Choice.vHeight_mid valid fz]
      have i := abs_le.1 im
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      congr 1
      exact Complex.ext re.symm rfl
    have at0 : vPoint E.box (vHeight E.box (E.b₀.run E.σ₀)) (vHeight E.box (E.b.run E.σ)) 0
        = E.b₀.run E.σ₀ := by
      unfold vPoint
      rw [sub_zero, one_mul, zero_mul, add_zero]
      exact val _ E.fixed.gate _ rfl
    have at1 : vPoint E.box (vHeight E.box (E.b₀.run E.σ₀)) (vHeight E.box (E.b.run E.σ)) 1
        = E.b.run E.σ := by
      unfold vPoint
      rw [sub_self, zero_mul, zero_add, one_mul]
      exact val _ E.new.gate _ rfl
    have path := ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image hc
    have h := path.joinedIn _ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩ _ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    beta_reduce at h
    rw [at0, at1] at h
    refine h.mono ?_
    rintro _ ⟨u, hu, rfl⟩
    have g : vPoint E.box (vHeight E.box (E.b₀.run E.σ₀)) (vHeight E.box (E.b.run E.σ)) u ∈ E.gate :=
      ⟨u, hu, rfl⟩
    have gn := E.gate_near hJ hs g
    have ga := E.gate_area hJ hs g
    refine setpoint _ (by rw [E.set_eq]; exact Or.inr g) (subset_closure (valid.2.2 ga))
      (near_mono J.e (by linarith) gn.1) fun k => gn.2 (near_mono J.e (by linarith) k)
  -- along the fixed flank
  have p3 : JoinedIn (closure half \ (tfull J C t ht ∪ {pole}))
      (lift J.e (Cuts.overH J) (E.b₀.run E.σ₀)) (lift J.e (Cuts.overH J) (E.b₀.run E.τ₀)) := by
    have τσ : E.τ₀ ≤ E.σ₀ := E.fixed.τσ.le
    have cont : ContinuousOn (fun r => lift J.e (Cuts.overH J) (E.b₀.run r)) (Icc E.τ₀ E.σ₀) :=
      (continuous_lift _ _).comp_continuousOn
        ((run_cont' _).mono (Icc_subset_Icc E.fixed.τpos.le E.fixed.σ1.le))
    have path := ((convex_Icc E.τ₀ E.σ₀).isPathConnected (nonempty_Icc.2 τσ)).image' cont
    refine (path.joinedIn _ ⟨E.σ₀, right_mem_Icc.2 τσ, rfl⟩ _ ⟨E.τ₀, left_mem_Icc.2 τσ, rfl⟩).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    have a : E.b₀.run r ∈ E.tail := ⟨r, hr, rfl⟩
    refine setpoint _ (by rw [E.set_eq]; exact Or.inl (Or.inl a)) (E.tail_closed hJ a)
      (near_mono J.e (by linarith) (E.tail_bank hJ hs a)) fun k => ?_
    exact E.tail_shallow hJ a (near_mono J.e (by linarith) k)
  -- along the ray to the end, to the depth of the arc
  have p4 : JoinedIn (closure half \ (tfull J C t ht ∪ {pole}))
      (lift J.e (Cuts.overH J) (E.b₀.run E.τ₀))
      (J.e.turn (pt ((ρ : ℂ) * Complex.exp ((dirOf J .redraw x₀ x.D₀ s : ℂ) * Complex.I)))) := by
    obtain ⟨u, u0, uim, hu, lu, dir⟩ := dir_foot hC hJ hs
    rw [← hE] at hu
    have un : ‖u‖ = Real.exp (-(10 * J.L)) := by rw [← lu, Real.exp_log (norm_pos_iff.2 u0)]
    set r₁ := ρ * Real.exp (Cuts.overH J) / ‖u‖ with hr₁
    have r₁0 : 0 < r₁ := div_pos (mul_pos ρ0 (Real.exp_pos _)) (norm_pos_iff.2 u0)
    have lr : Real.log r₁ = Real.log ρ + Cuts.overH J + 10 * J.L := by
      rw [hr₁, Real.log_div (mul_pos ρ0 (Real.exp_pos _)).ne' (norm_ne_zero_iff.2 u0),
        Real.log_mul ρ0.ne' (Real.exp_pos _).ne', Real.log_exp, lu]
      ring
    have r₁1 : r₁ ≤ 1 := by
      have : Real.log r₁ < 0 := by rw [lr]; linarith
      exact ((Real.log_neg_iff r₁0).1 this).le
    set g : ℝ → Sph := fun r => lift J.e (Cuts.overH J) (J.e.turn (pt ((r : ℂ) * u))) with hg
    have cont : Continuous g := (continuous_lift _ _).comp ((N11_4.continuous_turn J.e).comp
      (OnePoint.continuous_coe.comp (by fun_prop)))
    have at1 : g 1 = lift J.e (Cuts.overH J) (E.b₀.run E.τ₀) := by
      simp only [hg, Complex.ofReal_one, one_mul]
      rw [← hu, turn_turn_end]
    have atr : g r₁ = J.e.turn (pt ((ρ : ℂ) * Complex.exp ((dirOf J .redraw x₀ x.D₀ s : ℂ) * Complex.I))) := by
      have : J.e.turn (g r₁) = pt ((ρ : ℂ) * Complex.exp ((dirOf J .redraw x₀ x.D₀ s : ℂ) * Complex.I)) := by
        simp only [hg]
        rw [turn_lift, turn_turn_end]
        change pt ((Real.exp (-(Cuts.overH J)) : ℂ) * ((r₁ : ℂ) * u)) = _
        congr 1
        rw [dir]
        have polar := Complex.norm_mul_exp_arg_mul_I u
        have scal : Real.exp (-(Cuts.overH J)) * r₁ * ‖u‖ = ρ := by
          rw [hr₁, Real.exp_neg]
          field_simp
        calc (Real.exp (-(Cuts.overH J)) : ℂ) * ((r₁ : ℂ) * u)
            = (Real.exp (-(Cuts.overH J)) : ℂ) * ((r₁ : ℂ) * ((‖u‖ : ℂ) * Complex.exp (u.arg * Complex.I))) := by
              rw [polar]
          _ = ((Real.exp (-(Cuts.overH J)) * r₁ * ‖u‖ : ℝ) : ℂ) * Complex.exp (u.arg * Complex.I) := by
              push_cast
              ring
          _ = (ρ : ℂ) * Complex.exp (u.arg * Complex.I) := by rw [scal]
      rw [← this, turn_turn_end]
    have path := ((convex_Icc r₁ (1 : ℝ)).isPathConnected (nonempty_Icc.2 r₁1)).image cont
    have h := path.joinedIn _ ⟨1, right_mem_Icc.2 r₁1, rfl⟩ _ ⟨r₁, left_mem_Icc.2 r₁1, rfl⟩
    rw [at1, atr] at h
    refine h.mono ?_
    rintro _ ⟨r, hr, rfl⟩
    have r0 : 0 < r := r₁0.trans_le hr.1
    have ru0 : (r : ℂ) * u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 r0.ne') u0
    set w := J.e.turn (pt ((r : ℂ) * u)) with hw
    have tw : J.e.turn w = pt ((r : ℂ) * u) := turn_turn_end _ _
    have dw : ∀ d, w ∈ J.e.near d ↔ Real.log r - 10 * J.L < -d := fun d => by
      rw [mem_near_turn J.e d ru0 tw, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le,
        Real.log_mul r0.ne' (norm_ne_zero_iff.2 u0), lu, sub_eq_add_neg]
    have lr0 : Real.log r ≤ 0 := Real.log_nonpos r0.le hr.2
    have lr1 : Real.log r₁ ≤ Real.log r := Real.log_le_log r₁0 hr.1
    have ray : w ∈ endRay J.e (E.b₀.run E.τ₀) := by
      refine ⟨⟨r, r0.le, hr.2⟩, ?_⟩
      beta_reduce
      rw [hu]
      rfl
    have wc : w ∈ closure half := by
      refine turn_polar_closed J.e ?_
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg r0.le uim
    have w8 : w ∈ J.e.near (-(8 * J.L)) := (dw _).2 (by linarith)
    have n14 : lift J.e (Cuts.overH J) w ∈ J.e.near (-(14 * J.L)) := by
      rw [lift_near]
      exact near_mono J.e (by linarith) w8
    have hi : lift J.e (Cuts.overH J) w ∉ J.e.near (Cuts.overH J + (10 * J.L - Real.log r)) := by
      rw [lift_near, add_sub_cancel_left, dw]
      linarith
    have w0 : w ≠ J.e.turn (pt 0) := fun k => by
      have : J.e.turn w = pt 0 := by rw [k, turn_turn_end]
      rw [tw] at this
      exact ru0 (OnePoint.coe_injective this)
    show lift J.e (Cuts.overH J) w ∈ _
    refine good hJ t ht (map_mem_closure (continuous_lift _ _) wc fun _ h => dil_half (Real.exp_pos _) h)
      n14 (ne_pole_of J.e n14 hi) ?_
    have back : lift J.e (-(Cuts.overH J)) (lift J.e (Cuts.overH J) w) = w := by
      rw [lift_lift, neg_add_cancel, lift_zero]
    rw [back]
    exact other_all hJ hts ht hs (C t ht) E (Or.inr (by rw [E.set_eq]; exact Or.inl (Or.inr ray)))
      (near_mono J.e (by linarith) w8) w0
  exact ((p1.trans p2).trans p3).trans p4

end Ways

/-! ### The physical rays, seen from the end -/

theorem exch_real {a : ℝ} (ha : a ≠ 0) : exchange (pt (a : ℂ)) = pt ((-a⁻¹ : ℝ) : ℂ) := by
  have a' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  change dilation (-1) (if (a : ℂ) = 0 then pole else pt (a : ℂ)⁻¹) = _
  rw [if_neg a']
  change pt (((-1 : ℝ) : ℂ) * (a : ℂ)⁻¹) = _
  congr 1
  push_cast
  ring

/-- Seen from the end, a physical ray is a real half line. -/
theorem turn_ray (e : End) (s : Side) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ z : Sph, z ∈ s.physicalRay ↔ ∃ a : ℝ, 0 < σ * a ∧ e.turn z = pt (a : ℂ) := by
  have ss : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  cases e with
  | bottom =>
    refine ⟨s.sign, ss, fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨a, ha, h.symm⟩
  | top =>
    have nz : ∀ a : ℝ, 0 < -s.sign * a → a ≠ 0 := fun a h k => by
      rw [k, mul_zero] at h
      exact lt_irrefl _ h
    have flip : ∀ a : ℝ, s.sign * (-a⁻¹) = (-s.sign) * a⁻¹ := fun a => by ring
    refine ⟨-s.sign, by rcases ss with h | h <;> rw [h] <;> simp, fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have x0 : x ≠ 0 := fun k => by
        change 0 < s.sign * x at hx
        rw [k, mul_zero] at hx
        exact lt_irrefl _ hx
      refine ⟨-x⁻¹, ?_, exch_real x0⟩
      have e : -s.sign * -x⁻¹ = s.sign * x * (x⁻¹) ^ 2 := by field_simp
      rw [e]
      exact mul_pos hx (pow_two_pos_of_ne_zero (inv_ne_zero x0))
    · rintro ⟨a, ha, h⟩
      have a0 := nz a ha
      refine ⟨-a⁻¹, ?_, ?_⟩
      · change 0 < s.sign * -a⁻¹
        have e : s.sign * -a⁻¹ = -s.sign * a * (a⁻¹) ^ 2 := by field_simp
        rw [e]
        exact mul_pos ha (pow_two_pos_of_ne_zero (inv_ne_zero a0))
      · have k : z = End.top.turn (pt (a : ℂ)) := by rw [← h, turn_turn_end]
        rw [k]
        exact (exch_real a0).symm

theorem ray_dil {r : ℝ} (hr : 0 < r) {s : Side} {z : Sph} (hz : z ∈ s.physicalRay) :
    dilation r z ∈ s.physicalRay := by
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨r * x, ?_, ?_⟩
  · change 0 < s.sign * (r * x)
    rw [mul_left_comm]
    exact mul_pos hr hx
  · change pt ((r * x : ℝ) : ℂ) = pt ((r : ℂ) * (x : ℂ))
    rw [Complex.ofReal_mul]

theorem ray_lift (e : End) (h : ℝ) {s : Side} {z : Sph} (hz : z ∈ s.physicalRay) : lift e h z ∈ s.physicalRay :=
  ray_dil (Real.exp_pos _) hz

theorem ray_notMem_half {s : Side} {z : Sph} (hz : z ∈ s.physicalRay) : z ∉ half := by
  obtain ⟨x, -, rfl⟩ := hz
  rintro ⟨w, hw, h⟩
  have : w = (x : ℂ) := OnePoint.coe_injective h
  change 0 < w.im at hw
  rw [this, Complex.ofReal_im] at hw
  exact lt_irrefl _ hw

theorem ray_closed {s : Side} {z : Sph} (hz : z ∈ s.physicalRay) : z ∈ closure half := by
  obtain ⟨x, -, rfl⟩ := hz
  exact turn_polar_closed .bottom (le_of_eq (Complex.ofReal_im x).symm)

section Wall

variable {J : Junction} {x x₀ : MidChord} {C : ∀ t, Gated J t → Cuts J t}
  (hC : ∀ t h, (C t h).D = x.D₀ ∧ (C t h).D₀ = x₀.D₀ ∧ (C t h).c = x.c t ∧ (C t h).c₀ = x₀.c t)

theorem dir_wall {s : Side} (hs : ¬ Gated J s) {σ : ℝ} (ss : σ = 1 ∨ σ = -1)
    (ray : ∀ z : Sph, z ∈ s.physicalRay ↔ ∃ a : ℝ, 0 < σ * a ∧ J.e.turn z = pt (a : ℂ))
    {a : ℝ} (ha : 0 < σ * a) : dirOf J .redraw x₀ x.D₀ s = Complex.arg (a : ℂ) := by
  have fl : J.flank .redraw s = none := by
    simp only [Junction.flank]
    rw [if_neg (show ¬ J.e.wallValue (J.p.wall s) ≠ 0 from hs)]
  unfold dirOf
  rw [fl]
  dsimp only
  have mem : ∀ b : ℝ, 0 < σ * b → pt (b : ℂ) ∈ J.e.turn '' s.physicalRay := fun b hb =>
    ⟨J.e.turn (pt (b : ℂ)), (ray _).2 ⟨b, hb, turn_turn_end _ _⟩, turn_turn_end _ _⟩
  rcases ss with h | h
  · have a0 : 0 < a := by rwa [h, one_mul] at ha
    rw [if_neg, Complex.arg_ofReal_of_nonneg a0.le]
    intro k
    have m := mem 1 (by rw [h]; norm_num)
    rw [k] at m
    obtain ⟨y, hy, e⟩ := m
    have : y = 1 := Complex.ofReal_injective (OnePoint.coe_injective e)
    rw [this] at hy
    exact absurd hy (by norm_num)
  · have a0 : a < 0 := by
      rw [h] at ha
      linarith
    rw [if_pos, Complex.arg_ofReal_of_neg a0]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨b, hb, e⟩ := (ray _).1 hw
      rw [h] at hb
      exact ⟨b, show b < 0 by linarith, e.symm⟩
    · rintro ⟨b, hb, rfl⟩
      change b < 0 at hb
      exact mem b (by rw [h]; linarith)

include hC

/-- A labelled side, with its closing, stays off the physical ray of a side which is a wall. -/
theorem all_off_ray (hJ : J.OK) {t : Side} (ht : Gated J t) (hs : ¬ Gated J t.opp)
    (off : ∀ P, J.flank .redraw t = some P →
      Disjoint (farTail J .redraw (x₀.c t) x₀.D₀ t P).trace t.opp.physicalRay)
    {w : Sph} (hw : w ∈ t.opp.physicalRay) (h : w ∈ (C t ht).all) : False := by
  set s := t.opp with hsd
  set F := C t ht with hF
  have wall : J.e.displacement (J.p.wall t) ≠ 0 := by
    unfold End.displacement
    have h : J.e.wallValue (J.p.wall t) ≠ 0 := ht
    revert h
    cases J.e <;> simp [End.wallValue]
  have shape := ((hJ.central.edgeCompact J.h t ht).2 F.k F.new.mem).2.1
  unfold WallShape at shape
  rw [if_neg wall] at shape
  have tailoff : ∀ r ∈ Icc F.τ₀ F.σ₀, F.b₀.run r ∉ s.physicalRay := by
    intro r hr k
    obtain ⟨-, hD0, -, hc0⟩ := hC t ht
    have tl := F.fixed.tail
    rw [hD0, hc0] at tl
    have m : lift J.e F.h₀ (F.b₀.run r) ∈ (farTail J .redraw (x₀.c t) x₀.D₀ t (J.edgePiece t)).trace := by
      rw [tl]
      exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact Set.disjoint_left.1 (off _ (flank_gated ht)) m (ray_lift _ _ k)
  obtain ⟨σ, ss, ray⟩ := turn_ray J.e s
  rcases h with h | h
  · have k : w ∈ F.k.trace := F.arm_eq ▸ h
    exact Set.disjoint_left.1 shape.1 k hw
  rw [F.set_eq] at h
  rcases h with (h | h) | h
  · obtain ⟨r, hr, rfl⟩ := h
    exact tailoff r hr hw
  · obtain ⟨a, ha, tw⟩ := (ray w).1 hw
    have a0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun k => by
      rw [k, mul_zero] at ha
      exact lt_irrefl _ ha
    rcases endRay_cases J.e (F.foot_level hJ) h with e | ⟨r, r0, -, v, v0, hv, -, hv'⟩
    · have : J.e.turn w = pt 0 := by rw [e, turn_turn_end]
      rw [tw] at this
      exact a0 (OnePoint.coe_injective this)
    · rw [tw] at hv'
      have eq : (a : ℂ) = (r : ℂ) * v := OnePoint.coe_injective hv'
      have ve : v = ((a / r : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, eq, mul_div_cancel_left₀ v (Complex.ofReal_ne_zero.2 r0.ne')]
      have foot : F.b₀.run F.τ₀ ∈ s.physicalRay := by
        refine (ray _).2 ⟨a / r, ?_, by rw [hv, ve]⟩
        rw [← mul_div_assoc]
        exact div_pos ha r0
      exact tailoff F.τ₀ ⟨le_rfl, F.fixed.τσ.le⟩ foot
  · exact ray_notMem_half hw ((F.valid hJ ht).2.2 (F.gate_area hJ ht h))

/-- **The way back along a wall.** -/
theorem back_wall (hJ : J.OK) {t : Side} (ht : Gated J t) (hs : ¬ Gated J t.opp)
    (off : ∀ P, J.flank .redraw t = some P →
      Disjoint (farTail J .redraw (x₀.c t) x₀.D₀ t P).trace t.opp.physicalRay)
    {ρ : ℝ} (ρ0 : 0 < ρ) (deep : Real.log ρ < -(12 * J.L)) {g : Sph} (hg : g ∈ t.opp.physicalRay)
    (near : g ∈ J.e.near (-(14 * J.L))) (far : g ∉ closure (J.e.near (Cuts.overH J))) :
    JoinedIn (closure half \ (tfull J C t ht ∪ {pole})) g
      (J.e.turn (pt ((ρ : ℂ) * Complex.exp ((dirOf J .redraw x₀ x.D₀ t.opp : ℂ) * Complex.I)))) := by
  have L := hJ.pos
  have ov0 : 0 ≤ Cuts.overH J := mul_nonneg (Nat.cast_nonneg _) L.le
  have ov1 : Cuts.overH J ≤ J.L := by
    have : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
    unfold Cuts.overH
    nlinarith
  obtain ⟨σ, ss, ray⟩ := turn_ray J.e t.opp
  obtain ⟨a, ha, tg⟩ := (ray g).1 hg
  have a0 : a ≠ 0 := fun k => by
    rw [k, mul_zero] at ha
    exact lt_irrefl _ ha
  have an : 0 < |a| := abs_pos.2 a0
  have a0' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 a0
  have dg : ∀ d, g ∈ J.e.near d ↔ Real.log |a| < -d := fun d => by
    rw [mem_near_turn J.e d a0' tg, Complex.norm_real, Real.norm_eq_abs]
  have shallow : -J.L ≤ Real.log |a| := by
    by_contra h
    exact far (subset_closure ((dg _).2 (by linarith [not_le.1 h])))
  have a14 : Real.log |a| < 14 * J.L := by
    have := (dg _).1 near
    linarith
  have ρa : ρ ≤ |a| := by
    have : Real.log ρ ≤ Real.log |a| := by linarith
    exact (Real.log_le_log_iff ρ0 an).1 this
  set ε : ℝ := a / |a| with hε
  have εn : |ε| = 1 := by rw [hε, abs_div, abs_abs, div_self an.ne']
  have εσ : 0 < σ * ε := by
    rw [hε, ← mul_div_assoc]
    exact div_pos ha an
  set w : ℝ → Sph := fun r => J.e.turn (pt ((r * ε : ℝ) : ℂ)) with hw
  have cont : Continuous w := (N11_4.continuous_turn J.e).comp
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have atA : w |a| = g := by
    have : |a| * ε = a := by rw [hε, mul_div_cancel₀ _ an.ne']
    simp only [hw, this]
    rw [← tg, turn_turn_end]
  have atρ : w ρ = J.e.turn (pt ((ρ : ℂ) * Complex.exp ((dirOf J .redraw x₀ x.D₀ t.opp : ℂ) * Complex.I))) := by
    rw [dir_wall hs ss ray ha]
    simp only [hw]
    congr 2
    have polar := Complex.norm_mul_exp_arg_mul_I (a : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at polar
    have : Complex.exp ((Complex.arg (a : ℂ) : ℂ) * Complex.I) = (ε : ℂ) := by
      rw [hε, Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 an.ne'), mul_comm]
      exact polar
    rw [this, Complex.ofReal_mul]
  have path := ((convex_Icc ρ |a|).isPathConnected (nonempty_Icc.2 ρa)).image cont
  have h := path.joinedIn _ ⟨|a|, right_mem_Icc.2 ρa, rfl⟩ _ ⟨ρ, left_mem_Icc.2 ρa, rfl⟩
  rw [atA, atρ] at h
  refine h.mono ?_
  rintro _ ⟨r, hr, rfl⟩
  have r0 : 0 < r := ρ0.trans_le hr.1
  have rn : ‖((r * ε : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, εn, mul_one, abs_of_pos r0]
  have rε : ((r * ε : ℝ) : ℂ) ≠ 0 := fun k => by
    rw [k, norm_zero] at rn
    exact r0.ne rn
  have tw : J.e.turn (w r) = pt ((r * ε : ℝ) : ℂ) := turn_turn_end _ _
  have dw : ∀ d, w r ∈ J.e.near d ↔ Real.log r < -d := fun d => by
    rw [mem_near_turn J.e d rε tw, rn]
  have wray : w r ∈ t.opp.physicalRay := by
    refine (ray _).2 ⟨r * ε, ?_, tw⟩
    rw [mul_left_comm]
    exact mul_pos r0 εσ
  have n14 : w r ∈ J.e.near (-(14 * J.L)) := by
    have : Real.log r ≤ Real.log |a| := Real.log_le_log r0 hr.2
    exact (dw _).2 (by linarith)
  refine good hJ t ht (ray_closed wray) n14 (ne_pole_of J.e n14 (b := -Real.log r) fun k => ?_) fun k =>
    all_off_ray hC hJ ht hs off (ray_lift _ _ wray) k
  have := (dw _).1 k
  linarith

end Wall

/-! ### From the past to the end, off one labelled side -/

section Join

variable {J : Junction} {x x₀ : MidChord} {C : ∀ t, Gated J t → Cuts J t}
  (hC : ∀ t h, (C t h).D = x.D₀ ∧ (C t h).D₀ = x₀.D₀ ∧ (C t h).c = x.c t ∧ (C t h).c₀ = x₀.c t)
include hC

theorem dir_mem (hJ : J.OK) (s : Side) :
    0 ≤ dirOf J .redraw x₀ x.D₀ s ∧ dirOf J .redraw x₀ x.D₀ s ≤ Real.pi := by
  by_cases hs : Gated J s
  · obtain ⟨u, -, uim, -, -, dir⟩ := dir_foot hC hJ hs
    rw [dir]
    exact ⟨Complex.arg_nonneg_iff.2 uim, Complex.arg_le_pi u⟩
  · have fl : J.flank .redraw s = none := by
      simp only [Junction.flank]
      rw [if_neg (show ¬ J.e.wallValue (J.p.wall s) ≠ 0 from hs)]
    unfold dirOf
    rw [fl]
    dsimp only
    split_ifs
    · exact ⟨Real.pi_pos.le, le_rfl⟩
    · exact ⟨le_rfl, Real.pi_pos.le⟩

/-- The past and a point deep at the end are joined off a labelled side and its closing, if the angle of the point
is such that the arc from the other side does not sweep over the direction of this side. -/
theorem conn_gated (hJ : J.OK) (b : Bridge J .redraw x) (hK : (J.midK J.i).Nonempty)
    (hP : x.P.trace ⊆ closure half) (hs : x.P.Simple) (hc : ∀ t, (x.c t).Simple)
    (front : (J.box .redraw).F.front (x.past J .redraw)) {u0 : ℝ} (hu : u0 ∈ Ico (0 : ℝ) 1)
    (phalf : lift J.e ((J.a : ℝ) * J.L) (((J.box .redraw).F.box.toV (x.past J .redraw)).run u0) ∈ half)
    (p0deep : ∀ v ∈ Icc u0 1, up J .redraw x (((J.box .redraw).F.box.toV (x.past J .redraw)).run v)
      ∉ closure (J.e.near (x.D₀ + 7 * J.L)))
    {ρ θ : ℝ} (ρ0 : 0 < ρ) (deep : Real.log ρ < -(12 * J.L)) (θ0 : 0 < θ) (θ1 : θ < Real.pi)
    {t : Side} (ht : Gated J t)
    (offW : ¬ Gated J t.opp → ∀ P, J.flank .redraw t = some P →
      Disjoint (farTail J .redraw (x₀.c t) x₀.D₀ t P).trace t.opp.physicalRay)
    (off : dirOf J .redraw x₀ x.D₀ t ∉ uIcc (dirOf J .redraw x₀ x.D₀ t.opp) θ) :
    JoinedIn (halfᶜ ∪ tfull J C t ht)ᶜ
      (lift J.e ((J.a : ℝ) * J.L) (((J.box .redraw).F.box.toV (x.past J .redraw)).run u0))
      (J.e.turn (pt ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
  have L := hJ.pos
  set o := (J.a : ℝ) * J.L with ho
  have o0 : 0 ≤ o := mul_nonneg (Nat.cast_nonneg _) L.le
  have o1 : o ≤ J.L := by
    have : (J.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
    nlinarith
  have ov0 : 0 ≤ Cuts.overH J := mul_nonneg (Nat.cast_nonneg _) L.le
  have ov1 : Cuts.overH J ≤ J.L := by
    have : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
    unfold Cuts.overH
    nlinarith
  have tne : t ≠ t.opp := by cases t <;> decide
  obtain ⟨-, -, hbox, hout, hA, hv, -, -⟩ := N11_4F.box_facts hJ (κ := .redraw) trivial
  set B := (J.A.mid J.i).B with hBd
  have hB : B.valid := (hJ.valid.1 J.i).1
  have th : Through (J.A.mid J.i).broad J.e J.L 8 := (hJ.models.midThrough J.i).1
  set z := x.past J .redraw with hz
  set V := (J.box .redraw).F.box.toV z with hV
  obtain ⟨-, -, inK, follows, ext⟩ := front
  have crosses : N11_4R.Crosses (J.box .redraw).F.box (x.cross J .redraw) := by
    obtain ⟨-, -, -, -, -, -, -, hK, -⟩ := hv
    exact hK _ inK
  change (J.box .redraw).F.outer.follows V.rev at follows
  rw [hout] at follows
  change (J.A.mid J.i).broad.follows V.rev at follows
  have zs : z.Simple := N6_5.simple_map_dilation hs (Real.exp_pos _)
  have zh : z.trace ⊆ closure half := by
    have : z.trace = lift J.e (-(x.height₀ J .redraw)) '' x.P.trace := by
      have e : z = x.P.map (dilation (Real.exp (J.e.sign * -(x.height₀ J .redraw)))) := by
        rw [hz, mul_neg]
        rfl
      rw [e, N6_5.trace_map_dilation _ (Real.exp_pos _)]
      rfl
    rw [this]
    rintro _ ⟨y, hy, rfl⟩
    have maps : MapsTo (lift J.e (-(x.height₀ J .redraw))) half half := fun w hw =>
      dil_half (Real.exp_pos _) hw
    exact map_mem_closure (continuous_lift _ _) (hP hy) maps
  obtain ⟨T, σ, cut, -, -⟩ := N11_3Fin.exists_cut hB z
  have hVB : (J.box .redraw).F.box = B := hbox
  have Vseg : V = N11_3Fin.seg z.run 0 σ := by rw [hV, hVB]; exact cut.toV
  have Xseg : x.cross J .redraw = N11_3Fin.seg z.run σ T := by
    unfold MidChord.cross
    rw [hVB]
    exact cut.cross
  have σT : σ ∈ Icc (0 : ℝ) 1 := ⟨cut.σ_mem.1, cut.σ_mem.2.trans cut.T_mem.2⟩
  have zc := N11_3Fin.run_cont z
  have Vtr : V.trace = z.run '' Icc 0 σ := by
    rw [Vseg, N11_3Fin.seg_trace zc N11_3Fin.I0 σT, uIcc_of_le σT.1]
  have Xtr : (x.cross J .redraw).trace = z.run '' Icc σ T := by
    rw [Xseg, N11_3Fin.seg_trace zc σT cut.T_mem, uIcc_of_le cut.σ_mem.2]
  have Vfin : V.finish = z.run σ := by rw [Vseg]; exact (N11_3Fin.seg_ends zc N11_3Fin.I0 σT).2
  have Vsub : V.trace ⊆ z.trace := by
    rw [Vtr]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨hs.1, hs.2.trans σT.2⟩, rfl⟩
  have Vmem : ∀ u ∈ Icc (0 : ℝ) 1, V.run u ∈ V.trace := fun u hu => ⟨u, hu, rfl⟩
  have u0I : u0 ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have upl : ∀ p, up J .redraw x p = lift J.e (x.D₀ + o) p := fun _ => rfl
  have deep0 : ∀ v ∈ Icc u0 1, V.run v ∉ closure (J.e.near (7 * J.L - o)) := by
    intro v hv h
    refine p0deep v hv ?_
    rw [upl]
    refine lift_closure J.e _ _ ?_
    have e : x.D₀ + 7 * J.L - (x.D₀ + o) = 7 * J.L - o := by ring
    rwa [e]
  have revV : V.rev.trace = V.trace := N10_7Fin.rev_trace V
  set G := closure half \ (tfull J C t ht ∪ {pole}) with hG
  -- the past
  have sh : ∀ p, lift J.e (-(Cuts.overH J)) (lift J.e o p) = lift J.e (shift J) p := by
    intro p
    rw [lift_lift]
    congr 1
    unfold shift
    rw [ho]
    ring
  have half_o : ∀ p ∈ closure half, lift J.e o p ∈ closure half := fun p hp =>
    map_mem_closure (continuous_lift _ _) hp fun _ h => dil_half (Real.exp_pos _) h
  have s1 : JoinedIn G (lift J.e o (V.run u0)) (lift J.e o (V.run 1)) := by
    have cont : ContinuousOn (fun u => lift J.e o (V.run u)) (Icc u0 1) :=
      (continuous_lift _ _).comp_continuousOn ((run_cont' V).mono (Icc_subset_Icc hu.1 le_rfl))
    have path := ((convex_Icc u0 (1 : ℝ)).isPathConnected (nonempty_Icc.2 hu.2.le)).image' cont
    refine (path.joinedIn _ ⟨u0, left_mem_Icc.2 hu.2.le, rfl⟩ _ ⟨1, right_mem_Icc.2 hu.2.le, rfl⟩).mono ?_
    rintro _ ⟨u, huv, rfl⟩
    have uI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans huv.1, huv.2⟩
    set p := V.run u with hp
    have pV : p ∈ V.trace := Vmem u uI
    have pc : p ∈ closure half := zh (Vsub pV)
    obtain ⟨n, hn, pn⟩ := N11_4F.mem_patch th.ends.1 follows (revV.symm ▸ pV)
    have bank : p ∈ J.e.near (-(4 * J.L)) := th.banks n hn ⟨pn, pc⟩
    have near14 : lift J.e o p ∈ J.e.near (-(14 * J.L)) := by
      rw [lift_near]
      exact near_mono J.e (by linarith) bank
    have d0 := deep0 u huv
    have hi : lift J.e o p ∉ J.e.near (7 * J.L) := by
      rw [lift_near]
      exact fun h => d0 (subset_closure h)
    refine good hJ t ht (half_o p pc) near14 (ne_pole_of J.e near14 hi) fun k => ?_
    rw [sh] at k
    rcases k with k | k
    · exact tube_arm hJ ht (C t ht) hK hn pn pc k
    · exact tube_set hJ ht (C t ht) hK hn pn pc (fun h => d0 (subset_closure h)) k
  -- the crossed box
  have boxpt : ∀ p ∈ B.area, lift J.e o p ∈ G := by
    intro p hp
    have ph : p ∈ half := hB.2.2 hp
    have d := (depth_box J.e hB hA hp).1
    have pn : p ∈ J.e.near (-J.L) := by
      rw [N11_4F.mem_near_iff J.e _ ph]
      linarith
    have near14 : lift J.e o p ∈ J.e.near (-(14 * J.L)) := by
      rw [lift_near]
      exact near_mono J.e (by linarith) pn
    have ph' : lift J.e o p ∈ half := dil_half (Real.exp_pos _) ph
    have hi : lift J.e o p ∉ J.e.near (7 * J.L) := by
      rw [lift_near]
      exact fun h => mid_area_depth hJ hp (near_mono J.e (by linarith) h)
    refine good hJ t ht (subset_closure ph') near14 (ne_pole_of J.e near14 hi) fun k => ?_
    rw [sh] at k
    exact box_all hJ ht (C t ht) hK hp k
  -- along the crossing to the start of the straight piece
  have Fξ := b.onCross
  change B.F b.ξ ∈ (x.cross J .redraw).trace at Fξ
  have start : JoinedIn G (lift J.e o (V.run 1)) (lift J.e o (B.F b.ξ)) := by
    have m := Fξ
    rw [Xtr] at m
    obtain ⟨r1, hr1, er⟩ := m
    have f : V.run 1 = z.run σ := Vfin
    have cont : ContinuousOn (fun r => lift J.e o (z.run r)) (Icc σ r1) :=
      (continuous_lift _ _).comp_continuousOn (zc.mono (Icc_subset_Icc σT.1 (hr1.2.trans cut.T_mem.2)))
    have path := ((convex_Icc σ r1).isPathConnected (nonempty_Icc.2 hr1.1)).image' cont
    rw [f, ← er]
    refine (path.joinedIn _ ⟨σ, left_mem_Icc.2 hr1.1, rfl⟩ _ ⟨r1, right_mem_Icc.2 hr1.1, rfl⟩).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    refine boxpt _ ?_
    have m : z.run r ∈ (x.cross J .redraw).trace := by
      rw [Xtr]
      exact ⟨r, ⟨hr.1, hr.2.trans hr1.2⟩, rfl⟩
    have m' := crosses.2.2.2 m
    rw [hVB] at m'
    exact image_mono (fun _ h => h.1.1) m'
  -- the straight piece
  have frameB : ∀ u v : ℂ, u ∈ roomStart → v ∈ roomStart → segment ℝ u v ⊆ EndBox.frame := fun u v a c _ h =>
    (room_segment a c h).1
  have segJ : ∀ (E : EndBox), E.valid → ∀ (h : ℝ) (u v : ℂ), u ∈ roomStart → v ∈ roomStart →
      (∀ y ∈ segment ℝ u v, lift J.e h (E.F y) ∈ G) → JoinedIn G (lift J.e h (E.F u)) (lift J.e h (E.F v)) := by
    intro E hE h u v a c m
    have cont : ContinuousOn (fun y => lift J.e h (E.F y)) (segment ℝ u v) :=
      (continuous_lift _ _).comp_continuousOn (hE.1.mono (frameB u v a c))
    have path := ((convex_segment u v).isPathConnected ⟨u, left_mem_segment _ _ _⟩).image' cont
    refine (path.joinedIn _ ⟨u, left_mem_segment _ _ _, rfl⟩ _ ⟨v, right_mem_segment _ _ _, rfl⟩).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact m y hy
  set s := t.opp with hsd
  have face := (b.face s).1
  have s3 : JoinedIn G (lift J.e o (B.F b.ξ)) (lift J.e o (B.F (b.η s))) :=
    segJ B hB o _ _ b.start face fun y hy => boxpt _ ⟨y, frameB _ _ b.start face hy, rfl⟩
  -- the curve of the other side
  have hmeet : b.γ s (b.t₀ s) = lift J.e o (B.F (b.η s)) := b.meet s
  have ts := b.time s
  have closed_γ : ∀ u ∈ Icc (b.t₀ s) 1, b.γ s u ∈ closure half := by
    intro u hu'
    have uI : u ∈ Icc (0 : ℝ) 1 := ⟨ts.1.le.trans hu'.1, hu'.2⟩
    have cl : u ∈ closure (Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]
      exact uI
    have m := (((b.cont s) u uI).mono Ico_subset_Icc_self).mem_closure_image cl
    refine closure_mono ?_ m
    rintro _ ⟨v, hv, rfl⟩
    exact b.inside s v hv
  have s4 : JoinedIn G (b.γ s (b.t₀ s)) (b.γ s 1) := by
    have cont : ContinuousOn (b.γ s) (Icc (b.t₀ s) 1) := (b.cont s).mono (Icc_subset_Icc ts.1.le le_rfl)
    have path := ((convex_Icc (b.t₀ s) (1 : ℝ)).isPathConnected (nonempty_Icc.2 ts.2.le)).image' cont
    refine (path.joinedIn _ ⟨b.t₀ s, left_mem_Icc.2 ts.2.le, rfl⟩ _ ⟨1, right_mem_Icc.2 ts.2.le, rfl⟩).mono ?_
    rintro _ ⟨u, hu', rfl⟩
    have m : b.γ s u ∈ b.γ s '' Icc (b.t₀ s) 1 := ⟨u, hu', rfl⟩
    have lv := b.level s m
    have h8 : b.γ s u ∉ J.e.near (8 * J.L) := fun h => lv.2 (subset_closure h)
    refine good hJ t ht (closed_γ u hu') lv.1 (ne_pole_of J.e lv.1 h8) fun k => ?_
    exact room_all hJ ht (C t ht) (s := s) (Set.disjoint_left.1 (b.block s) m) h8 k
  have toγ : JoinedIn G (lift J.e o (V.run u0)) (b.γ s 1) := by
    refine ((s1.trans start).trans s3).trans ?_
    rw [← hmeet]
    exact s4
  -- back to the end along the other side
  set q' := J.e.turn (pt ((ρ : ℂ) * Complex.exp ((dirOf J .redraw x₀ x.D₀ s : ℂ) * Complex.I))) with hq'
  have back : JoinedIn G (b.γ s 1) q' := by
    by_cases g : Gated J s
    · have T := b.tie s _ (flank_gated g)
      set E := C s g with hE
      have valid : (J.edgePiece s).X.B.valid := E.valid hJ g
      have e1 : b.γ s 1 = lift J.e (Cuts.overH J) ((J.edgePiece s).X.B.F (b.ζ s)) := T.2.2.1
      have e2 : lift J.e (x.D₀ + Cuts.overH J) ((J.edgePiece s).X.B.F (b.ξ' s)) ∈ beyond J .redraw x s := T.2.2.2
      obtain ⟨hD, -, hcc, -⟩ := hC s g
      rw [← hE] at hD hcc
      have be := E.beyond_eq (hcc ▸ hc s)
      rw [hcc, hD] at be
      unfold beyond at e2
      rw [be] at e2
      obtain ⟨w, ⟨τ', τ'm, ew⟩, e3⟩ := e2
      have eτ : E.b.run τ' = (J.edgePiece s).X.B.F (b.ξ' s) := ew.trans ((liftHomeo J.e _).injective e3)
      have s5 : JoinedIn G (lift J.e (Cuts.overH J) ((J.edgePiece s).X.B.F (b.ζ s)))
          (lift J.e (Cuts.overH J) ((J.edgePiece s).X.B.F (b.ξ' s))) := by
        refine segJ _ valid _ _ _ T.1 T.2.1 fun y hy => ?_
        have Fy : (J.edgePiece s).X.B.F y ∈ E.box.area := ⟨y, frameB _ _ T.1 T.2.1 hy, rfl⟩
        have ph : (J.edgePiece s).X.B.F y ∈ half := valid.2.2 Fy
        have Fn := E.gate_near_area hJ g Fy
        have near14 : lift J.e (Cuts.overH J) ((J.edgePiece s).X.B.F y) ∈ J.e.near (-(14 * J.L)) := by
          rw [lift_near]
          exact near_mono J.e (by linarith) Fn.1
        have hi : lift J.e (Cuts.overH J) ((J.edgePiece s).X.B.F y) ∉ J.e.near (Cuts.overH J + J.L) := by
          rw [lift_near, add_sub_cancel_left]
          exact Fn.2
        have ph' : lift J.e (Cuts.overH J) ((J.edgePiece s).X.B.F y) ∈ half := dil_half (Real.exp_pos _) ph
        refine good hJ t ht (subset_closure ph') near14 (ne_pole_of J.e near14 hi) fun k => ?_
        rw [lift_lift, neg_add_cancel, lift_zero] at k
        exact sidebox_all hJ tne ht g (C t ht) E Fy k
      rw [e1]
      refine s5.trans ?_
      exact back_gated hC hJ tne ht g ρ0 deep eτ τ'm.1 τ'm.2 (frameB _ _ T.1 T.2.1 (right_mem_segment _ _ _))
    · have fl : J.flank .redraw s = none := by
        simp only [Junction.flank]
        rw [if_neg (show ¬ J.e.wallValue (J.p.wall s) ≠ 0 from g)]
      have goal := b.goal s
      unfold Junction.roomGoal at goal
      rw [fl] at goal
      have far : b.γ s 1 ∉ closure (J.e.near (Cuts.overH J)) := by
        have e : J.deep 0 = Cuts.overH J := by
          unfold Junction.deep Cuts.overH
          rw [zero_add]
        exact e ▸ goal.2
      have lv := b.level s ⟨1, right_mem_Icc.2 ts.2.le, rfl⟩
      exact back_wall hC hJ ht g (offW g) ρ0 deep goal.1 lv.1 far
  -- the arc
  have m1 := dir_mem hC hJ s
  have arc := arc_way hC hJ ht (ρ := ρ) (a := dirOf J .redraw x₀ x.D₀ s) (c := θ) ρ0 deep m1.1 m1.2 θ0.le θ1.le off
  have all := (toγ.trans back).trans arc
  refine joinedIn_push (isClosed_tfull hJ t ht) phalf (turn_mem_half J.e ?_) all
  refine ⟨_, ?_, rfl⟩
  change 0 < ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_pos ρ0 (Real.sin_pos_of_pos_of_lt_pi θ0 θ1)

end Join

end IGBlueprint.Lib.N11_4Path
