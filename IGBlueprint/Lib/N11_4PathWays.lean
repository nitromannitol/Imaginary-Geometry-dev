import IGBlueprint.Lib.N11_4PathSides

/-! # Node 11.4: the past reaches a deep point off the two flanks

Everything is in the coordinates of the past, at the base height `D₀` of the new chord.  `bridge` is the crossing
with the two curves of the sides, `ubar t` what is beyond the cut of the side `t` together with the levels near the
end.  The point `p` of the past and a point near the end are joined off `bridge` and both `ubar t`: back along the
past to the level `8 L`, and from there in a half disc about the end. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Path

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4.Choice IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2

/-! ### A half disc about the end -/

/-- The half disc about the end of `e` whose points have depth at least `d`. -/
def cap (e : End) (d : ℝ) : Set Sph := e.turn '' (pt '' {w : ℂ | 0 ≤ w.im ∧ w ≠ 0 ∧ ‖w‖ ≤ Real.exp (-d)})

theorem turn_pt_upper (e : End) {w : ℂ} (hw : 0 ≤ w.im) : e.turn (pt w) ∈ closure half := by
  have m : pt w ∈ closure half := by
    have cl : w ∈ closure {z : ℂ | 0 < z.im} := by
      rw [Complex.closure_setOf_lt_im]
      exact hw
    exact map_mem_closure OnePoint.continuous_coe cl fun z hz => ⟨z, hz, rfl⟩
  have maps : MapsTo e.turn half half := fun z hz => turn_mem_half e hz
  exact map_mem_closure (N11_4.continuous_turn e) m maps

theorem cap_joined (e : End) (d : ℝ) {a b : Sph} (ha : a ∈ cap e d) (hb : b ∈ cap e d) :
    JoinedIn (cap e d) a b := by
  set r := Real.exp (-d) with hr
  have r0 : 0 < r := Real.exp_pos _
  set S : Set ℂ := Iic (-d) ×ℂ Icc 0 Real.pi with hS
  have img : {w : ℂ | 0 ≤ w.im ∧ w ≠ 0 ∧ ‖w‖ ≤ r} = Complex.exp '' S := by
    ext w
    constructor
    · rintro ⟨im, w0, le⟩
      refine ⟨Complex.log w, ⟨?_, ?_⟩, Complex.exp_log w0⟩
      · show (Complex.log w).re ≤ -d
        rw [Complex.log_re]
        have := Real.log_le_log (norm_pos_iff.2 w0) le
        rwa [hr, Real.log_exp] at this
      · show (Complex.log w).im ∈ Icc 0 Real.pi
        rw [Complex.log_im]
        exact ⟨Complex.arg_nonneg_iff.2 im, Complex.arg_le_pi w⟩
    · rintro ⟨z, ⟨re, i0, i1⟩, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero z, ?_⟩
      · rw [Complex.exp_im]
        exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi i0 i1)
      · rw [Complex.norm_exp]
        exact Real.exp_le_exp.2 re
  have conv : Convex ℝ S := ((convex_Iic _).linear_preimage Complex.reLm).inter ((convex_Icc _ _).linear_preimage Complex.imLm)
  have ne : S.Nonempty := ⟨⟨-d, 0⟩, le_refl (-d), le_refl (0 : ℝ), Real.pi_pos.le⟩
  have pc : IsPathConnected (cap e d) := by
    unfold cap
    rw [← hr, img, image_image, image_image]
    exact (conv.isPathConnected ne).image
      ((N11_4.continuous_turn e).comp (OnePoint.continuous_coe.comp Complex.continuous_exp))
  exact pc.joinedIn a ha b hb

theorem cap_closed_half (e : End) (d : ℝ) : cap e d ⊆ closure half := by
  rintro _ ⟨_, ⟨w, ⟨hw, -, -⟩, rfl⟩, rfl⟩
  exact turn_pt_upper e hw

theorem cap_near (e : End) {d d' : ℝ} (h : d' < d) : cap e d ⊆ e.near d' := by
  rintro _ ⟨_, ⟨w, ⟨-, w0, le⟩, rfl⟩, rfl⟩
  rw [mem_near_turn e d' w0 (turn_turn_end e _)]
  have := Real.log_le_log (norm_pos_iff.2 w0) le
  rw [Real.log_exp] at this
  linarith

theorem pole_notMem_cap (e : End) (d : ℝ) : pole ∉ cap e d := by
  rintro ⟨_, ⟨w, ⟨-, w0, -⟩, rfl⟩, h⟩
  have k : pt w = e.turn pole := by rw [← h, turn_turn_end]
  cases e with
  | bottom =>
    have a : (End.bottom).turn pole = pole := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    rw [a] at k
    exact OnePoint.coe_ne_infty w k
  | top =>
    have a : (End.top).turn pole = pt 0 := by
      unfold End.turn
      rw [if_neg (by decide)]
      exact N35_3.exchange_pole
    rw [a] at k
    exact w0 (OnePoint.coe_injective k)

theorem closure_near_bot (d : ℝ) {z : Sph} (hz : z ∈ closure ((End.bottom).near d)) :
    ∃ w : ℂ, ‖w‖ ≤ Real.exp (-d) ∧ pt w = z := by
  have sub : (End.bottom).near d ⊆ pt '' Metric.closedBall 0 (Real.exp (-d)) := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact End.noConfusion ((near_pole _ _).1 hy)
    | coe w =>
      refine ⟨w, mem_closedBall_zero_iff.2 ?_, rfl⟩
      rcases eq_or_ne w 0 with rfl | w0
      · rw [norm_zero]
        exact (Real.exp_pos _).le
      · have h := (near_bot_coe d w0).1 hy
        exact ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 w0)).1 h).le
  have cl : IsClosed (pt '' Metric.closedBall (0 : ℂ) (Real.exp (-d))) :=
    ((isCompact_closedBall 0 _).image OnePoint.continuous_coe).isClosed
  obtain ⟨w, hw, e⟩ := closure_minimal sub cl hz
  exact ⟨w, mem_closedBall_zero_iff.1 hw, e⟩

theorem mem_cap (e : End) {d : ℝ} {z : Sph} (hz : z ∈ closure half) (h : z ∈ closure (e.near d))
    (h0 : z ≠ e.turn (pt 0)) : z ∈ cap e d := by
  have maps : MapsTo e.turn (e.near d) ((End.bottom).near d) := fun y hy => by
    rw [near_eq_turn] at hy
    exact hy
  obtain ⟨w, le, hw⟩ := closure_near_bot d (map_mem_closure (N11_4.continuous_turn e) h maps)
  have w0 : w ≠ 0 := by
    intro k
    apply h0
    rw [← turn_turn_end e z, ← hw, k]
  have im : 0 ≤ w.im := by
    rcases turn_mem_upper e (closure_half_subset_upper hz) with ⟨u, hu, hu'⟩ | hu
    · rw [← hw] at hu'
      rwa [← OnePoint.coe_injective hu']
    · rw [← hw] at hu
      exact absurd hu (OnePoint.coe_ne_infty w)
  exact ⟨_, ⟨w, ⟨im, w0, le⟩, rfl⟩, by rw [hw, turn_turn_end]⟩

theorem cap_closure (e : End) (d : ℝ) : cap e d ⊆ closure (e.near d) := by
  rintro _ ⟨_, ⟨w, ⟨-, -, le⟩, rfl⟩, rfl⟩
  have r0 : Real.exp (-d) ≠ 0 := (Real.exp_pos _).ne'
  have cl : w ∈ closure (Metric.ball (0 : ℂ) (Real.exp (-d))) := by
    rw [closure_ball _ r0]
    exact mem_closedBall_zero_iff.2 le
  have maps : MapsTo (fun u : ℂ => e.turn (pt u)) (Metric.ball 0 (Real.exp (-d))) (e.near d) := by
    intro u hu
    rw [near_eq_turn]
    show e.turn (e.turn (pt u)) ∈ (End.bottom).near d
    rw [turn_turn_end]
    rcases eq_or_ne u 0 with rfl | u0
    · exact (near_zero .bottom d).2 rfl
    · rw [near_bot_coe d u0]
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 u0)).2 (mem_ball_zero_iff.1 hu)
  exact map_mem_closure (f := fun u : ℂ => e.turn (pt u)) ((N11_4.continuous_turn e).comp OnePoint.continuous_coe) cl maps

theorem lift_closure (e : End) (h d : ℝ) {w : Sph} (hw : w ∈ closure (e.near (d - h))) :
    lift e h w ∈ closure (e.near d) :=
  map_mem_closure (continuous_lift e h) hw fun _ hy => (lift_near e h d _).2 hy

/-! ### The crossing with the curves of the sides, and what is beyond the cuts -/

section Past

variable (J : Junction) (x : MidChord)

/-- The levels near the end, and the closed half plane beyond them. -/
def zed : Set Sph := zone J.e (-(14 * J.L))

/-- What is beyond the cut of the side `t`, together with `zed`. -/
def ubar (C : ∀ t, Gated J t → Cuts J t) (t : Side) : Set Sph :=
  zed J ∪ ⋃ h : Gated J t, lift J.e (Cuts.overH J) '' ((C t h).b.run '' Icc (C t h).σ 1)

def baseCross : Set Sph := lift J.e ((J.a : ℝ) * J.L) '' (x.cross J .redraw).trace

def barm (b : Bridge J .redraw x) (s : Side) : Set Sph := lift J.e (-x.D₀) '' b.arm s

variable {J x}

theorem flank_some {s : Side} {P : Piece} (h : J.flank .redraw s = some P) : Gated J s ∧ P = J.edgePiece s := by
  by_cases g : Gated J s
  · rw [flank_gated g] at h
    exact ⟨g, (Option.some.inj h).symm⟩
  · simp only [Junction.flank] at h
    rw [if_neg (show ¬ J.e.wallValue (J.p.wall s) ≠ 0 from g)] at h
    exact absurd h (by simp)

theorem barm_cases (b : Bridge J .redraw x) (s : Side) {z : Sph} (h : z ∈ barm J x b s) :
    z ∈ lift J.e ((J.a : ℝ) * J.L) '' ((J.A.mid J.i).B.F '' segment ℝ b.ξ (b.η s)) ∨
      z ∈ b.γ s '' Icc (b.t₀ s) 1 ∨
      (Gated J s ∧ z ∈ lift J.e (Cuts.overH J) '' ((J.edgePiece s).X.B.F '' segment ℝ (b.ζ s) (b.ξ' s))) := by
  obtain ⟨y, hy, rfl⟩ := h
  unfold Bridge.arm at hy
  rcases hy with (hy | hy) | hy
  · refine Or.inl ?_
    have k : lift J.e (-x.D₀) '' (up J .redraw x '' ((J.box .redraw).X.B.F '' segment ℝ b.ξ (b.η s)))
        = lift J.e ((J.a : ℝ) * J.L) '' ((J.A.mid J.i).B.F '' segment ℝ b.ξ (b.η s)) := by
      change lift J.e (-x.D₀) '' (lift J.e (x.D₀ + (J.a : ℝ) * J.L) '' _) = _
      rw [image_lift_lift, neg_add_cancel_left]
      rfl
    rw [← k]
    exact mem_image_of_mem _ hy
  · refine Or.inr (Or.inl ?_)
    change y ∈ lift J.e x.D₀ '' (b.γ s '' Icc (b.t₀ s) 1) at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rwa [lift_lift, neg_add_cancel, lift_zero]
  · obtain ⟨P, hP, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨g, rfl⟩ := flank_some (Option.mem_def.1 hP)
    refine Or.inr (Or.inr ⟨g, ?_⟩)
    change y ∈ lift J.e (x.D₀ + Cuts.overH J) '' _ at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [lift_lift, neg_add_cancel_left]
    exact mem_image_of_mem _ hw

/-- A segment between two points of the start of the room stays at the front of the box. -/
theorem room_segment {u v : ℂ} (hu : u ∈ roomStart) (hv : v ∈ roomStart) :
    segment ℝ u v ⊆ {z | z ∈ EndBox.frame ∧ 1 / 2 ≤ z.re ∧ |z.im| ≤ 2} := by
  have box : ∀ w ∈ roomStart, w ∈ (Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Icc (-2 : ℝ) 2) := fun w hw =>
    ⟨⟨hw.1.le, hw.2.1.le⟩, abs_le.1 hw.2.2⟩
  have c : Convex ℝ (Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Icc (-2 : ℝ) 2) := ((convex_Icc _ _).linear_preimage Complex.reLm).inter ((convex_Icc _ _).linear_preimage Complex.imLm)
  intro z hz
  obtain ⟨⟨a, b⟩, d⟩ := c.segment_subset (box u hu) (box v hv) hz
  have im : |z.im| ≤ 2 := abs_le.2 d
  exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, a, im⟩

theorem far_split (C : ∀ t, Gated J t → Cuts J t) (hJ : J.OK) (t : Side) (h : Gated J t) {z : Sph}
    (hz : z ∈ J.e.near (-(14 * J.L)))
    (m : z ∈ lift J.e (Cuts.overH J) '' ((C t h).b.run '' Icc (C t h).σ 1)) :
    z ∈ lift J.e (Cuts.overH J) '' (C t h).arm := by
  obtain ⟨w, ⟨s, hs, rfl⟩, rfl⟩ := m
  rcases le_total s (C t h).s₁ with le | le
  · exact mem_image_of_mem _ ⟨s, ⟨hs.1, le⟩, rfl⟩
  · have far := (C t h).new.far s ⟨le, hs.2⟩
    rw [lift_near] at hz
    have o1 : Cuts.overH J ≤ J.L := by
      have : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
      unfold Cuts.overH
      nlinarith [hJ.pos]
    exact absurd (near_mono J.e (by linarith) hz) far

theorem isClosed_ubar (C : ∀ t, Gated J t → Cuts J t) (t : Side) : IsClosed (ubar J C t) := by
  refine (isClosed_zone _ _).union (isClosed_iUnion_of_finite fun h => ?_)
  have σ0 : 0 ≤ (C t h).σ := ((C t h).new.τpos.trans (C t h).new.τσ).le
  have cont : ContinuousOn (C t h).b.run (Icc (C t h).σ 1) :=
    (run_cont' _).mono (Icc_subset_Icc σ0 le_rfl)
  exact ((isCompact_Icc.image_of_continuousOn cont).image (continuous_lift _ _)).isClosed

theorem isClosed_barm (hJ : J.OK) (b : Bridge J .redraw x) (s : Side) : IsClosed (barm J x b s) := by
  refine (IsCompact.image ?_ (continuous_lift _ _)).isClosed
  have seg : ∀ (B : EndBox), B.valid → ∀ u v : ℂ, u ∈ roomStart → v ∈ roomStart →
      IsCompact (B.F '' segment ℝ u v) := by
    intro B hB u v hu hv
    have c : IsCompact (segment ℝ u v) := by
      rw [segment_eq_image']
      exact isCompact_Icc.image (by fun_prop)
    exact c.image_of_continuousOn (hB.1.mono fun z hz => (room_segment hu hv hz).1)
  have mid : (J.box .redraw).X.B.valid := (hJ.valid.1 J.i).1
  unfold Bridge.arm
  refine ((IsCompact.image ?_ ?_).union ?_).union ?_
  · exact seg _ mid _ _ b.start (b.face s).1
  · exact continuous_lift J.e (x.D₀ + (J.a : ℝ) * J.L)
  · have t := b.time s
    exact (isCompact_Icc.image_of_continuousOn ((b.cont s).mono (Icc_subset_Icc t.1.le le_rfl))).image
      (continuous_lift J.e x.D₀)
  · by_cases g : Gated J s
    · have fl := flank_gated g
      have e : (⋃ P ∈ J.flank .redraw s, dilation (Real.exp (J.e.sign * (x.D₀ + P.off))) ''
          (P.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s)))
          = lift J.e (x.D₀ + (J.edgePiece s).off) ''
            ((J.edgePiece s).X.B.F '' segment ℝ (b.ζ s) (b.ξ' s)) := by
        rw [fl]
        ext z
        simp [lift]
      rw [e]
      have T := b.tie s _ fl
      exact (seg _ (flank_facts hJ fl).2.1 _ _ T.1 T.2.1).image (continuous_lift _ _)
    · have fl : J.flank .redraw s = none := by
        simp only [Junction.flank]
        rw [if_neg (show ¬ J.e.wallValue (J.p.wall s) ≠ 0 from g)]
      rw [fl]
      simp

/-- **The past reaches a deep point off the crossing, the curves of the sides and what is beyond the cuts.** -/
theorem join_past (hJ : J.OK) (b : Bridge J .redraw x) (C : ∀ t, Gated J t → Cuts J t)
    (hK : (J.midK J.i).Nonempty) (hP : x.P.trace ⊆ closure half) (hs : x.P.Simple)
    (front : (J.box .redraw).F.front (x.past J .redraw)) {u0 : ℝ} (hu : u0 ∈ Ico (0 : ℝ) 1) {q : Sph}
    (p0half : up J .redraw x (((J.box .redraw).F.box.toV (x.past J .redraw)).run u0) ∈ half)
    (p0deep : ∀ v ∈ Icc u0 1, up J .redraw x (((J.box .redraw).F.box.toV (x.past J .redraw)).run v)
      ∉ closure (J.e.near (x.D₀ + 7 * J.L)))
    (qhalf : q ∈ half) (qdeep : q ∈ J.e.near (12 * J.L)) :
    JoinedIn (halfᶜ ∪ (baseCross J x ∪ (⋃ s, barm J x b s) ∪ (⋃ t, ubar J C t)))ᶜ
      (lift J.e ((J.a : ℝ) * J.L) (((J.box .redraw).F.box.toV (x.past J .redraw)).run u0)) q := by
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
  have ovo : Cuts.overH J ≤ o + J.L := by linarith
  have shiftk : ∀ p w, lift J.e o p = lift J.e (Cuts.overH J) w → w = lift J.e (shift J) p := by
    intro p w h
    have : lift J.e (-(Cuts.overH J)) (lift J.e o p) = w := by
      rw [h, lift_lift, neg_add_cancel, lift_zero]
    rw [← this, lift_lift]
    congr 1
    unfold shift
    rw [ho]
    ring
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
  change (J.box .redraw).F.box.exterior V at ext
  rw [hout] at follows
  rw [hbox] at ext
  change (J.A.mid J.i).broad.follows V.rev at follows
  change B.exterior V at ext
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
  -- the pieces of the past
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
  -- the depth of the point of the past, in the coordinates of the box
  have u0I : u0 ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have upl : ∀ p, up J .redraw x p = lift J.e (x.D₀ + o) p := fun _ => rfl
  have deep0 : ∀ v ∈ Icc u0 1, V.run v ∉ closure (J.e.near (7 * J.L - o)) := by
    intro v hv h
    refine p0deep v hv ?_
    rw [upl]
    refine lift_closure J.e _ _ ?_
    have e : x.D₀ + 7 * J.L - (x.D₀ + o) = 7 * J.L - o := by ring
    rwa [e]
  -- a point of the past at the level `8 L`
  obtain ⟨t, ht, lv, -⟩ := th.ends.2.2.2 V.rev follows
  have w8 : V.rev.run t ∈ extendedLevel J.e (8 * J.L) := lv
  have revV : V.rev.trace = V.trace := N10_7Fin.rev_trace V
  have w8V : V.rev.run t ∈ V.trace := revV ▸ ⟨t, ht, rfl⟩
  obtain ⟨u', hu', e'⟩ := w8V
  have c87 : closure (J.e.near (8 * J.L)) ⊆ closure (J.e.near (7 * J.L - o)) :=
    closure_mono (near_mono J.e (by linarith))
  have w8' : V.run u' ∈ closure (J.e.near (8 * J.L)) := by
    rw [e']
    have : V.rev.run t ∈ closure half := zh (Vsub (e' ▸ ⟨u', hu', rfl⟩))
    obtain ⟨c, c0, hc, lc⟩ := turn_level J.e _ w8
    refine cap_closure J.e _ ⟨_, ⟨c, ⟨?_, c0, ?_⟩, rfl⟩, by rw [← hc, turn_turn_end]⟩
    · rcases turn_mem_upper J.e (closure_half_subset_upper this) with ⟨v, hv, hv'⟩ | hv
      · rw [hc] at hv'
        rwa [← OnePoint.coe_injective hv']
      · rw [hc] at hv
        exact absurd hv (OnePoint.coe_ne_infty c)
    · exact ((Real.log_le_iff_le_exp (norm_pos_iff.2 c0)).1 lc.le)
  have u'0 : u' < u0 := by
    by_contra h
    exact deep0 u' ⟨not_lt.1 h, hu'.2⟩ (c87 w8')
  have Vc : ContinuousOn V.run (Icc 0 1) := run_cont' V
  -- the last time at that level
  set S := Icc 0 u0 ∩ V.run ⁻¹' closure (J.e.near (8 * J.L)) with hS
  have Sc : IsCompact S := by
    have : IsClosed S := (Vc.mono (Icc_subset_Icc le_rfl u0I.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_closure
    exact isCompact_Icc.of_isClosed_subset this inter_subset_left
  have Sn : S.Nonempty := ⟨u', ⟨hu'.1, u'0.le⟩, w8'⟩
  obtain ⟨v, ⟨vI, vcl⟩, vmax⟩ := Sc.exists_isGreatest Sn
  have vlt : v < u0 := by
    refine lt_of_le_of_ne vI.2 fun h => ?_
    exact deep0 u0 ⟨le_rfl, u0I.2⟩ (c87 (h ▸ vcl))
  have sub : Icc v u0 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc vI.1 u0I.2
  have shallow : ∀ u ∈ Icc v u0, V.run u ∉ J.e.near (8 * J.L) := by
    intro u hu h
    rcases hu.1.eq_or_lt with e | lt
    · have ev : ∀ᶠ y in 𝓝[Icc 0 1] v, V.run y ∈ J.e.near (8 * J.L) :=
        (Vc v (sub (left_mem_Icc.2 vlt.le))).eventually_mem ((isOpen_near _ _).mem_nhds (e ▸ h))
      have : (𝓝[Ioo v u0] v).NeBot := left_nhdsWithin_Ioo_neBot vlt
      have mono : 𝓝[Ioo v u0] v ≤ 𝓝[Icc 0 1] v :=
        nhdsWithin_mono _ fun y hy => sub ⟨hy.1.le, hy.2.le⟩
      obtain ⟨y, hy, hyI⟩ := ((ev.filter_mono mono).and self_mem_nhdsWithin).exists
      have := vmax (show y ∈ S from ⟨⟨vI.1.trans hyI.1.le, hyI.2.le⟩, subset_closure hy⟩)
      exact absurd this (not_le.2 hyI.1)
    · have := vmax (show u ∈ S from ⟨⟨(sub hu).1, hu.2⟩, subset_closure h⟩)
      exact absurd this (not_le.2 lt)
  -- what is deep near the end of `near (-14 L)` and beyond a cut lies on an arm
  have arm_case : ∀ (p w : Sph), p ∈ V.trace → lift J.e o p = w → w ∈ J.e.near (-(14 * J.L)) →
      ∀ (t : Side) (h : Gated J t), w ∈ lift J.e (Cuts.overH J) '' ((C t h).b.run '' Icc (C t h).σ 1) → False := by
    intro p w pV e near t h m
    obtain ⟨y, hy, ey⟩ := far_split C hJ t h near m
    have yp := shiftk p y (e.trans ey.symm)
    obtain ⟨n, hn, pn⟩ := N11_4F.mem_patch th.ends.1 follows (revV.symm ▸ pV)
    exact tube_arm hJ h (C t h) hK hn pn (zh (Vsub pV)) (yp ▸ hy)
  set A := baseCross J x ∪ (⋃ s, barm J x b s) ∪ (⋃ t, ubar J C t) with hAd
  have Acl : IsClosed A := by
    refine (IsClosed.union ?_ (isClosed_iUnion_of_finite fun s => isClosed_barm hJ b s)).union
      (isClosed_iUnion_of_finite fun t => isClosed_ubar C t)
    have : IsCompact (x.cross J .redraw).trace := isCompact_trace _
    exact (this.image (continuous_lift _ _)).isClosed
  -- the past misses `A`
  have past_free : ∀ u ∈ Icc v u0, lift J.e o (V.run u) ∈ closure half \ (A ∪ {pole}) := by
    intro u huv
    have uI := sub huv
    have u1 : u < 1 := lt_of_le_of_lt huv.2 hu.2
    set p := V.run u with hp
    have pV : p ∈ V.trace := Vmem u uI
    have pc : p ∈ closure half := zh (Vsub pV)
    obtain ⟨n, hn, pn⟩ := N11_4F.mem_patch th.ends.1 follows (revV.symm ▸ pV)
    have bank : p ∈ J.e.near (-(4 * J.L)) := th.banks n hn ⟨pn, pc⟩
    have near14 : lift J.e o p ∈ J.e.near (-(14 * J.L)) := by
      rw [lift_near]
      exact near_mono J.e (by linarith) bank
    refine ⟨?_, ?_⟩
    · exact map_mem_closure (continuous_lift _ _) pc fun w hw => dil_half (Real.exp_pos _) hw
    rintro (((h | h) | h) | h)
    · -- the crossing
      obtain ⟨w, hw, e⟩ := h
      have wp : w = p := (liftHomeo J.e o).injective e
      rw [wp, Xtr] at hw
      obtain ⟨s, hs, es⟩ := hw
      rw [Vtr] at pV
      obtain ⟨s', hs', es'⟩ := pV
      have inj : InjOn z.run (Icc 0 1) := zs
      have ss : s = s' := inj ⟨σT.1.trans hs.1, hs.2.trans cut.T_mem.2⟩ ⟨hs'.1, hs'.2.trans σT.2⟩
        (es.trans es'.symm)
      have sσ : s = σ := le_antisymm (ss ▸ hs'.2) hs.1
      have pf : V.run u = V.run 1 := by
        have f : V.finish = V.run 1 := rfl
        rw [← hp, ← es, sσ, ← Vfin, f]
      have σ0 : 0 < σ := by
        rcases σT.1.eq_or_lt with h | h
        swap
        · exact h
        have one : ∀ y ∈ V.trace, y = z.run 0 := by
          intro y hy
          rw [Vtr, ← h, Icc_self, image_singleton] at hy
          exact hy
        have a : V.run u' = V.run u0 := (one _ (Vmem u' hu')).trans (one _ (Vmem u0 u0I)).symm
        exact absurd (c87 w8') (a ▸ deep0 u0 ⟨le_rfl, u0I.2⟩)
      have Vs : V.Simple := by
        have e : V = z.part 0 σ := by rw [Vseg]; rfl
        rw [e]
        exact N4_5B.simple_part zs le_rfl σ0 σT.2
      have inj' : InjOn V.run (Icc 0 1) := Vs
      exact u1.ne (inj' uI (right_mem_Icc.2 zero_le_one) pf)
    · -- the curves of the sides
      obtain ⟨s, h⟩ := mem_iUnion.1 h
      rcases barm_cases b s h with h | h | ⟨g, h⟩
      · obtain ⟨w, ⟨c, hc, ec⟩, e⟩ := h
        have wp : w = p := (liftHomeo J.e o).injective e
        have S := room_segment b.start (b.face s).1 hc
        refine Set.disjoint_left.1 ext.2 pV ⟨c, ⟨S.1, S.2.1, S.2.2⟩, ec.trans wp⟩
      · refine Set.disjoint_left.1 (b.block s) h (Or.inl (Or.inl ?_))
        refine Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨n, hn, subset_closure ?_⟩)))
        exact mem_image_of_mem _ pn
      · obtain ⟨w, ⟨c, hc, ec⟩, e⟩ := h
        have wp := shiftk p w e.symm
        have T := b.tie s _ (flank_gated g)
        have S := room_segment T.1 T.2.1 hc
        refine tube_box hJ g hn pn ?_
        rw [← wp]
        exact ⟨c, S.1, ec⟩
    · -- beyond the cuts
      obtain ⟨t, h⟩ := mem_iUnion.1 h
      rcases h with h | h
      · exact h.1 near14
      · obtain ⟨g, m⟩ := mem_iUnion.1 h
        exact arm_case p _ pV rfl near14 t g m
    · have pz : p = pole := by
        have : lift J.e o p = lift J.e o pole := h
        exact (liftHomeo J.e o).injective this
      cases hb : J.e with
      | bottom =>
        rw [pz, hb] at bank
        exact End.noConfusion ((near_pole _ _).1 bank)
      | top =>
        refine shallow u huv ?_
        rw [← hp, pz, hb]
        exact (near_pole _ _).2 rfl
  -- the half disc about the end misses `A`
  have cap_free : ∀ w ∈ cap J.e (8 * J.L + o), w ∈ closure half \ (A ∪ {pole}) := by
    intro w hw
    have cl : w ∈ closure (J.e.near (8 * J.L + o)) := cap_closure _ _ hw
    have deep : ∀ d, d < 8 * J.L + o → w ∈ J.e.near d := fun d h => cap_near J.e h hw
    have near14 : w ∈ J.e.near (-(14 * J.L)) := deep _ (by linarith)
    have box : ∀ y ∈ B.area, w ≠ lift J.e o y := by
      intro y hy e
      have := deep (J.L + o) (by linarith)
      rw [e, lift_near, add_sub_cancel_right] at this
      exact mid_area_depth hJ hy this
    have flank : ∀ t (g : Gated J t), ∀ y ∈ (J.edgePiece t).X.B.area, w ≠ lift J.e (Cuts.overH J) y := by
      intro t g y hy e
      have := deep (J.L + Cuts.overH J) (by linarith)
      rw [e, lift_near, add_sub_cancel_right] at this
      exact ((C t g).gate_near_area hJ g hy).2 this
    refine ⟨cap_closed_half _ _ hw, ?_⟩
    rintro (((h | h) | h) | h)
    · obtain ⟨y, hy, e⟩ := h
      have yA : y ∈ B.area := by
        obtain ⟨c, hc, ec⟩ := (hbox ▸ crosses.2.2.2 : (x.cross J .redraw).trace ⊆ B.F '' _) hy
        exact ⟨c, hc.1.1, ec⟩
      exact box y yA e.symm
    · obtain ⟨s, h⟩ := mem_iUnion.1 h
      rcases barm_cases b s h with h | h | ⟨g, h⟩
      · obtain ⟨y, ⟨c, hc, ec⟩, e⟩ := h
        exact box y ⟨c, (room_segment b.start (b.face s).1 hc).1, ec⟩ e.symm
      · refine (b.level s h).2 ?_
        exact closure_mono (near_mono J.e (by linarith)) cl
      · obtain ⟨y, ⟨c, hc, ec⟩, e⟩ := h
        have T := b.tie s _ (flank_gated g)
        exact flank s g y ⟨c, (room_segment T.1 T.2.1 hc).1, ec⟩ e.symm
    · obtain ⟨t, h⟩ := mem_iUnion.1 h
      rcases h with h | h
      · exact h.1 near14
      · obtain ⟨g, m⟩ := mem_iUnion.1 h
        obtain ⟨y, hy, ey⟩ := far_split C hJ t g near14 m
        have := deep (5 * J.L + Cuts.overH J) (by linarith)
        rw [← ey, lift_near, add_sub_cancel_right] at this
        exact (C t g).arm_shallow hJ hy (subset_closure this)
    · exact pole_notMem_cap _ _ (h ▸ hw)
  -- the two ways
  have phalf : lift J.e o (V.run u0) ∈ half := by
    have : lift J.e (-x.D₀) (up J .redraw x (V.run u0)) = lift J.e o (V.run u0) := by
      rw [upl, lift_lift, neg_add_cancel_left]
    rw [← this]
    exact dil_half (Real.exp_pos _) p0half
  have path : IsPathConnected ((fun u => lift J.e o (V.run u)) '' Icc v u0) :=
    ((convex_Icc v u0).isPathConnected (nonempty_Icc.2 vlt.le)).image'
      ((continuous_lift _ _).comp_continuousOn (Vc.mono sub))
  have first : JoinedIn (closure half \ (A ∪ {pole})) (lift J.e o (V.run u0)) (lift J.e o (V.run v)) := by
    refine (path.joinedIn _ ⟨u0, right_mem_Icc.2 vlt.le, rfl⟩ _ ⟨v, left_mem_Icc.2 vlt.le, rfl⟩).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact past_free u hu
  have vcap : lift J.e o (V.run v) ∈ cap J.e (8 * J.L + o) := by
    have h := (past_free v (left_mem_Icc.2 vlt.le)).1
    have cl : lift J.e o (V.run v) ∈ closure (J.e.near (8 * J.L + o)) := by
      refine lift_closure J.e _ _ ?_
      rwa [add_sub_cancel_right]
    refine mem_cap J.e h cl fun k => ?_
    have : lift J.e o (V.run v) ∈ J.e.near (8 * J.L + o) := k ▸ end_near J.e _
    rw [lift_near, add_sub_cancel_right] at this
    exact shallow v (left_mem_Icc.2 vlt.le) this
  have qcap : q ∈ cap J.e (8 * J.L + o) := by
    have cl : q ∈ closure (J.e.near (8 * J.L + o)) :=
      subset_closure (near_mono J.e (by linarith) qdeep)
    refine mem_cap J.e (subset_closure qhalf) cl fun k => ?_
    have : J.e.turn q = pt 0 := by rw [k, turn_turn_end]
    have h := turn_mem_half J.e qhalf
    rw [this] at h
    exact zero_notMem_half h
  have second : JoinedIn (closure half \ (A ∪ {pole})) (lift J.e o (V.run v)) q :=
    (cap_joined J.e _ vcap qcap).mono cap_free
  exact joinedIn_push Acl phalf qhalf (first.trans second)

end Past

end IGBlueprint.Lib.N11_4Path
