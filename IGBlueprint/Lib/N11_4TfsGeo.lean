import IGBlueprint.Lib.N11_4TfsOrd
import IGBlueprint.Lib.N11_4TfaClk
import IGBlueprint.Lib.N11_4TfaWrd
import IGBlueprint.Lib.N11_4TffSit

/-! # Node 11.4, the two sides of a chord: from the chord to the picture in the plane

`Th e h`: the coordinates of the shields, read towards the end. `cs`: the two flanks there. `pln`: a chord between two flanks is a picture `Pln`.
The flank on the side `s` of the end lies on the other side of the chord, which arrives there (`depart_opp`). -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Rdn (pth pth_cont pth_inj pth_half zm zm_cont zm_inj outward_zoom)
open IGBlueprint.Lib.N11_4Tfa (keyArcs lev up rad turn_turn mem_lev mem_level endPt farPt run_seg Flk ReadsW)

local notation "I" => unitInterval

/-! ## The coordinates -/

/-- The coordinates at the height `h`, read towards the end. -/
def Th (e : End) (h : ℝ) : SphereMap := e.turn ∘ zm e h

theorem mob_turn (e : End) : N16_1Fin.Mob e.turn := by
  cases e
  · refine ⟨continuous_id, Function.bijective_id, bijOn_id _, fun z _ => ?_⟩
    change DifferentiableAt ℂ (fun w : ℂ => w) z
    exact differentiableAt_id
  · exact N16_1Fin.mob_exchange

theorem mob_th (e : End) (h : ℝ) : N16_1Fin.Mob (Th e h) := (mob_turn e).comp (N16_1Fin.mob_dilation (Real.exp_pos _))

theorem th_inj (e : End) (h : ℝ) : Function.Injective (Th e h) := (mob_th e h).bij.injective

theorem th_end (e : End) (h : ℝ) : Th e h (e.turn (pt 0)) = pt 0 := by
  have : zm e h (e.turn (pt 0)) = e.turn (pt 0) := by
    cases e
    · exact congrArg pt (mul_zero _)
    · have e1 : End.top.turn (pt 0) = pole := N17_2Ends.exchange_pt_zero
      rw [e1]; rfl
  show e.turn (zm e h _) = _
  rw [this, turn_turn]

theorem th_far (e : End) (h : ℝ) : Th e h (e.turn pole) = pole := by
  have : zm e h (e.turn pole) = e.turn pole := by
    cases e
    · rfl
    · have e1 : End.top.turn pole = pt 0 := ex_pole
      rw [e1]; exact congrArg pt (mul_zero _)
  show e.turn (zm e h _) = _
  rw [this, turn_turn]

/-- `Th` undoes `up`. -/
theorem th_up (J : Junction) (D : ℝ) (q : Sph) : Th J.e (J.deep D) (up J D q) = J.e.turn q :=
  congrArg J.e.turn (N11_4Rdn.zm_dil J.e (J.deep D) q)

theorem up_th (J : Junction) (D : ℝ) (p : Sph) : up J D (J.e.turn (Th J.e (J.deep D) p)) = p :=
  th_inj J.e (J.deep D) (by rw [th_up, turn_turn])

/-- The time on the path which runs outward from the end. -/
def par (e : End) (t : ℝ) : ℝ := if e = .bottom then t else 1 - t

theorem par_mem (e : End) {t : ℝ} (h : t ∈ I) : par e t ∈ I := by
  cases e
  · exact h
  · exact N11_4Rdn.flip_mem h

theorem par_par (e : End) (t : ℝ) : par e (par e t) = t := by
  cases e
  · rfl
  · show 1 - (1 - t) = t; ring

/-- A flank, read towards the end. -/
def fl (J : Junction) (h : ℝ) (c : Curve) (t : ℝ) : Sph := J.e.turn (pth J.e h c.run t)

variable {J : Junction} {h : ℝ} {c : Curve}

theorem fl_eq (t : ℝ) : fl J h c t = Th J.e h (c.run (par J.e t)) := rfl

theorem fl_image : fl J h c '' Icc 0 1 = Th J.e h '' c.trace := by
  ext p; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨par J.e t, par_mem _ ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨par J.e t, par_mem _ ht, by rw [fl_eq, par_par]⟩

theorem fl_cont : ContinuousOn (fl J h c) (Icc 0 1) :=
  (mob_turn J.e).cont.comp_continuousOn (pth_cont J.e h (run_cont c))

theorem fl_inj (hc : c.Simple) : InjOn (fl J h c) (Icc 0 1) := fun _ hs _ ht e =>
  pth_inj J.e h hc hs ht (N11_4Tfa.turn_inj J.e e)

theorem fl_zero (hc : halfChord c) : fl J h c 0 = pt 0 := by
  have h1 : c.run (par J.e 0) = J.e.turn (pt 0) := by
    cases J.e
    · exact hc.1
    · show c.run (1 - 0) = exchange (pt 0); rw [sub_zero, ex_zero]; exact hc.2.1
  rw [fl_eq, h1, th_end]

theorem fl_one (hc : halfChord c) : fl J h c 1 = pole := by
  have h1 : c.run (par J.e 1) = J.e.turn pole := by
    cases J.e
    · exact hc.2.1
    · show c.run (1 - 1) = exchange pole; rw [sub_self, ex_pole]; exact hc.1
  rw [fl_eq, h1, th_far]

theorem fl_cl (hc : halfChord c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : fl J h c t ∈ closure half :=
  (mob_turn J.e).closed (pth_half J.e h hc t ht)

/-- **The near flank on the clock of the flank.** -/
theorem near_time (hc : halfChord c) (hs : c.Simple) (hf : (J.nearArc h c).finish ∈ extendedLevel J.e (-(20 * J.L)))
    (hn : ∀ u ∈ Ico (0 : ℝ) 1, (J.nearArc h c).run u ∈ lev J 20) :
    ∃ u ∈ Ioo (0 : ℝ) 1, (∀ p, p ∈ (J.nearArc h c).trace ↔ J.e.turn p ∈ fl J h c '' Icc 0 u) ∧ J.e.turn (J.nearArc h c).finish = fl J h c u ∧
      ‖value (fl J h c u)‖ = Real.exp (20 * J.L) ∧ ∀ t ∈ Ico 0 u, fl J h c t ∈ Dsk (Real.exp (20 * J.L)) := by
  have hF : ContinuousOn (pth J.e h c.run) I := pth_cont J.e h (run_cont c)
  have hi : InjOn (pth J.e h c.run) I := pth_inj J.e h hs
  obtain ⟨u, hu, -, -, e⟩ := seg_through hF I0 I1 (N14_1.isClosed_atLevel _)
  rw [← outward_zoom] at e
  have e : J.nearArc h c = seg (pth J.e h c.run) 0 u := by
    have : (0 : ℝ) + (1 - 0) * u = u := by ring
    rw [this] at e; exact e
  have hfin : (J.nearArc h c).finish = pth J.e h c.run u := by rw [e]; exact (seg_ends hF I0 hu).2
  have h1 : pth J.e h c.run u ≠ farPt J ∧ rad J (pth J.e h c.run u) = Real.exp (20 * J.L) := (mem_level J).1 (hfin ▸ hf)
  have u0 : 0 < u := hu.1.lt_of_ne fun k => by
    have h2 := h1.2
    rw [← k] at h2
    have h3 : ‖value (fl J h c 0)‖ = Real.exp (20 * J.L) := h2
    rw [fl_zero hc] at h3
    exact (Real.exp_pos (20 * J.L)).ne (h3 ▸ norm_zero.symm)
  have u1 : u < 1 := hu.2.lt_of_ne fun k => h1.1 ((N11_4Tfa.turn_pole_iff J).1 (by
    have h2 := fl_one (J := J) (h := h) hc
    rw [← k] at h2; exact h2))
  refine ⟨u, ⟨u0, u1⟩, fun p => ?_, congrArg J.e.turn hfin, h1.2, fun t ht => ?_⟩
  · rw [e, N11_4Rdn.seg_mem hF I0 hu u0.le]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, h2⟩; exact ⟨t, ht, N11_4Tfa.turn_inj J.e h2⟩
  · obtain ⟨θ, g1, g2, g3, -, g5, g6⟩ := run_seg hF hi le_rfl u0 u1.le
    obtain ⟨y, hy, ey⟩ := g3 ⟨ht.1, ht.2.le⟩
    have y1 : y < 1 := hy.2.lt_of_ne fun k => ht.2.ne (by rw [← ey, k, g5])
    have h2 := hn y ⟨hy.1, y1⟩
    rw [e, g6 y hy, ey] at h2
    obtain ⟨h3, h4⟩ := (mem_lev J).1 h2
    show J.e.turn (pth J.e h c.run t) ∈ _
    rw [N11_4Tfa.turn_pt J h3]
    exact mem_dsk.2 h4

/-! ## The chord -/

variable {J₀ J₁ : Junction} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : MidChord}

/-- **The path misses the level `21L` of the shields of the other end.** -/
theorem path_deep (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {q : Sph} (hq : q ∈ x.P.trace)
    (hh : q ∈ closure half) : q ∉ J₁.e.near (J₁.deep x.D₁ - 21 * J₁.L) := by
  intro k
  have hs := E.scale
  have hd : Continuous (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw)))) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have h1 : dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))) q ∈ (x.past J₀ .redraw).trace := by
    show _ ∈ (x.P.map (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))))).trace
    rw [N30_2Trace.trace_map _ hd]
    exact ⟨q, hq, rfl⟩
  have h2 := N11_4Tff.front_level (κ := .redraw) E.ok₀ (show True from True.intro) ok.front h1 (N11_4Tff.dil_cl (Real.exp_pos _) hh)
  rw [N11_4F.near_dil] at h2
  refine N11_4Tff.ends_apart E.other ?_ h2 k
  have h3 := ok.apart
  have hpos := E.ok₀.pos
  have h4 : x.height₁ J₁ .redraw ≤ J₁.deep x.D₁ := by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ E.ok₁.pos.le)
    exact_mod_cast le_max_left J₁.a J₁.b
  rw [← hs]
  linarith

/-- The two flanks, read towards the end. -/
def cs (J : Junction) (x : MidChord) (s : Side) : ℝ → Sph := fl J (J.deep x.D₁) (x.c (departSide J.e s))

/-- The chart of the domain of the chord, read towards the end from the goal. -/
def ph (J : Junction) (x : MidChord) : SphereMap := Th J.e (J.deep x.D₁) ∘ (x.d.f ∘ exchange)

/-- The domain of the chord there. -/
def Um (J : Junction) (x : MidChord) : Set Sph := Th J.e (J.deep x.D₁) '' x.d.region

theorem depart_opp (E : MidChord.Ends J₀ J₁) (s : Side) : departSide J₀.e s = departSide J₁.e s.opp := by
  have h := E.other
  cases h0 : J₀.e <;> cases h1 : J₁.e <;> cases s <;> first | rfl | exact absurd (h0.trans h1.symm) h

theorem depart_surj (e : End) (t : Side) : ∃ s, departSide e s = t := by
  cases e <;> cases t
  exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩, ⟨.right, rfl⟩, ⟨.left, rfl⟩]

theorem cs_union (J : Junction) (x : MidChord) : ⋃ s, cs J x s '' Icc 0 1 = Th J.e (J.deep x.D₁) '' ⋃ t, (x.c t).trace := by
  ext p
  simp only [mem_iUnion, cs, fl_image, image_iUnion]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨_, hs⟩
  · rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := depart_surj J.e t
    exact ⟨s, ht⟩

theorem th_off (J : Junction) (x : MidChord) {S : Set Sph} (hS : S ⊆ half \ ⋃ t, (x.c t).trace) :
    Th J.e (J.deep x.D₁) '' S ⊆ half \ ⋃ s, cs J x s '' Icc 0 1 := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(mob_th _ _).half.mapsTo (hS hp).1, ?_⟩
  rw [cs_union]
  rintro ⟨q, hq, e⟩
  exact (hS hp).2 (th_inj _ _ e ▸ hq)

theorem region_off (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) : x.d.region ⊆ half \ ⋃ t, (x.c t).trace := by
  obtain ⟨z, -, e⟩ := ok.region
  rw [e]
  exact fun q hq => ⟨(connectedComponentIn_subset _ _ hq).1, fun k => (connectedComponentIn_subset _ _ hq).2 (Or.inl k)⟩

/-- The banks of the chord near the goal lie on the flanks. -/
theorem bank_near (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {s : Side} {y : ℝ} (hy : y ∈ s.opp.ray)
    (hd : Th J₁.e (J₁.deep x.D₁) (x.d.f (realPt y)) ∈ Dsk (Real.exp (6 * J₁.L))) :
    Th J₁.e (J₁.deep x.D₁) (x.d.f (realPt y)) ∈ cs J₁ x s '' Icc 0 1 := by
  have hL := E.ok₁.pos
  have hc : x.d.f (realPt y) ∈ closure half := by
    have h1 : MapsTo x.d.f half half := fun q hq => ok.good.2.2 ⟨q, hq, rfl⟩
    exact h1.closure_of_continuousOn ok.good.2.1.2 (real_cl y)
  rw [cs, fl_image]
  have h2 := ok.banks s.opp ⟨realPt y, ⟨y, hy, rfl⟩, rfl⟩
  rw [depart_opp E, show s.opp.opp = s by cases s <;> rfl] at h2
  refine ⟨_, h2.resolve_right fun k => path_deep E ok k hc ?_, rfl⟩
  have h3 : zm J₁.e (J₁.deep x.D₁) (x.d.f (realPt y)) ∈ lev J₁ 6 := by
    obtain ⟨z, hz, e⟩ := hd
    have hn : zm J₁.e (J₁.deep x.D₁) (x.d.f (realPt y)) ≠ farPt J₁ := fun k => by
      rw [← N11_4Tfa.turn_pole_iff] at k
      exact OnePoint.coe_ne_infty _ (e.trans k)
    refine (mem_lev J₁).2 ⟨hn, ?_⟩
    show ‖value (Th J₁.e (J₁.deep x.D₁) _)‖ < _
    rw [← e]; exact mem_ball_zero_iff.1 hz
  have h4 := N11_4Tfa.lev_mono hL (show (6 : ℝ) ≤ 21 by norm_num) h3
  rw [show J₁.deep x.D₁ - 21 * J₁.L = -(21 * J₁.L) + J₁.deep x.D₁ by ring, ← N11_4F.near_dil]
  exact h4

/-- **The chord as a picture in the plane.** -/
theorem pln (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hf : HalfFlanks x) {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ}
    (hr : ReadsW J₀ J₁ .redraw N Q ε x) :
    ∃ u : Side → ℝ, Pln (Real.exp (20 * J₁.L)) (Real.exp (6 * J₁.L)) (cs J₁ x) u (ph J₁ x) (Um J₁ x) ∧
      (∀ s p, p ∈ (keyArcs J₁ x (departSide J₁.e s)).trace ↔ J₁.e.turn p ∈ NA (cs J₁ x) u s) ∧
      ∀ s, J₁.e.turn (keyArcs J₁ x (departSide J₁.e s)).finish = cs J₁ x s (u s) := by
  have hL := E.ok₁.pos
  choose u u1 u2 u3 u4 u5 using fun s => near_time (h := J₁.deep x.D₁) (hf (departSide J₁.e s)).1 (hf (departSide J₁.e s)).2
    (hr.flk.finish (departSide J₁.e s)) (hr.flk.near (departSide J₁.e s))
  have hg0 : Extended (x.d.f ∘ exchange) half x.d.region := N16_1Fin.mob_exchange.pre ok.good.2.1
  have rR : Real.exp (6 * J₁.L) < Real.exp (20 * J₁.L) := Real.exp_lt_exp.2 (by linarith)
  have hst : ph J₁ x (pt 0) = pt 0 := by
    show Th _ _ (x.d.f (exchange (pt 0))) = _
    rw [ex_zero, show x.d.f pole = J₁.e.turn (pt 0) from ok.goal, th_end]
  have hch : Extended (ph J₁ x) half (Um J₁ x) := (mob_th _ _).post ok.good.2.2 hg0
  have hbank : ∀ s, ∀ᶠ y : ℝ in 𝓝 0, y ≠ 0 → -y⁻¹ ∈ s.opp.ray → ph J₁ x (realPt y) ∈ cs J₁ x s '' Icc 0 1 := by
    intro s
    have h1 : Continuous fun y : ℝ => ph J₁ x (realPt y) :=
      hch.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_cl
    have h2 : ∀ᶠ y : ℝ in 𝓝 0, ph J₁ x (realPt y) ∈ Dsk (Real.exp (6 * J₁.L)) := by
      refine h1.continuousAt.eventually ?_
      have e : ph J₁ x (realPt 0) = pt 0 := by rw [real_zero, hst]
      show ∀ᶠ q in 𝓝 (ph J₁ x (realPt 0)), _
      rw [e]; exact dsk_nhds (Real.exp_pos _)
    filter_upwards [h2] with y hy h0 hy'
    have e : ph J₁ x (realPt y) = Th J₁.e (J₁.deep x.D₁) (x.d.f (realPt (-y⁻¹))) := by
      show Th _ _ (x.d.f (exchange (realPt y))) = _
      rw [ex_real h0]
    rw [e] at hy ⊢
    exact bank_near E ok hy' hy
  refine ⟨u, ⟨Real.exp_pos _, rR, fun s => fl_cont, fun s => fl_inj (hf _).2, fun s => fl_zero (hf _).1, fun s => fl_one (hf _).1,
    fun s t ht => fl_cl (hf _).1 ht, u1, u4, u5, ?_, hch, th_off J₁ x (region_off ok), hst, ?_, ?_, ?_⟩, u2, u3⟩
  · -- after the first visit of the circle a flank stays beyond the level `6L`
    intro s t ht hd
    have tI : t ∈ Icc (0 : ℝ) 1 := ⟨(u1 s).1.le.trans ht.1, ht.2⟩
    obtain ⟨z, hz, ez⟩ := hd
    have hq : J₁.e.turn (cs J₁ x s t) ∈ lev J₁ 6 := by
      refine (mem_lev J₁).2 ⟨fun k => ?_, ?_⟩
      · rw [← N11_4Tfa.turn_pole_iff, turn_turn, ← ez] at k; exact OnePoint.coe_ne_infty _ k
      · show ‖value (J₁.e.turn _)‖ < _
        rw [turn_turn, ← ez]; exact mem_ball_zero_iff.1 hz
    have hm : (x.c (departSide J₁.e s)).run (par J₁.e t) ∈ (x.c (departSide J₁.e s)).trace ∩ up J₁ x.D₁ '' lev J₁ 15 :=
      ⟨⟨_, par_mem _ tI, rfl⟩, _, N11_4Tfa.lev_mono hL (by norm_num) hq, up_th J₁ x.D₁ _⟩
    obtain ⟨q, h1, h2⟩ := hr.back _ hm
    have eq : J₁.e.turn q = cs J₁ x s t := by rw [← th_up J₁ x.D₁ q, h2]; rfl
    rcases h1 with h1 | h1
    · obtain ⟨t', ht', e'⟩ := (u2 s q).1 h1
      rw [eq] at e'
      have := fl_inj (J := J₁) (h := J₁.deep x.D₁) (hf (departSide J₁.e s)).2 ⟨ht'.1, ht'.2.trans (u1 s).2.le⟩ tI e'
      have e3 : t = u s := le_antisymm (this ▸ ht'.2) ht.1
      have h4 : ‖value (cs J₁ x s t)‖ = Real.exp (20 * J₁.L) := by rw [e3]; exact u4 s
      rw [← ez] at h4
      have h5 : ‖z‖ < Real.exp (6 * J₁.L) := mem_ball_zero_iff.1 hz
      have h6 : ‖z‖ = Real.exp (20 * J₁.L) := h4
      linarith
    · exact h1.2 (by rw [← eq, turn_turn] at hq; exact hq)
  · filter_upwards [hbank .left] with y hy h0
    refine hy h0.ne ?_
    show 0 < (1 : ℝ) * -y⁻¹
    rw [one_mul, neg_pos, inv_lt_zero]; exact h0
  · filter_upwards [hbank .right] with y hy h0
    refine hy h0.ne' ?_
    show 0 < (-1 : ℝ) * -y⁻¹
    rw [neg_one_mul, neg_neg, inv_pos]; exact h0
  · -- the tip is far from the end
    set O : Set Sph := (pt '' closedBall (0 : ℂ) (Real.exp (20 * J₁.L)))ᶜ with hO
    have Oo : IsOpen O := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have h1 : ph J₁ x pole ∈ closure (Um J₁ x) :=
      (show MapsTo (ph J₁ x) half (Um J₁ x) from hch.1.2.2.1.mapsTo).closure_of_continuousOn hch.2 (N17_2Chart.pole_mem)
    have e1 : ph J₁ x pole = Th J₁.e (J₁.deep x.D₁) x.P.finish := by
      show Th _ _ (x.d.f (exchange pole)) = _
      rw [ex_pole, show x.d.f (pt 0) = x.P.finish from ok.tip]
    have hcl : x.P.finish ∈ closure half := by
      have h2 := ok.good.2.1.2.image_closure (s := half) ⟨pt 0, zero_cl, rfl⟩
      rw [show x.d.f (pt 0) = x.P.finish from ok.tip] at h2
      exact closure_mono ok.good.2.2 h2
    have h2 : ph J₁ x pole ∈ O := by
      rintro ⟨z, hz, ez⟩
      have h3 : zm J₁.e (J₁.deep x.D₁) x.P.finish ∈ lev J₁ 21 := by
        rw [e1] at ez
        refine (mem_lev J₁).2 ⟨fun k => ?_, ?_⟩
        · rw [← N11_4Tfa.turn_pole_iff] at k; exact OnePoint.coe_ne_infty _ (ez.trans k)
        · show ‖value (Th J₁.e (J₁.deep x.D₁) _)‖ < _
          rw [← ez]
          exact (mem_closedBall_zero_iff.1 hz).trans_lt (Real.exp_lt_exp.2 (by linarith))
      refine path_deep E ok (q := x.P.finish) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ hcl ?_
      rw [show J₁.deep x.D₁ - 21 * J₁.L = -(21 * J₁.L) + J₁.deep x.D₁ by ring, ← N11_4F.near_dil]
      exact h3
    obtain ⟨p, p1, p2⟩ := mem_closure_iff.1 h1 O Oo h2
    refine ⟨p, p2, ?_⟩
    have hp : p ∈ half := (th_off J₁ x (region_off ok) p2).1
    obtain ⟨z, hz, rfl⟩ := hp
    exact ⟨z, ⟨hz, not_le.1 fun k => p1 ⟨z, mem_closedBall_zero_iff.2 k, rfl⟩⟩, rfl⟩

end IGBlueprint.Lib.N11_4Tfs
