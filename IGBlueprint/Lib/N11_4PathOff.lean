import IGBlueprint.Lib.N11_4PathJoin

/-! # Node 11.4: the join off the closings

In the coordinates of the past, each side is closed up by what is beyond its cut, its closing, and the levels near the
end.  The past reaches the deep point off the two closed-up sides one at a time, and off the bridge with the parts
beyond the cuts; glueing these gives the join off everything, which is the statement `OffB` for the shape `.redraw`. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Path

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4.Choice IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2

/-! ### The closing lies deep and in the closed half plane -/

section Set'

variable {J : Junction} {t : Side} (C : Cuts J t) (hJ : J.OK) (hw : Gated J t)
include hJ hw

theorem set_closed {z : Sph} (hz : z ∈ C.set) : z ∈ closure half := by
  rw [C.set_eq] at hz
  rcases hz with (h | h) | h
  · exact C.tail_closed hJ h
  · rcases endRay_cases J.e (C.foot_level hJ) h with e | ⟨r, r0, -, u, -, hu, -, hz'⟩
    · rw [e]
      exact turn_polar_closed J.e (le_of_eq Complex.zero_im.symm)
    · have im : 0 ≤ u.im := im_of_turn J.e (C.tail_closed hJ (C.foot_tail hJ)) hu
      have : z = J.e.turn (pt ((r : ℂ) * u)) := by rw [← hz', turn_turn_end]
      rw [this]
      refine turn_polar_closed J.e ?_
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg r0.le im
  · exact subset_closure ((C.valid hJ hw).2.2 (C.gate_area hJ hw h))

theorem set_depth {z : Sph} (hz : z ∈ C.set) : z ∈ J.e.near (-(5 * J.L)) := by
  have L := hJ.pos
  rw [C.set_eq] at hz
  rcases hz with (h | h) | h
  · exact near_mono J.e (by linarith) (C.tail_bank hJ hw h)
  · exact endRay_near J.e (d := 10 * J.L) (d' := -(5 * J.L)) (by linarith) (C.foot_level hJ) h
  · exact near_mono J.e (by linarith) (C.gate_near hJ hw h).1

/-- The straight pieces of the box of the label miss the closing of the same side. -/
theorem seg_off_set {y : ℂ} (hy : y ∈ EndBox.frame) (re : 1 / 2 ≤ y.re) (im : |y.im| ≤ 2)
    (h : C.box.F y ∈ C.set) : False := by
  have L := hJ.pos
  have valid : C.box.valid := C.valid hJ hw
  have Fn := C.gate_near_area hJ hw (show C.box.F y ∈ C.box.area from ⟨y, hy, rfl⟩)
  rw [C.set_eq] at h
  rcases h with (h | h) | h
  · obtain ⟨r, hr, e⟩ := h
    exact C.fixed.ext r ⟨C.fixed.τpos.le.trans hr.1, hr.2⟩ (e ▸ ⟨y, ⟨hy, re, im⟩, rfl⟩)
  · exact Fn.2 (endRay_near J.e (d := 10 * J.L) (d' := J.L) (by linarith) (C.foot_level hJ) h)
  · unfold Cuts.gate vSeg at h
    obtain ⟨u, -, e⟩ := h
    unfold vPoint at e
    have mem : ∀ a : ℝ, (⟨0, max (-4) (min 4 a)⟩ : ℂ) ∈ EndBox.frame := fun a => by
      refine ⟨⟨show (-4 : ℝ) ≤ 0 by norm_num, show (0 : ℝ) ≤ 5 by norm_num⟩, ?_⟩
      change |max (-4) (min 4 a)| ≤ 4
      exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have eq := valid.2.1 (mem _) hy e
    have : (0 : ℝ) = y.re := congrArg Complex.re eq
    linarith

end Set'

/-! ### The join off the closings -/

theorem offB_redraw : OffB .redraw := by
  intro J₀ J₁ r₀ r₁ ρ₀ N₀ B₀ phys W S x₀ S0 _ _ _ x ok hf hP hKne offW
  have E := S0.ends
  have hJ := E.ok₀
  have hJ₁ := E.ok₁
  have ok₀ := S0.base
  have hf₀ := S0.simple
  set J := J₀ with hJdef
  intro b p q atP atD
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
  have hK : (J.midK J.i).Nonempty := hKne
  -- the cuts of the two chords
  have cutsOf : ∀ (J' : Junction), J'.OK → ∀ (t : Side), Gated J' t → ∀ (D D₀ H H₀ : ℝ) (c c₀ : Curve),
      halfChord c → c.Simple → J'.flankOK (J'.flank .redraw t) t D H c →
      halfChord c₀ → c₀.Simple → J'.flankOK (J'.flank .redraw t) t D₀ H₀ c₀ →
      ∃ C : Cuts J' t, C.D = D ∧ C.D₀ = D₀ ∧ C.c = c ∧ C.c₀ = c₀ := by
    intro J' hJ' t g D D₀ H H₀ c c₀ a1 a2 a3 b1 b2 b3
    obtain ⟨h, τ, σ, s₁, bb, k, new⟩ := exists_flankCut hJ' g a1 a2 a3
    obtain ⟨h₀, τ₀, σ₀, s₁₀, bb₀, k₀, fixed⟩ := exists_flankCut hJ' g b1 b2 b3
    exact ⟨{
      D := D, D₀ := D₀, c := c, c₀ := c₀, h := h, h₀ := h₀, τ := τ, τ₀ := τ₀, σ := σ, σ₀ := σ₀,
      s₁ := s₁, s₁₀ := s₁₀, b := bb, b₀ := bb₀, k := k, k₀ := k₀, new := new, fixed := fixed }, rfl, rfl, rfl, rfl⟩
  have C0 : ∀ t (g : Gated J t), ∃ C : Cuts J t, C.D = x.D₀ ∧ C.D₀ = x₀.D₀ ∧ C.c = x.c t ∧ C.c₀ = x₀.c t :=
    fun t g => cutsOf J hJ t g _ _ _ _ _ _ (hf t).1 (hf t).2 (ok.flanks₀ t) (hf₀ t).1 (hf₀ t).2 (ok₀.flanks₀ t)
  choose C hC using C0
  have C1 : ∀ t (g : Gated J₁ t), ∃ C : Cuts J₁ t, C.D = x.D₁ ∧ C.D₀ = x₀.D₁ ∧ C.c = x.c t ∧ C.c₀ = x₀.c t :=
    fun t g => cutsOf J₁ hJ₁ t g _ _ _ _ _ _ (hf t).1 (hf t).2 (ok.flanks₁ t) (hf₀ t).1 (hf₀ t).2 (ok₀.flanks₁ t)
  -- the point of the past and the deep point, in the coordinates of the past
  obtain ⟨u0, hu, pe, ph, pv⟩ := atP
  obtain ⟨ρ, θ, ρ0, θm, qe, qd⟩ := atD
  set V := (J.box .redraw).F.box.toV (x.past J .redraw) with hV
  set p' := lift J.e o (V.run u0) with hp'
  set q' := lift J.e (-x.D₀) q with hq'
  have upl : ∀ w, up J .redraw x w = lift J.e (x.D₀ + o) w := fun _ => rfl
  have back : ∀ z, lift J.e x.D₀ (lift J.e (-x.D₀) z) = z := fun z => by
    rw [lift_lift, add_neg_cancel, lift_zero]
  have pp : p = lift J.e x.D₀ p' := by rw [pe, upl, hp', lift_lift]
  have halfl : ∀ (h : ℝ) (z : Sph), z ∈ half → lift J.e h z ∈ half := fun h z hz =>
    dil_half (Real.exp_pos _) hz
  have phalf : p' ∈ half := by
    have : p' = lift J.e (-x.D₀) p := by rw [pp, lift_lift, neg_add_cancel, lift_zero]
    rw [this]
    exact halfl _ _ ph
  set ρ' := Real.exp x.D₀ * ρ with hρ'
  have ρ'0 : 0 < ρ' := mul_pos (Real.exp_pos _) ρ0
  set w : ℂ := (ρ' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hw
  have q'e : q' = J.e.turn (pt w) := by
    have : J.e.turn q' = pt w := by
      rw [hq', turn_lift, neg_neg, qe, turn_turn_end]
      change pt ((Real.exp x.D₀ : ℂ) * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = _
      rw [hw, hρ', Complex.ofReal_mul, mul_assoc]
    rw [← this, turn_turn_end]
  have wn : ‖w‖ = ρ' := polar_norm ρ'0.le
  have w0 : w ≠ 0 := fun k => by
    rw [k, norm_zero] at wn
    exact ρ'0.ne wn
  have deep : Real.log ρ' < -(12 * J.L) := by
    have m : q' ∈ J.e.near (12 * J.L) := by
      rw [hq', lift_near]
      have e : 12 * J.L - -x.D₀ = x.D₀ + 12 * J.L := by ring
      rw [e]
      exact qd
    have := (mem_near_turn J.e _ w0 (by rw [q'e, turn_turn_end])).1 m
    rwa [wn] at this
  have m0 := dir_mem hC hJ .left
  have m1 := dir_mem hC hJ .right
  have θ0 : 0 < θ := lt_of_le_of_lt (le_min m0.1 m1.1) θm.1
  have θ1 : θ < Real.pi := lt_of_lt_of_le θm.2 (max_le m0.2 m1.2)
  -- the closed-up sides
  set T : Side → Set Sph := fun t => ubar J C t ∪ ⋃ h : Gated J t, lift J.e (Cuts.overH J) '' (C t h).set with hT
  have Tg : ∀ t (g : Gated J t), T t = tfull J C t g := by
    intro t g
    have u1 : (⋃ h : Gated J t, lift J.e (Cuts.overH J) '' ((C t h).b.run '' Icc (C t h).σ 1))
        = lift J.e (Cuts.overH J) '' ((C t g).b.run '' Icc (C t g).σ 1) :=
      Subset.antisymm (iUnion_subset fun _ => Subset.rfl)
        (subset_iUnion (fun h : Gated J t => lift J.e (Cuts.overH J) '' ((C t h).b.run '' Icc (C t h).σ 1)) g)
    have u2 : (⋃ h : Gated J t, lift J.e (Cuts.overH J) '' (C t h).set)
        = lift J.e (Cuts.overH J) '' (C t g).set :=
      Subset.antisymm (iUnion_subset fun _ => Subset.rfl)
        (subset_iUnion (fun h : Gated J t => lift J.e (Cuts.overH J) '' (C t h).set) g)
    simp only [hT]
    unfold ubar tfull
    rw [u1, u2]
  have Tw : ∀ t, ¬ Gated J t → T t = zed J ∧ ubar J C t = zed J := by
    intro t g
    have u1 : ubar J C t = zed J := by
      unfold ubar
      rw [union_eq_left]
      exact iUnion_subset fun h => absurd h g
    refine ⟨?_, u1⟩
    simp only [hT]
    rw [u1, union_eq_left]
    exact iUnion_subset fun h => absurd h g
  have zsub : ∀ t, zed J ⊆ ubar J C t := fun t => subset_union_left
  have Tcl : ∀ t, IsClosed (T t) := fun t => by
    by_cases g : Gated J t
    · rw [Tg t g]
      exact isClosed_tfull hJ t g
    · rw [(Tw t g).1]
      exact isClosed_zone _ _
  have UT : ∀ t, ubar J C t ⊆ T t := fun t => subset_union_left
  -- the part beyond a cut lies in the closed upper half, and its far end is in `zed`
  have far1 : ∀ t (g : Gated J t), lift J.e (Cuts.overH J) ((C t g).b.run 1) ∈ zed J := by
    intro t g
    have s1 := (C t g).new.s1
    have far := (C t g).new.far 1 ⟨s1, le_rfl⟩
    have cl : (C t g).b.run 1 ∈ closure half :=
      (C t g).new.closed ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
    refine ⟨fun h => ?_, closure_half_subset_upper
      (map_mem_closure (continuous_lift _ _) cl fun _ hz => halfl _ _ hz)⟩
    rw [lift_near] at h
    exact far (near_mono J.e (by linarith) h)
  have upp : ∀ t (g : Gated J t), lift J.e (Cuts.overH J) '' ((C t g).b.run '' Icc (C t g).σ 1) ⊆ upper := by
    rintro t g _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have σ0 : 0 ≤ (C t g).σ := ((C t g).new.τpos.trans (C t g).new.τσ).le
    have cl : (C t g).b.run r ∈ closure half :=
      (C t g).new.closed ⟨r, ⟨σ0.trans hr.1, hr.2⟩, rfl⟩
    exact closure_half_subset_upper (map_mem_closure (continuous_lift _ _) cl fun _ hz => halfl _ _ hz)
  have Uup : ∀ t, ubar J C t ⊆ upper := by
    intro t z hz
    rcases hz with hz | hz
    · exact hz.2
    · obtain ⟨g, m⟩ := mem_iUnion.1 hz
      exact upp t g m
  have Upre : ∀ t, IsPreconnected (ubar J C t) := by
    intro t
    by_cases g : Gated J t
    swap
    · rw [(Tw t g).2]
      exact isPreconnected_zone _ _
    have u1 : ubar J C t = zed J ∪ lift J.e (Cuts.overH J) '' ((C t g).b.run '' Icc (C t g).σ 1) := by
      unfold ubar
      congr 1
      exact Subset.antisymm (iUnion_subset fun _ => Subset.rfl)
        (subset_iUnion (fun h : Gated J t => lift J.e (Cuts.overH J) '' ((C t h).b.run '' Icc (C t h).σ 1)) g)
    rw [u1]
    have σ1 := (C t g).new.σ1
    have σ0 : 0 ≤ (C t g).σ := ((C t g).new.τpos.trans (C t g).new.τσ).le
    have cont : ContinuousOn (C t g).b.run (Icc (C t g).σ 1) := (run_cont' _).mono (Icc_subset_Icc σ0 le_rfl)
    have pc : IsPreconnected (lift J.e (Cuts.overH J) '' ((C t g).b.run '' Icc (C t g).σ 1)) :=
      (isPreconnected_Icc.image _ cont).image _ (continuous_lift _ _).continuousOn
    exact IsPreconnected.union _ (far1 t g) ⟨_, ⟨1, right_mem_Icc.2 σ1.le, rfl⟩, rfl⟩
      (isPreconnected_zone _ _) pc
  have Um : ∀ t, (ubar J C t ∩ halfᶜ).Nonempty := fun t => by
    obtain ⟨z, hz, hz'⟩ := zone_meets J.e (-(14 * J.L))
    exact ⟨z, zsub t hz, hz'⟩
  set bset := baseCross J x ∪ ⋃ s, barm J x b s with hbs
  have bcl : IsClosed bset := by
    refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun s => isClosed_barm hJ b s)
    have : IsCompact (x.cross J .redraw).trace := isCompact_trace _
    exact (this.image (continuous_lift _ _)).isClosed
  -- what a closed-up side has in the half plane above `zed`
  have inall : ∀ t z, z ∈ T t → z ∈ half → z ∉ zed J →
      z ∈ J.e.near (-(14 * J.L)) ∧ ∃ g : Gated J t, lift J.e (-(Cuts.overH J)) z ∈ (C t g).all := by
    intro t z hz zh zz
    have near : z ∈ J.e.near (-(14 * J.L)) := by
      by_contra h
      exact zz ⟨h, closure_half_subset_upper (subset_closure zh)⟩
    refine ⟨near, ?_⟩
    by_cases g : Gated J t
    swap
    · rw [(Tw t g).1] at hz
      exact absurd hz zz
    refine ⟨g, ?_⟩
    have inv : ∀ y, lift J.e (-(Cuts.overH J)) (lift J.e (Cuts.overH J) y) = y := fun y => by
      rw [lift_lift, neg_add_cancel, lift_zero]
    rw [Tg t g] at hz
    rcases hz with (hz | hz) | hz
    · exact absurd hz zz
    · obtain ⟨y, hy, rfl⟩ := far_split C hJ t g near hz
      rw [inv]
      exact Or.inl hy
    · obtain ⟨y, hy, rfl⟩ := hz
      rw [inv]
      exact Or.inr hy
  have apart : T .left ∩ T .right ⊆ zed J ∪ halfᶜ := by
    rintro z ⟨h1, h2⟩
    by_cases zh : z ∈ half
    swap
    · exact Or.inr zh
    by_cases zz : z ∈ zed J
    · exact Or.inl zz
    obtain ⟨near, g1, a1⟩ := inall _ z h1 zh zz
    obtain ⟨-, g2, a2⟩ := inall _ z h2 zh zz
    refine (other_all hJ (t := .left) (s := .right) (by decide) g1 g2 (C _ g1) (C _ g2) a2 ?_ ?_ a1).elim
    · have : lift J.e (-(Cuts.overH J)) z ∈ J.e.near (-(14 * J.L) - Cuts.overH J) := by
        rw [lift_near]
        have e : -(14 * J.L) - Cuts.overH J - -(Cuts.overH J) = -(14 * J.L) := by ring
        rwa [e]
      exact near_mono J.e (by linarith) this
    · intro k
      have m : lift J.e (-(Cuts.overH J)) z ∈ half := halfl _ _ zh
      rw [k] at m
      exact zero_notMem_half ((turn_mem_half_iff J.e _).1 m)
  -- the bridge meets a closed-up side only beyond its cut
  have meet1 : ∀ t z, z ∈ T t → z ∈ bset → z ∈ half → z ∈ ubar J C t := by
    intro t z hz hb zh
    rcases hz with hz | hz
    · exact hz
    obtain ⟨g, y, hy, ey⟩ := mem_iUnion.1 hz
    exfalso
    have hall : y ∈ (C t g).all := Or.inr hy
    obtain ⟨-, -, hbox, hout, hA, hv, -, -⟩ := N11_4F.box_facts hJ (κ := .redraw) trivial
    have hB : (J.A.mid J.i).B.valid := (hJ.valid.1 J.i).1
    have boxcase : ∀ v ∈ (J.A.mid J.i).B.area, lift J.e o v = z → False := by
      intro v hv' e
      have : y = lift J.e (shift J) v := by
        have : lift J.e (-(Cuts.overH J)) z = y := by
          rw [← ey, lift_lift, neg_add_cancel, lift_zero]
        rw [← this, ← e, lift_lift]
        congr 1
        unfold shift
        rw [ho]
        ring
      exact box_all hJ g (C t g) hK hv' (this ▸ hall)
    rcases hb with hb | hb
    · obtain ⟨v, hv', e⟩ := hb
      have crosses : N11_4R.Crosses (J.box .redraw).F.box (x.cross J .redraw) := by
        obtain ⟨-, -, -, -, -, -, -, hK', -⟩ := hv
        exact hK' _ ok.front.2.2.1
      have m := crosses.2.2.2 hv'
      rw [show (J.box .redraw).F.box = (J.A.mid J.i).B from hbox] at m
      exact boxcase v (image_mono (fun _ h => h.1.1) m) e
    obtain ⟨s, hb⟩ := mem_iUnion.1 hb
    rcases barm_cases b s hb with h | h | ⟨gs, h⟩
    · obtain ⟨v, ⟨c, hc, ec⟩, e⟩ := h
      have S := room_segment b.start (b.face s).1 hc
      exact boxcase v ⟨c, S.1, ec⟩ e
    · have lv := b.level s h
      have h8 : z ∉ J.e.near (8 * J.L) := fun k => lv.2 (subset_closure k)
      have : lift J.e (-(Cuts.overH J)) z ∈ (C t g).all := by
        rw [← ey, lift_lift, neg_add_cancel, lift_zero]
        exact hall
      exact room_all hJ g (C t g) (s := s) (Set.disjoint_left.1 (b.block s) h) h8 this
    · obtain ⟨v, ⟨c, hc, ec⟩, e⟩ := h
      have Tie := b.tie s _ (flank_gated gs)
      have Sg := room_segment Tie.1 Tie.2.1 hc
      have vy : v = y := (liftHomeo J.e (Cuts.overH J)).injective (e.trans ey.symm)
      have ev : (J.edgePiece s).X.B.F c = y := ec.trans vy
      by_cases st : s = t
      · subst st
        exact seg_off_set (C s g) hJ g Sg.1 Sg.2.1 Sg.2.2 (show (J.edgePiece s).X.B.F c ∈ (C s g).set from ev ▸ hy)
      · exact sidebox_all hJ (Ne.symm st) g gs (C t g) (C s gs) (p := y) (ev ▸ ⟨c, Sg.1, rfl⟩) hall
  have meet : (T .left ∪ T .right) ∩ bset ⊆ ubar J C .left ∪ ubar J C .right ∪ halfᶜ := by
    rintro z ⟨h, hb⟩
    by_cases zh : z ∈ half
    swap
    · exact Or.inr zh
    rcases h with h | h
    · exact Or.inl (Or.inl (meet1 _ z h hb zh))
    · exact Or.inl (Or.inr (meet1 _ z h hb zh))
  -- the three joins
  have j : JoinedIn (halfᶜ ∪ bset ∪ ubar J C .left ∪ ubar J C .right)ᶜ p' q' := by
    have h := join_past hJ b C hK hP ok.path_simple ok.front hu (q := q') (pe ▸ ph) (fun v hv => (pv v hv).2)
      (by rw [q'e]; exact turn_mem_half J.e ⟨w, by
        change 0 < w.im
        rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos ρ'0 (Real.sin_pos_of_pos_of_lt_pi θ0 θ1), rfl⟩)
      (by
        refine (mem_near_turn J.e _ w0 (by rw [q'e, turn_turn_end])).2 ?_
        rw [wn]
        exact deep)
    refine h.mono (compl_subset_compl.2 ?_)
    rintro z (((h | h) | h) | h)
    · exact Or.inl h
    · rcases h with h | h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨_, h⟩))
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨_, h⟩))
  have side : ∀ t : Side, dirOf J .redraw x₀ x.D₀ t ∉ uIcc (dirOf J .redraw x₀ x.D₀ t.opp) θ →
      JoinedIn (halfᶜ ∪ T t)ᶜ p' q' := by
    intro t off
    by_cases g : Gated J t
    · rw [Tg t g, q'e]
      refine conn_gated hC hJ b hK hP ok.path_simple (fun s => (hf s).2) ok.front hu phalf
        (fun v hv => (pv v hv).2) ρ'0 deep θ0 θ1 g (fun ng P hP' => ?_) off
      have fl : J.flank .redraw t.opp = none := by
        simp only [Junction.flank]
        rw [if_neg (show ¬ J.e.wallValue (J.p.wall t.opp) ≠ 0 from ng)]
      have oo : t.opp.opp = t := by cases t <;> rfl
      have h := offW t.opp fl P (by rw [oo]; exact hP')
      rwa [oo] at h
    · rw [(Tw t g).1]
      refine j.mono (compl_subset_compl.2 ?_)
      rintro z (h | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (zsub _ h))
  have between : dirOf J .redraw x₀ x.D₀ .left ∉ uIcc (dirOf J .redraw x₀ x.D₀ .right) θ ∧
      dirOf J .redraw x₀ x.D₀ .right ∉ uIcc (dirOf J .redraw x₀ x.D₀ .left) θ := by
    obtain ⟨a, c⟩ := θm
    set l := dirOf J .redraw x₀ x.D₀ .left
    set r := dirOf J .redraw x₀ x.D₀ .right
    rcases le_total l r with h | h
    · rw [min_eq_left h] at a
      rw [max_eq_right h] at c
      constructor
      · rw [uIcc_of_ge c.le]
        exact fun k => absurd k.1 (not_le.2 a)
      · rw [uIcc_of_le a.le]
        exact fun k => absurd k.2 (not_le.2 c)
    · rw [min_eq_right h] at a
      rw [max_eq_left h] at c
      constructor
      · rw [uIcc_of_le a.le]
        exact fun k => absurd k.2 (not_le.2 c)
      · rw [uIcc_of_ge c.le]
        exact fun k => absurd k.1 (not_le.2 a)
  have all := joinedIn_compl_flanks (Tcl .left) (Tcl .right) (isClosed_ubar C .left) (isClosed_ubar C .right) bcl
    (UT .left) (UT .right) (Upre .left) (Upre .right) (Uup .left) (Uup .right) (Um .left) (Um .right)
    (isPreconnected_zone J.e (-(14 * J.L))) (fun _ h => h.2) (zone_meets _ _)
    (subset_inter ((zsub _).trans (UT _)) ((zsub _).trans (UT _))) apart meet
    (side .left between.1) (side .right between.2) j
  -- back to the coordinates of the chord
  have moved : JoinedIn (setB J J₁ .redraw x₀ x b)ᶜ p q := by
    have e : q = lift J.e x.D₀ q' := (back q).symm
    rw [pp, e]
    obtain ⟨γ, hγ⟩ := all
    refine ⟨γ.map (continuous_lift J.e x.D₀), fun s => ?_⟩
    have m := hγ s
    set z := γ s with hz
    change lift J.e x.D₀ z ∈ (setB J J₁ .redraw x₀ x b)ᶜ
    intro bad
    apply m
    have inv : ∀ (h : ℝ) (y v : Sph), lift J.e (x.D₀ + h) y = lift J.e x.D₀ v → lift J.e h y = v := by
      intro h y v e
      rw [← lift_lift] at e
      exact (liftHomeo J.e x.D₀).injective e
    have zH : lift J.e x.D₀ z ∈ halfᶜ → z ∈ halfᶜ := fun h k => h (halfl _ _ k)
    have inT : ∀ t, z ∈ T t → z ∈ halfᶜ ∪ T .left ∪ T .right ∪ bset := by
      intro t h
      cases t
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    have inH : z ∈ halfᶜ → z ∈ halfᶜ ∪ T .left ∪ T .right ∪ bset := fun h => Or.inl (Or.inl (Or.inl h))
    unfold setB shared at bad
    rcases bad with (((h | h) | h) | h) | h
    · exact inH (zH h)
    · -- beyond the cuts
      obtain ⟨t, h⟩ := mem_iUnion.1 h
      by_cases g : Gated J t
      · have be := (C t g).beyond_eq ((hC t g).2.2.1 ▸ (hf t).2)
        rw [(hC t g).2.2.1, (hC t g).1] at be
        unfold beyond at h
        rw [be] at h
        obtain ⟨y, hy, e⟩ := h
        have := inv _ _ _ e
        refine inT t (UT t (Or.inr (mem_iUnion.2 ⟨g, ?_⟩)))
        exact ⟨y, hy, this⟩
      · by_cases zh : z ∈ half
        swap
        · exact inH zh
        refine inT t (UT t (zsub t ⟨fun near => ?_, closure_half_subset_upper (subset_closure zh)⟩))
        have fl : J.flank .redraw t = none := by
          simp only [Junction.flank]
          rw [if_neg (show ¬ J.e.wallValue (J.p.wall t) ≠ 0 from g)]
        have wall := ok.flanks₀ t
        rw [fl] at wall
        have trc : lift J.e x.D₀ z ∈ (x.c t).trace := by
          refine (isCompact_trace (x.c t)).isClosed.closure_subset ?_
          exact closure_mono sdiff_subset h
        have deepz : lift J.e x.D₀ z ∈ J.e.near (x.height₀ J .redraw - 20 * J.L) := by
          rw [lift_near]
          have : x.height₀ J .redraw = x.D₀ + o := rfl
          exact near_mono J.e (by rw [this]; linarith) near
        have ray := wall ⟨trc, deepz⟩
        have : closure t.physicalRay ⊆ halfᶜ := by
          refine closure_minimal (fun y hy => ray_notMem_half hy) isOpen_half.isClosed_compl
        exact this ray (halfl _ _ zh)
    · -- the crossing
      obtain ⟨v, hv, e⟩ := h
      rw [upl] at e
      have := inv _ _ _ e
      exact Or.inr (Or.inl ⟨v, hv, this⟩)
    · -- the curves of the sides
      obtain ⟨s, h⟩ := mem_iUnion.1 h
      refine Or.inr (Or.inr (mem_iUnion.2 ⟨s, ⟨_, h, ?_⟩⟩))
      rw [lift_lift, neg_add_cancel, lift_zero]
    · -- the closings
      unfold closings at h
      obtain ⟨t, h⟩ := mem_iUnion.1 h
      rcases h with h | h
      · by_cases g : Gated J t
        swap
        · have fl : J.flank .redraw t = none := by
            simp only [Junction.flank]
            rw [if_neg (show ¬ J.e.wallValue (J.p.wall t) ≠ 0 from g)]
          unfold closing at h
          rw [fl] at h
          exact h.elim
        have cp := (cutPoint_trim E S0.allows₀ S0.allows₁ ok hf t).1
        have ce := (C t g).closing_eq hJ g ((trim J J₁ .redraw x).2.1 t)
          (by rw [(hC t g).2.2.1, (hC t g).1]; exact cp)
        rw [(hC t g).2.2.2, (hC t g).2.1, (hC t g).1] at ce
        change lift J.e x.D₀ z ∈ closing J .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J J₁ .redraw x).2.1 t) at h
        rw [ce] at h
        obtain ⟨y, hy, e⟩ := h
        have := inv _ _ _ e
        refine inT t (Or.inr (mem_iUnion.2 ⟨g, ?_⟩))
        exact ⟨y, hy, this⟩
      · -- the closing at the other end lies near the other end
        by_cases g : Gated J₁ t
        swap
        · have fl : J₁.flank .redraw t = none := by
            simp only [Junction.flank]
            rw [if_neg (show ¬ J₁.e.wallValue (J₁.p.wall t) ≠ 0 from g)]
          unfold closing at h
          rw [fl] at h
          exact h.elim
        obtain ⟨F, hD, hD0, hc, hc0⟩ := C1 t g
        have L₁ := hJ₁.pos
        have cp := (cutPoint_trim E S0.allows₀ S0.allows₁ ok hf t).2
        have ce := F.closing_eq hJ₁ g ((trim J J₁ .redraw x).2.1 t) (by rw [hc, hD]; exact cp)
        rw [hc0, hD0, hD] at ce
        change lift J.e x.D₀ z ∈ closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t ((trim J J₁ .redraw x).2.1 t) at h
        rw [ce] at h
        obtain ⟨y, hy, e⟩ := h
        have cl : lift J.e x.D₀ z ∈ closure half := by
          rw [← e]
          exact map_mem_closure (continuous_lift _ _) (set_closed F hJ₁ g hy) fun _ hz => dil_half (Real.exp_pos _) hz
        by_cases zh : z ∈ half
        swap
        · exact inH zh
        refine inT t (UT t (zsub t ⟨fun near => ?_, closure_half_subset_upper (subset_closure zh)⟩))
        have ov₁ : 0 ≤ Cuts.overH J₁ := mul_nonneg (Nat.cast_nonneg _) L₁.le
        have d1 : lift J.e x.D₀ z ∈ J₁.e.near (x.D₁ - 5 * J₁.L) := by
          rw [← e]
          change lift J₁.e (x.D₁ + Cuts.overH J₁) y ∈ _
          rw [lift_near]
          exact near_mono J₁.e (by linarith) (set_depth F hJ₁ g hy)
        have d0 : lift J.e x.D₀ z ∈ J.e.near (x.D₀ - 14 * J.L) := by
          rw [lift_near]
          have : x.D₀ - 14 * J.L - x.D₀ = -(14 * J.L) := by ring
          rwa [this]
        have apt := ok.apart
        have h0 : x.height₀ J .redraw = x.D₀ + o := rfl
        have o₁ : x.height₁ J₁ .redraw ≤ x.D₁ + J.L := by
          have : (J₁.box .redraw).off = (J₁.a : ℝ) * J₁.L := rfl
          have le : (J₁.a : ℝ) ≤ 1 := by exact_mod_cast hJ₁.small.1
          unfold MidChord.height₁
          rw [this, ← E.scale]
          nlinarith
        refine Set.disjoint_left.1 (N11_4.Choice.near_opp (e := J.e) (e' := J₁.e) E.other.symm
          (a := x.D₀ - 14 * J.L) (b := x.D₁ - 5 * J₁.L) ?_) d1 d0
        rw [← E.scale]
        linarith
  obtain ⟨γ, hγ⟩ := moved
  have pc : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  exact pc.subset_connectedComponentIn ⟨0, γ.source⟩ (by rintro _ ⟨s, rfl⟩; exact hγ s) ⟨1, γ.target⟩

end IGBlueprint.Lib.N11_4Path
