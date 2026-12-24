import IGBlueprint.Lib.N11_4SrfStk

/-! # Node 11.4, the middle of a walk: `OrderStepBox`

The order for the gate `1` at a boxed end. On the ray on the side of the middle the chart sees, from `0` on, the path backwards and then the middle. `far_set`: the
connected set over `C`: the preimage of the path of `box_path` joins the part of the line over the path after the crossing with the part over the middle after `-20L`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Srb
open IGBlueprint.Lib.N11_4Sqg (Sound HullA offs inner outer sideOf up arcX arcY arc₁ arc₂ Order Lift OrderStepBox)
open IGBlueprint.Lib.N11_4Scw (Rdy)
open IGBlueprint.Lib.N11_4Sdj (dir dir_cont dir_inj dir_ends mem_I)
open IGBlueprint.Lib.N11_4Ssn (Posed)
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff near_anti level_near)

local notation "I" => unitInterval

/-- The times of a piece. -/
theorem seg_times {F : ℝ → Sph} {a b : ℝ} (hF : ContinuousOn F I) (hi : InjOn F I) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ I ∧ StrictMonoOn θ I ∧ MapsTo θ I (Icc a b) ∧ θ 0 = a ∧ θ 1 = b ∧ ∀ x ∈ I, (seg F a b).run x = F (θ x) := by
  obtain ⟨θ, h1, h2, -, h4, h5, h6⟩ := N11_4Tfa.run_seg hF hi ha hab hb
  have sub : Icc a b ⊆ I := Icc_subset_Icc ha hb
  obtain ⟨θ', c1, c2⟩ := inv_time (hF.mono sub) (hi.mono sub) (N11_3Fin.run_cont (seg F a b)) fun r hr => ⟨θ r, h2 hr, (h6 r hr).symm⟩
  refine ⟨θ, c1.congr fun r hr => hi (sub (h2 hr)) (sub (c2 r hr).1) ?_, h1, h2, h4, h5, h6⟩
  rw [← h6 r hr, (c2 r hr).2]

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph} {σ β a b : ℝ}

/-- The middle from the first end. -/
def Y (Φ : Strand A) (z : Pt) (r : ℝ) : Sph := dir true Φ.a z.x.run r

theorem up_X (r : ℝ) : up Φ Φ.a (X Φ z.x r) = Y Φ z r := N11_4Srd.up_zm Φ Φ.a _

/-- What is known of the ends of the middle. -/
structure Ends (Φ : Strand A) (z : Pt) : Prop where
  zero : Y Φ z 0 = Φ.a.turn (pt 0)
  one : Y Φ z 1 = Φ.b.turn (pt 0)
  far : ∀ d, Y Φ z 1 ∉ Φ.a.near d
  inn : ∀ r ∈ Ioo (0 : ℝ) 1, Y Φ z r ∈ z.x.openTrace
  cov : ∀ q ∈ z.x.openTrace, ∃ r ∈ Ioo (0 : ℝ) 1, Y Φ z r = q

theorem ends_of (hx : z.x ∈ Φ.mids false) : Ends Φ z := by
  have hc : halfChord z.x := hx.1.1
  have fl : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → 1 - r ∈ Ioo (0 : ℝ) 1 := fun hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have e0 : z.x.run 0 = pt 0 := hc.1
  have e1 : z.x.run 1 = pole := hc.2.1
  have x1 : exchange pole = pt 0 := N15_7.stripChart_exchange.1.2.2
  have x0 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
  have pf := N11_4Ssa.tip_far Φ.b
  rw [show N11_4Sdj.oth Φ.b = Φ.a from N11_4Sdj.oth_B _, show tip Φ.b = Φ.b.turn (pt 0) by cases Φ.b; exacts [rfl, x0.symm]] at pf
  have o : Y Φ z 1 = Φ.b.turn (pt 0) := by
    unfold Y Strand.a Strand.b endA endB dir endA
    cases Φ.i <;> simp [End.turn, e0, e1, x0]
  refine ⟨?_, o, fun d => o ▸ pf d, fun r hr => ?_, fun q hq => ?_⟩
  · unfold Y Strand.a endA dir endA
    cases Φ.i <;> simp [End.turn, e0, e1, x0]
  · unfold Y dir; split_ifs
    · exact ⟨r, hr, rfl⟩
    · exact ⟨_, fl hr, rfl⟩
  · obtain ⟨r, hr, rfl⟩ := hq
    unfold Y dir; split_ifs
    · exact ⟨r, hr, rfl⟩
    · exact ⟨_, fl hr, by simp only [sub_sub_cancel]⟩

/-- **The connected set over `C`.** -/
theorem far_set (S : Sound Φ) (H : HullA Φ.J₀ Φ.i Φ.s N C) (hz : Rdy Φ N₀ B₀ z) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) (M : MidT Φ z.x N C σ β) (T : PathT Φ z N C a b)
    {ρP ρx : ℝ → ℝ} (pe : ∀ s ∈ I, z.d.f (realPt ((sd Φ).sign * ρP s)) = z.P.run s)
    (xm : StrictMonoOn ρx (Ico σ 1)) (xe : ∀ r ∈ Ico σ 1, z.d.f (realPt ((sd Φ).sign * ρx r)) = Y Φ z r)
    (xs : ∀ r ∈ Ico σ 1, ∀ m, ρx r ≤ m → ∃ r' ∈ Ico r 1, ρx r' = m)
    (xu : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v ∈ closure half, ∀ v' ∈ closure half, z.d.f v = Y Φ z r → z.d.f v' = Y Φ z r → v = v') :
    ∃ D : Set Sph, IsPreconnected D ∧ D ⊆ closure half ∧ z.d.f '' D ⊆ up Φ Φ.a '' C ∧ pt 0 ∈ D ∧ realPt ((sd Φ).sign * ρx β) ∈ D ∧
      realPt ((sd Φ).sign * ρP b) ∈ D ∧ pole ∈ D := by
  have h := hz.1
  have P := N11_4Ssa.posed (geo_of S) S.b₀ h
  have E := ends_of h.around.mid
  have G := got_A H (by rw [S.b₀.at_, S.b₀.prof]; exact hb)
  have nc : ∀ {p : Sph}, p ∈ N → p ∈ C → False := fun k k' => disjoint_left.1 G.disj k k'
  have bI : b ∈ I := ⟨T.pos.trans T.lt.le, T.hi⟩
  have uz : ∀ p, up Φ Φ.a (zm Φ.a (Φ.h Φ.a) p) = p := N11_4Srd.up_zm Φ Φ.a
  have zu : ∀ p, zm Φ.a (Φ.h Φ.a) (up Φ Φ.a p) = p := N11_4Srd.zm_up Φ Φ.a
  have zY : ∀ r, zm Φ.a (Φ.h Φ.a) (Y Φ z r) = X Φ z.x r := fun r => rfl
  obtain ⟨z₀, h0, h2, e0⟩ := T.fin
  obtain ⟨q, hq, J⟩ := box_path S G hb M Φ.s.opp h0 h2
  set γ := J.somePath with hγ
  have γW := J.somePath_mem
  have gW : ∀ r ∈ I, γ.extend r ∈ Wy Φ z.x C σ β ((Φ.J₀.edge Φ.J₀.h Φ.s).box.F z₀) := fun r hr => by
    rw [γ.extend_apply hr]; exact γW _
  set κ : ℝ → Sph := fun r => up Φ Φ.a (γ.extend r) with hκ
  have zκ : ∀ r, zm Φ.a (Φ.h Φ.a) (κ r) = γ.extend r := fun r => zu _
  have kO : ∀ r ∈ I, κ r ∈ wnd Φ Φ.a := fun r hr => by
    have k := (gW r hr).2.2.1
    rw [← zκ r] at k
    have k' : κ r ∈ Φ.a.near (Φ.h Φ.a + -(40 * Φ.L)) := (N11_4Src.zt_near Φ _ _).1 k
    show κ r ∈ Φ.a.near (Φ.h Φ.a - 40 * Φ.L)
    rwa [sub_eq_add_neg]
  have kt : ∀ r ∈ I, ∀ e : End, κ r ≠ e.turn (pt 0) := fun r hr e k => by
    rcases N11_4Sdj.end_cases Φ.i e with c | c
    · refine nc (M.inN 0 ⟨le_rfl, M.pos.le⟩) ?_
      have k' : Y Φ z 0 = κ r := by rw [E.zero, k, c]; rfl
      rw [← zY, k', zκ]; exact (gW r hr).2.1
    · refine E.far (Φ.h Φ.a - 40 * Φ.L) ?_
      have k' : Y Φ z 1 = κ r := by rw [E.one, k, c]; rfl
      rw [k']; exact kO r hr
  have k0 : κ 0 = z.P.run b := by
    show up Φ Φ.a (γ.extend 0) = _
    rw [γ.extend_zero, e0, uz]
  have k1 : κ 1 ∈ realPt '' Φ.s.opp.ray := by
    show up Φ Φ.a (γ.extend 1) ∈ _
    rw [γ.extend_one]; exact up_rays Φ hq
  have kP : ∀ r ∈ I, ∀ s ∈ I, κ r = z.P.run s → s ∈ Icc b 1 := fun r hr s hs e => by
    refine ⟨?_, hs.2⟩
    by_contra k
    have k := not_le.1 k
    have g := gW r hr
    rw [← zκ r, e] at g
    rcases le_total s a with c | c
    · exact nc (T.inN s ⟨hs.1, c⟩) g.2.1
    · have := g.2.2.2.1 (T.box s ⟨c, k.le⟩)
      rw [e0] at this
      exact k.ne (P.simple hs bI (by rw [← uz (z.P.run s), this, uz]))
  have kc : Continuous κ := (show Continuous (up Φ Φ.a) from N17_2Rev.continuous_dilation (Real.exp_pos _)).comp γ.continuous_extend
  obtain ⟨E₀, c1, c2, c3, ⟨e₀, c4, s, hs, c5⟩, e₁, c6, c7⟩ := link P kc.continuousOn (fun r hr => N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (gW r hr).1)
    (N12_2Fin.near_open _ _) (fun p hp => (wall_wnd h hb hp).1) kO (k0 ▸ ⟨b, bI, rfl⟩) (by obtain ⟨r, -, e⟩ := k1; rw [← e]; exact N14_1FinTrcFwd.real_not r)
    ((wall_wnd h hb (kO 1 I1)).2 k1) (fun r hr hr' hx => by
      rcases N11_4Ssr.trace_cases h.around.mid.1.1 hx with c | c | c
      · exact kt r hr .bottom c
      · exact kt r hr .top (c.trans N15_7.stripChart_exchange.1.2.1.symm)
      · exact disjoint_left.1 P.off hr' c) (fun r hr e _ => kt r hr e)
  have EC : z.d.f '' E₀ ⊆ up Φ Φ.a '' C := c3.trans (by rintro _ ⟨r, hr, rfl⟩; exact mem_image_of_mem _ (gW r hr).2.1)
  have cl := N11_4Rtw.real_cl
  have rc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have pp : (pole : Sph) ∈ closure half := N4_5.pole_mem_closure_half
  -- the part of the line over the path after the crossing
  have line : ∀ {v s : ℝ}, s ∈ Icc b 1 → z.d.f (realPt v) = z.P.run s → z.d.f '' (realPt '' uIcc 0 v) ⊆ up Φ Φ.a '' C := fun {v s} hs hv => by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨s', hs', e⟩ := back P (mem_I bI I1 hs) hv w hw
    exact ⟨_, T.inC s' ⟨hs.1.trans hs'.1, hs'.2⟩, by rw [uz, e]⟩
  have lc : ∀ v : ℝ, IsPreconnected (realPt '' uIcc 0 v) := fun v => isPreconnected_uIcc.image _ rc.continuousOn
  obtain ⟨v₀, rfl⟩ : ∃ v, e₀ = realPt v := by
    have nh : e₀ ∉ half := fun k => by
      have k1 := N11_4Ssn.comp_sub P.region (P.chart.1.2.2.1.mapsTo k)
      exact k1.2 (Or.inr ⟨s, hs, c5⟩)
    rcases N11_4Srn.line_or (c2 c4) nh with rfl | k
    · exact absurd ⟨s, hs, c5.trans P.goal⟩ P.aim
    · exact k
  have sb : s ∈ Icc b 1 := by
    obtain ⟨r, hr, e⟩ := c3 (mem_image_of_mem _ c4)
    exact kP r hr s hs (e.trans c5.symm)
  -- the part over the middle after `-20L`
  set t := sd Φ with ht
  have βσ : β ∈ Ico σ 1 := ⟨M.lt.le, M.hi⟩
  set R : Set Sph := (fun m : ℝ => realPt (t.sign * m)) '' Ici (ρx β) with hR
  have Rc : IsPreconnected R := isPreconnected_Ici.image _ (rc.comp (continuous_const.mul continuous_id)).continuousOn
  have Rp : pole ∈ closure R := mem_closure_of_tendsto (N11_4Rtw.line_pole t) ((eventually_ge_atTop (ρx β)).mono fun m hm => ⟨m, hm, rfl⟩)
  have Bc : IsPreconnected (insert pole R) := Rc.subset_closure (subset_insert _ _) (insert_subset Rp subset_closure)
  have RC : z.d.f '' insert pole R ⊆ up Φ Φ.a '' C := by
    rintro _ ⟨_, rfl | ⟨m, hm, rfl⟩, rfl⟩
    · exact ⟨_, M.inC 1 ⟨M.hi.le, le_rfl⟩, by rw [up_X, E.one]; exact P.goal.symm⟩
    · obtain ⟨r, hr, rfl⟩ := xs β βσ m hm
      exact ⟨_, M.inC r ⟨hr.1, hr.2.le⟩, by rw [up_X]; exact (xe r ⟨M.lt.le.trans hr.1, hr.2⟩).symm⟩
  have e1R : e₁ ∈ insert pole R := by
    obtain ⟨u, hu, e⟩ := E.cov _ c7
    obtain ⟨r, hr, e'⟩ := c3 (mem_image_of_mem _ c6)
    have g := gW r hr
    rw [← zκ r, e', ← e, zY] at g
    have u1 : σ < u := by
      by_contra k; exact nc (M.inN u ⟨hu.1.le, not_lt.1 k⟩) g.2.1
    have u2 : β ≤ u := by
      by_contra k; exact g.2.2.2.2 u ⟨u1, not_le.1 k⟩ rfl
    refine Or.inr ⟨ρx u, xm.monotoneOn βσ ⟨u1.le, hu.2⟩ u2, ?_⟩
    exact xu u ⟨hu.1, hu.2.le⟩ _ (cl _) _ (c2 c6) (xe u ⟨u1.le, hu.2⟩) e.symm
  have z0 : ∀ v : ℝ, pt 0 ∈ realPt '' uIcc 0 v := fun v => ⟨0, left_mem_uIcc, by simp [realPt]⟩
  refine ⟨((E₀ ∪ realPt '' uIcc 0 v₀) ∪ realPt '' uIcc 0 (t.sign * ρP b)) ∪ insert pole R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine IsPreconnected.union e₁ (Or.inl (Or.inl c6)) e1R ?_ Bc
    refine IsPreconnected.union (pt 0) (Or.inr (z0 _)) (z0 _) ?_ (lc _)
    exact IsPreconnected.union (realPt v₀) c4 ⟨v₀, right_mem_uIcc, rfl⟩ c1 (lc _)
  · refine union_subset (union_subset (union_subset c2 ?_) ?_) (insert_subset pp ?_)
    · rintro _ ⟨v, -, rfl⟩; exact cl v
    · rintro _ ⟨v, -, rfl⟩; exact cl v
    · rintro _ ⟨v, -, rfl⟩; exact cl _
  · rw [image_union, image_union, image_union]
    exact union_subset (union_subset (union_subset EC (line sb c5.symm)) (line ⟨le_rfl, T.hi⟩ (pe b bI))) RC
  · exact Or.inl (Or.inr (z0 _))
  · exact Or.inr (Or.inr ⟨_, self_mem_Ici, rfl⟩)
  · exact Or.inl (Or.inr ⟨_, right_mem_uIcc, rfl⟩)
  · exact Or.inr (Or.inl rfl)

/-- **`OrderStepBox`: the order for the gate `1` at a boxed end.** -/
theorem orderStepBox : OrderStepBox := by
  intro A Φ N₀ B₀ z N C S H hz hb
  have h := hz.1
  have P := N11_4Ssa.posed (geo_of S) S.b₀ h
  have F := N11_4Ssr.facts P
  have hx := h.around.mid
  have E := ends_of hx
  obtain ⟨σ, β, M⟩ := mid_times S (got_A H (by rw [S.b₀.at_, S.b₀.prof]; exact hb)) hx
  obtain ⟨a, b, T⟩ := path_times S H hz hb
  have aI : a ∈ I := ⟨T.pos, T.lt.le.trans T.hi⟩
  have bI : b ∈ I := ⟨T.pos.trans T.lt.le, T.hi⟩
  have uz : ∀ p, up Φ Φ.a (zm Φ.a (Φ.h Φ.a) p) = p := N11_4Srd.up_zm Φ Φ.a
  have Yc : ContinuousOn (Y Φ z) I := dir_cont (N11_3Fin.run_cont _)
  have Yi : InjOn (Y Φ z) I := dir_inj hx.1.2.1
  obtain ⟨ρP, pc, pa, p1, pe, pn⟩ := path_lift P
  have σI : σ ∈ Ioo (0 : ℝ) 1 := ⟨M.pos, M.lt.trans M.hi⟩
  obtain ⟨ρx, xc, xm, x0, xe, xs, xu⟩ := mid_lift P Yc Yi E.one E.inn σI
  obtain ⟨D, d1, d2, d3, d4, d5, d6, d7⟩ := far_set S H hz hb M T pe xm xe xs xu
  set t := sd Φ with ht
  have tt : ∀ r, t.sign * (t.sign * r) = r := fun r => by rw [← mul_assoc, sign_sq, one_mul]
  have p0 : ∀ s ∈ I, 0 ≤ ρP s := fun s hs => p1 ▸ pa.antitoneOn hs I1 hs.2
  have Pc := N11_3Fin.run_cont z.P
  -- the two arcs
  have ex : arc₁ Φ 1 (key Φ z) = seg (X Φ z.x) σ β := by
    refine M.arc _ ?_
    show Φ.J₀.nearArc _ (flk Φ z.x z.y Φ.s.opp) = _
    rw [show flk Φ z.x z.y Φ.s.opp = z.x from ite_eq_right (by cases Φ.s <;> simp [Side.opp])]
  have ey : arc₂ Φ 1 (key Φ z) = seg (fun r => zm Φ.a (Φ.h Φ.a) (z.P.run r)) a b := by
    show arcY Φ _ = _
    unfold arcY
    rw [ite_eq_left hb]
    show zoomEnd _ _ z.u.1 = _
    rw [T.arc]; exact zoom_seg _ _ Pc aI bI
  obtain ⟨θ, t1, t2, t3, t4, t5, t6⟩ := seg_times (X_cont Φ z.x) (X_inj Φ hx.1.2.1) M.pos.le M.lt M.hi.le
  obtain ⟨η, n1, n2, n3, n4, n5, n6⟩ := seg_times (N11_4Sdj.zcont _ _ Pc) (N11_4Sdj.zinj Φ.a (Φ.h Φ.a) P.simple) T.pos T.lt T.hi
  have mσ : MapsTo θ I (Ico σ 1) := fun s hs => ⟨(t3 hs).1, (t3 hs).2.trans_lt M.hi⟩
  have mI : MapsTo η I I := fun s hs => mem_I aI bI (n3 hs)
  have σ1 : σ ∈ Ico σ 1 := ⟨le_rfl, σI.2⟩
  have offP : ∀ r ∈ Ioo (0 : ℝ) 1, Y Φ z r ∉ z.P.trace := fun r hr k => disjoint_left.1 P.off k (E.inn r hr)
  -- the path is seen before the middle
  have le0 : ρP 0 ≤ ρx σ := by
    by_contra k
    have k := not_le.1 k
    obtain ⟨s', hs', e⟩ := back P I0 (pe 0 I0) (t.sign * ρx σ) (by
      have k0 := x0 σ σ1
      have : t.sign = 1 ∨ t.sign = -1 := by cases t <;> simp [Side.sign]
      rcases this with c | c <;> rw [c]
      · rw [one_mul, one_mul, uIcc_of_le (k0.trans k.le)]; exact ⟨k0, k.le⟩
      · rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩)
    exact offP σ σI (by rw [← xe σ σ1, e]; exact ⟨s', hs', rfl⟩)
  show Order Φ z 1 N C _ _
  unfold Order
  rw [ex, ey, sd_eq, ← ht]
  have ge : gEnd Φ 1 = Φ.a := by unfold gEnd; exact ite_eq_right (by decide)
  rw [ge]
  refine ⟨0, 0, fun s => t.sign * ρx (θ s), fun s => t.sign * ρP (η s), ?_, ?_, ?_, D, d1, d2, d3, d4, ?_, ?_, fun _ => d7⟩
  · rw [t6 0 I0, t4]; exact M.inN σ ⟨σI.1.le, le_rfl⟩
  · rw [n6 0 I0, n4]; exact T.inN a ⟨T.pos, le_rfl⟩
  · rw [ite_eq_right (show ¬(1 : Fin 3) = 2 by decide)]
    refine ⟨⟨⟨le_rfl, one_pos⟩, continuousOn_const.mul (xc.comp t1 mσ), fun s hs => ?_, ?_, fun s hs => ?_⟩,
      ⟨⟨le_rfl, one_pos⟩, continuousOn_const.mul (pc.comp n1 mI), fun s hs => ?_, ?_, fun s hs => ?_⟩, ?_, fun r h1 h2 => ?_⟩
    · show 0 ≤ t.sign * (t.sign * _); rw [tt]; exact x0 _ (mσ hs)
    · rw [ite_eq_left rfl]; simp only [tt]
      exact fun u hu v hv huv => xm (mσ hu) (mσ hv) (t2 hu hv huv)
    · rw [t6 s hs, up_X]; exact xe _ (mσ hs)
    · show 0 ≤ t.sign * (t.sign * _); rw [tt]; exact p0 _ (mI hs)
    · rw [ite_eq_right (by decide)]; simp only [tt]
      exact fun u hu v hv huv => pa (mI hu) (mI hv) (n2 hu hv huv)
    · rw [n6 s hs, uz]; exact pe _ (mI hs)
    · simp only [tt, t4, n4]; exact (pa.antitoneOn I0 aI aI.1).trans le0
    · simp only [tt, t4, n4] at h1 h2
      set m := t.sign * r with hm
      have hr : r = t.sign * m := (tt r).symm
      rw [hr]
      rcases le_or_gt m (ρP 0) with k | k
      · obtain ⟨s, hs, e⟩ := intermediate_value_Icc' T.pos (pc.mono (Icc_subset_Icc_right aI.2)) ⟨h1, k⟩
        rw [← e, pe s ⟨hs.1, hs.2.trans aI.2⟩]
        exact ⟨_, T.inN s hs, uz _⟩
      · have nP := pn m k
        have mr : t.sign * m ∈ t.ray := ray_iff.2 ((p0 0 I0).trans_lt k)
        have nt : ∀ e : End, z.d.f (realPt (t.sign * m)) ≠ e.turn (pt 0) := fun e c => by
          rcases N11_4Sdj.end_cases Φ.i e with c' | c'
          · exact nP (by rw [c, c']; exact (show z.P.start = (endA Φ.i).turn (pt 0) from P.start) ▸ ⟨0, I0, rfl⟩)
          · have := xu 1 ⟨one_pos, le_rfl⟩ _ (N11_4Rtw.real_cl _) pole N4_5.pole_mem_closure_half (by rw [E.one, c, c']; rfl) (P.goal.trans E.one.symm)
            exact OnePoint.coe_ne_infty _ this
        rcases F.off _ nP (nt .bottom) (fun c => nt .top (c.trans N15_7.stripChart_exchange.1.2.1.symm)) with ⟨k1, -⟩ | ⟨-, k2⟩
        · exact (not_both k1 mr).elim
        · obtain ⟨u, hu, e⟩ := E.cov _ k2
          rcases le_or_gt u σ with c | c
          · exact ⟨_, M.inN u ⟨hu.1.le, c⟩, by rw [up_X, e]⟩
          · have hu' : u ∈ Ico σ 1 := ⟨c.le, hu.2⟩
            have e2 := xu u ⟨hu.1, hu.2.le⟩ _ (N11_4Rtw.real_cl _) _ (N11_4Rtw.real_cl _) (xe u hu') e.symm
            have e3 : ρx u = m := by
              have e4 : t.sign * ρx u = t.sign * m := Complex.ofReal_injective (OnePoint.coe_injective e2)
              rw [← tt (ρx u), e4, tt]
            exact absurd (xm σ1 hu' c) (not_lt.2 (e3 ▸ h2))
  · simp only [t5]; exact d5
  · simp only [n5]; exact d6

end IGBlueprint.Lib.N11_4Srf
