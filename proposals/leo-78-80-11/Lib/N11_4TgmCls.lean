import IGBlueprint.Lib.N11_4TgmTal

/-! # Node 11.4, `TrimLaneStep`: a closing, and the wall where there is no shield

`Clo J D K q`: a compact set `K` in the window `6L` of the end of `J` and in the closed half plane, which contains the end point; `K` is connected, `K` without the end point is
path connected, and both contain `q`. `closing_clo`: the closing of a trimmed flank is such a set, `q` the point at which it is glued on. `wal_clo`: so is the wall up to the level `5L`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa

local notation "I" => unitInterval

structure Clo (J : Junction) (D : ℝ) (K : Set Sph) (q : Sph) : Prop where
  comp : IsCompact K
  win : K ⊆ win J D 6
  half : K ⊆ closure half
  tip : J.e.turn (pt 0) ∈ K
  path : IsPreconnected K
  punct : IsPathConnected (K \ {J.e.turn (pt 0)})
  mem : q ∈ K
  ne : q ≠ J.e.turn (pt 0)

variable {J : Junction} {t : Side} {D₀ D : ℝ} {c₀ c : Curve}

theorem up_shift (J : Junction) (D₀ D : ℝ) (p : Sph) : dn J D (dilation (Real.exp (J.e.sign * (D - D₀))) p) = dn J D₀ p := by
  unfold dn
  rw [dilation_dilation, ← Real.exp_add]
  congr 2
  unfold Junction.deep; ring

theorem turn_off' (e : End) : e.turn (pt 0) ∉ IGBlueprint.half := fun k => (N7_3Fin.realPt_zero ▸ N7_3Fin.realPt_not_half 0 : pt 0 ∉ IGBlueprint.half) ((N11_4F.turn_mem_half _ _).1 k)

theorem img_path {F : ℝ → Sph} {Q : Set ℝ} (hF : ContinuousOn F Q) (hQ : IsPathConnected Q) : IsPathConnected (F '' Q) := hQ.image' hF

/-- **The closing of a trimmed flank with a shield.** -/
theorem closing_clo (hJ : J.OK) (h : J.e.wallValue (J.p.wall t) ≠ 0) (hc : halfChord c₀) (sc : c₀.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D₀ (D₀ + (J.box .redraw).off) c₀) (hq : cutPoint J.e c ∈ cutOf J .redraw t D) :
    Clo J D (closing J .redraw c₀ D₀ D t c) (cutPoint J.e c) := by
  have hL := hJ.pos
  obtain ⟨s, w, w0, ws, s1, lv, hs, ec, et⟩ := tail_eq hJ h hc sc hf
  have sI : s ∈ I := ⟨w0.le.trans ws, s1⟩
  have wI : w ∈ I := ⟨w0.le, ws.trans s1⟩
  set g : Sph := J.e.turn (pt 0) with hg
  set X := frm J c₀ with hX
  have cX : ContinuousOn X I := frm_cont J c₀
  set m : SphereMap := dilation (Real.exp (J.e.sign * (D - D₀))) with hm
  have cm : Continuous m := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have im : Function.Injective m := N6_5.dilation_inj (Real.exp_pos _).ne'
  have mg : m g = g := dilation_turn_zero _ _
  set P : Piece := J.edgePiece t with hP
  have hB : P.X.B.valid := (hJ.valid.2.1 J.h t h).1
  set q : Sph := cutPoint J.e c with hq'
  have gz : ∀ D, cutOf J .redraw t D = P.X.gate J.e (D + P.off) := fun D => by unfold cutOf; rw [flank_some h]
  -- the three pieces
  set A : Set Sph := (fun u => m (X u)) '' Icc w s with hA
  set R : Set ℝ → Set Sph := fun Q => (fun r => m (ray J.e (X w) r)) '' Q with hR
  set N : Set Sph := link P.X.B J.e (D + P.off) (m (X s)) q with hN
  have eK : closing J .redraw c₀ D₀ D t c = A ∪ R I ∪ N := by
    unfold closing
    rw [flank_some h]
    show m '' tailSet J .redraw c₀ D₀ t P ∪ link P.X.B J.e (D + P.off) (m (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish) q = _
    unfold tailSet
    rw [et, ec, (seg_ends cX I0 sI).2, (seg_ends cX sI wI).2, seg_trace cX sI wI, uIcc_of_ge ws, endRay_eq, image_union, image_image, image_image]
  have pA : IsPathConnected A := img_path (cm.comp_continuousOn (cX.mono (Icc_subset_Icc wI.1 s1))) ((convex_Icc w s).isPathConnected (nonempty_Icc.2 ws))
  have pR : ∀ Q : Set ℝ, IsPathConnected Q → IsPathConnected (R Q) := fun Q hQ => img_path (cm.comp (ray_cont _ _)).continuousOn hQ
  have pN : IsPathConnected N := img_path (continuous_linkPoint hB _ _ _ _).continuousOn ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  have hms : m (X s) ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.v := by
    have h1 : X s ∈ P.X.gate J.e (D₀ + P.off) := gz D₀ ▸ hs
    obtain ⟨v, hv, e⟩ := h1
    refine ⟨v, hv, ?_⟩
    rw [← e, hm, dilation_dilation, ← Real.exp_add]
    congr 2; ring
  have hqs : q ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.v := by
    have h1 : q ∈ P.X.gate J.e (D + P.off) := by rw [← gz D]; exact hq
    exact h1
  have n0 : m (X s) ∈ N := ⟨0, I0, linkPoint_zero hB _ _ _ hms⟩
  have n1 : q ∈ N := ⟨1, I1, linkPoint_one hB _ _ _ hqs⟩
  have a0 : m (X s) ∈ A := ⟨s, ⟨ws, le_rfl⟩, rfl⟩
  have a1 : ∀ Q : Set ℝ, (1 : ℝ) ∈ Q → (A ∩ R Q).Nonempty := fun Q hQ => ⟨m (X w), ⟨w, ⟨le_rfl, ws⟩, rfl⟩, 1, hQ, by show m (ray _ _ 1) = _; rw [ray_one]⟩
  have pp : ∀ Q : Set ℝ, IsPathConnected Q → (1 : ℝ) ∈ Q → IsPathConnected (A ∪ R Q ∪ N) := fun Q hQ h1 =>
    (pA.union (pR Q hQ) (a1 Q h1)).union pN ⟨m (X s), Or.inl a0, n0⟩
  -- places
  have hXl : ∀ u ∈ Icc 0 s, X u ∈ J.e.near (-(5 * J.L) + J.deep D₀) := fun u hu => (dn_near _ _ _ _).1 (lv u hu)
  have toW : ∀ p, p ∈ J.e.near (-(5 * J.L) + J.deep D₀) → m p ∈ win J D 6 := fun p hp => by
    refine win_mono hL (by norm_num : (5 : ℝ) ≤ 6) (mem_win.2 ?_)
    rw [hm, up_shift]; exact (dn_near _ _ _ _).2 hp
  have hw' : X w ≠ farPt J := ((mem_near J).1 (hXl w ⟨wI.1, ws⟩)).1
  have hXh : ∀ u ∈ I, X u ∈ closure half := fun u hu => hc.2.2 ⟨_, dir_mem J hu, rfl⟩
  have hXg : ∀ u ∈ I, 0 < u → X u ≠ g := fun u hu h0 k => h0.ne' (frm_inj J sc hu I0 (k.trans (frm_zero hc).symm))
  have hNa : N ⊆ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.area := by
    rintro _ ⟨u, -, rfl⟩
    exact ⟨_, ⟨_, N11_4F.vPoint_mem_frame _ _ _, rfl⟩, rfl⟩
  have hNh : N ⊆ half := fun p hp => by
    obtain ⟨v, hv, rfl⟩ := hNa hp
    exact (dilP_half (Real.exp_pos _) v).2 (hB.2.2 hv)
  have gh : g ∉ half := turn_off' _
  have hm' : ∀ {p : Sph}, m p = g → p = g := fun {p} k => im (k.trans mg.symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k => gh (by rw [hg, ← k]; exact hNh n1)⟩
  · rw [eK]
    exact ((isCompact_Icc.image_of_continuousOn (cm.comp_continuousOn (cX.mono (Icc_subset_Icc wI.1 s1)))).union
      (isCompact_Icc.image (cm.comp (ray_cont _ _)))).union (isCompact_Icc.image (continuous_linkPoint hB _ _ _ _))
  · rw [eK]
    rintro p ((⟨u, hu, rfl⟩ | ⟨r, hr, rfl⟩) | hp)
    · exact toW _ (hXl u ⟨wI.1.trans hu.1, hu.2⟩)
    · exact toW _ (ray_near (hXl w ⟨wI.1, ws⟩) hr)
    · obtain ⟨v, hv, rfl⟩ := hNa hp
      refine mem_win.2 ?_
      have : dn J D (dilation (Real.exp (J.e.sign * (D + P.off))) v) = v := dn_up J D v
      rw [this]
      exact band_sub J.e (by linarith) ((hJ.valid.2.1 J.h t h).2.1 hv)
  · rw [eK]
    rintro p ((⟨u, hu, rfl⟩ | ⟨r, hr, rfl⟩) | hp)
    · exact N11_4Tff.dil_cl (Real.exp_pos _) (hXh u ⟨wI.1.trans hu.1, hu.2.trans s1⟩)
    · exact N11_4Tff.dil_cl (Real.exp_pos _) (ray_half (hXh w wI) hw' hr.1)
    · exact subset_closure (hNh hp)
  · rw [eK]
    exact Or.inl (Or.inr ⟨0, I0, by show m (ray _ _ 0) = g; rw [ray_zero hw']; exact mg⟩)
  · rw [eK]; refine IsConnected.isPreconnected (IsPathConnected.isConnected ?_); exact pp I ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)) I1
  · have e : closing J .redraw c₀ D₀ D t c \ {g} = A ∪ R (Ioc 0 1) ∪ N := by
      rw [eK]
      ext p
      constructor
      · rintro ⟨(hp | ⟨r, hr, rfl⟩) | hp, hn⟩
        · exact Or.inl (Or.inl hp)
        · refine Or.inl (Or.inr ⟨r, ⟨hr.1.lt_of_ne fun k => hn ?_, hr.2⟩, rfl⟩)
          show m (ray _ _ r) = g
          rw [← k, ray_zero hw']; exact mg
        · exact Or.inr hp
      · rintro ((⟨u, hu, rfl⟩ | ⟨r, hr, rfl⟩) | hp)
        · exact ⟨Or.inl (Or.inl ⟨u, hu, rfl⟩), fun k => hXg u ⟨wI.1.trans hu.1, hu.2.trans s1⟩ (w0.trans_le hu.1) (hm' k)⟩
        · exact ⟨Or.inl (Or.inr ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩), fun k => ray_ne hw' (hXg w wI w0) hr.1 (hm' k)⟩
        · exact ⟨Or.inr hp, fun k => gh (k ▸ hNh hp)⟩
    rw [e]; exact pp _ ((convex_Ioc (0 : ℝ) 1).isPathConnected ⟨1, zero_lt_one, le_rfl⟩) ⟨zero_lt_one, le_rfl⟩
  · rw [eK]; exact Or.inr n1

/-! ### The wall -/

/-- The wall on the side `t` up to the level `5L`. -/
def wal (J : Junction) (D : ℝ) (t : Side) : Set Sph := closure t.physicalRay ∩ dn J D ⁻¹' cap J 5

theorem wal_closed (J : Junction) (D : ℝ) (t : Side) : IsClosed (wal J D t) :=
  isClosed_closure.inter ((cap_closed J 5).preimage (N17_2Rev.continuous_dilation (Real.exp_pos _)))

theorem sq_sign (t : Side) : t.sign * t.sign = 1 := by cases t <;> norm_num [Side.sign]

theorem ray_cases {t : Side} {p : Sph} (hp : p ∈ closure t.physicalRay) : p = pole ∨ ∃ y : ℝ, 0 ≤ y ∧ p = realPt (t.sign * y) := by
  rcases N14_1.closure_physicalRay t hp with h | ⟨x, hx, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨t.sign * x, hx, ?_⟩
    rw [← h, ← mul_assoc, sq_sign, one_mul]

theorem ray_in (t : Side) {y : ℝ} (hy : 0 ≤ y) : realPt (t.sign * y) ∈ closure t.physicalRay :=
  by
  rcases hy.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact ChartChoice.zero_mem_closure_ray t
  · exact subset_closure ⟨_, by show 0 < t.sign * (t.sign * y); rw [← mul_assoc, sq_sign, one_mul]; exact h, rfl⟩

theorem line_cont (t : Side) : Continuous fun y : ℝ => realPt (t.sign * y) :=
  OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

theorem dn_line (J : Junction) (D : ℝ) (t : Side) (y : ℝ) :
    dn J D (realPt (t.sign * y)) = pt ((Real.exp (-(J.e.sign * J.deep D)) * (t.sign * y) : ℝ) : ℂ) := by
  show pt (((Real.exp _ : ℝ) : ℂ) * ((t.sign * y : ℝ) : ℂ)) = _
  rw [← Complex.ofReal_mul]

theorem abs_line (t : Side) {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) : ‖((b * (t.sign * y) : ℝ) : ℂ)‖ = b * y := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hb, abs_of_nonneg hy]
  have : |t.sign| = 1 := by cases t <;> norm_num [Side.sign]
  rw [this, one_mul]

/-- The wall at the lower end. -/
theorem wal_bottom (he : J.e = .bottom) (D : ℝ) (t : Side) : ∃ B : ℝ, 0 < B ∧ wal J D t = (fun y : ℝ => realPt (t.sign * y)) '' Icc 0 B := by
  have hb := Real.exp_pos (-(J.e.sign * J.deep D))
  have hB := Real.exp_pos (5 * J.L)
  have ht : ∀ p, J.e.turn p = p := fun p => by rw [he]; rfl
  have key : ∀ y : ℝ, 0 ≤ y → (dn J D (realPt (t.sign * y)) ∈ cap J 5 ↔ y ≤ Real.exp (5 * J.L) / Real.exp (-(J.e.sign * J.deep D))) := fun y hy => by
    rw [le_div_iff₀ hb, mul_comm y, ← abs_line t hb hy, dn_line]
    refine ⟨fun h => ?_, fun h => ⟨fun k => ?_, ?_⟩⟩
    · have := h.2; unfold rad at this; rw [ht] at this; exact this
    · unfold farPt at k; rw [ht] at k; exact OnePoint.coe_ne_infty _ k
    · unfold rad; rw [ht]; exact h
  refine ⟨_, div_pos hB hb, Set.ext fun p => ⟨fun hp => ?_, ?_⟩⟩
  · rcases ray_cases hp.1 with rfl | ⟨y, hy, rfl⟩
    · refine absurd ?_ (show dn J D pole ∈ cap J 5 from hp.2).1
      unfold farPt; rw [ht]; rfl
    · exact ⟨y, ⟨hy, (key y hy).1 hp.2⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨ray_in t hy.1, (key y hy.1).2 hy.2⟩

/-- The wall at the upper end. -/
theorem wal_top (he : J.e = .top) (D : ℝ) (t : Side) : ∃ B : ℝ, 0 < B ∧ wal J D t = insert pole ((fun y : ℝ => realPt (t.sign * y)) '' Ici B) := by
  have hb := Real.exp_pos (-(J.e.sign * J.deep D))
  have hB := Real.exp_pos (5 * J.L)
  have ht : ∀ p, J.e.turn p = exchange p := fun p => by rw [he]; rfl
  have ep : exchange pole = pt 0 := by have := N3_2.exchange_exchange (pt 0); rwa [N17_2Ends.exchange_pt_zero] at this
  have key : ∀ y : ℝ, 0 ≤ y → (dn J D (realPt (t.sign * y)) ∈ cap J 5 ↔ (Real.exp (-(J.e.sign * J.deep D)) * Real.exp (5 * J.L))⁻¹ ≤ y) := fun y hy => by
    rcases hy.eq_or_lt with h | h
    · refine ⟨fun k => absurd ?_ k.1, fun k => absurd k (not_le.2 (h ▸ inv_pos.2 (mul_pos hb hB)))⟩
      rw [dn_line, ← h, mul_zero, mul_zero]
      unfold farPt; rw [ht, ep]; rfl
    · have n0 : ((Real.exp (-(J.e.sign * J.deep D)) * (t.sign * y) : ℝ) : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [abs_line t hb hy]; exact mul_pos hb h)
      have r0 : rad J (dn J D (realPt (t.sign * y))) = (Real.exp (-(J.e.sign * J.deep D)) * y)⁻¹ := by
        unfold rad
        rw [dn_line, ht, N11_4F.exchange_pt n0]
        show ‖-(_ : ℂ)⁻¹‖ = _
        rw [norm_neg, norm_inv, abs_line t hb hy]
      have f0 : dn J D (realPt (t.sign * y)) ≠ farPt J := fun k => by
        unfold farPt at k; rw [ht, ep, dn_line] at k; exact n0 (OnePoint.coe_injective k)
      have e1 : dn J D (realPt (t.sign * y)) ∈ cap J 5 ↔ (Real.exp (-(J.e.sign * J.deep D)) * y)⁻¹ ≤ Real.exp (5 * J.L) := ⟨fun k => r0 ▸ k.2, fun k => ⟨f0, r0.symm ▸ k⟩⟩
      rw [e1, inv_le_comm₀ (mul_pos hb h) hB, mul_inv, ← div_eq_mul_inv, div_le_iff₀ hB |>.trans Iff.rfl]
      rw [inv_le_iff_one_le_mul₀ hB, inv_le_iff_one_le_mul₀ hb]
      constructor <;> intro k <;> nlinarith
  refine ⟨_, inv_pos.2 (mul_pos hb hB), Set.ext fun p => ⟨fun hp => ?_, ?_⟩⟩
  · rcases ray_cases hp.1 with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, (key y hy).1 hp.2, rfl⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · refine ⟨ChartChoice.pole_mem_closure_ray t, ?_, ?_⟩
      · show pole ≠ farPt J
        unfold farPt; rw [ht, ep]; exact (OnePoint.coe_ne_infty _).symm
      · show ‖value (J.e.turn pole)‖ ≤ _
        rw [ht, ep]; show ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; exact hB.le
    · have y0 : 0 ≤ y := (inv_pos.2 (mul_pos hb hB)).le.trans hy
      exact ⟨ray_in t y0, (key y y0).2 hy⟩

/-- **The wall as a closing.** -/
theorem wal_clo (hL : 0 < J.L) {q : Sph} (hq : q ∈ wal J D t) (hn : q ≠ J.e.turn (pt 0)) : Clo J D (wal J D t) q := by
  have hF := line_cont t
  have cl : wal J D t ⊆ closure half := fun p hp => by
    rcases ray_cases hp.1 with rfl | ⟨y, -, rfl⟩
    · exact N17_2Chart.pole_mem
    · exact N9_8.realPt_mem_closure_half _
  have wn : wal J D t ⊆ win J D 6 := fun p hp => mem_win.2 (cap_lev hL (by norm_num) hp.2)
  have cc : IsCompact (wal J D t) := (wal_closed J D t).isCompact
  have r0 : ∀ y : ℝ, realPt (t.sign * y) = pt 0 → y = 0 := fun y k => by
    have h1 := Complex.ofReal_eq_zero.1 (OnePoint.coe_injective k)
    exact (mul_eq_zero.1 h1).resolve_left (by cases t <;> norm_num [Side.sign])
  cases he : J.e with
  | bottom =>
    obtain ⟨B, hB, e⟩ := wal_bottom he D t
    have e0 : J.e.turn (pt 0) = realPt (t.sign * 0) := by rw [he, mul_zero]; rfl
    have ep : wal J D t \ {J.e.turn (pt 0)} = (fun y : ℝ => realPt (t.sign * y)) '' Ioc 0 B := by
      rw [e]; ext p; constructor
      · rintro ⟨⟨y, hy, rfl⟩, k⟩
        exact ⟨y, ⟨hy.1.lt_of_ne fun h => k (by rw [e0, ← h]; rfl), hy.2⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨y, ⟨hy.1.le, hy.2⟩, rfl⟩, fun k => hy.1.ne' (r0 y ?_)⟩
        have k' : realPt (t.sign * y) = J.e.turn (pt 0) := k
        rw [k', he]; rfl
    refine ⟨cc, wn, cl, ?_, ?_, ?_, hq, hn⟩
    · rw [e, e0]; exact ⟨0, ⟨le_rfl, hB.le⟩, rfl⟩
    · rw [e]; exact (img_path hF.continuousOn ((convex_Icc (0 : ℝ) B).isPathConnected (nonempty_Icc.2 hB.le))).isConnected.isPreconnected
    · rw [ep]; exact img_path hF.continuousOn ((convex_Ioc (0 : ℝ) B).isPathConnected ⟨B, hB, le_rfl⟩)
  | top =>
    obtain ⟨B, hB, e⟩ := wal_top he D t
    have e0 : J.e.turn (pt 0) = pole := by rw [he]; exact N17_2Ends.exchange_pt_zero
    have ep : wal J D t \ {J.e.turn (pt 0)} = (fun y : ℝ => realPt (t.sign * y)) '' Ici B := by
      rw [e, e0]
      ext p; constructor
      · rintro ⟨h | h, k⟩
        · exact absurd h k
        · exact h
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Or.inr ⟨y, hy, rfl⟩, OnePoint.coe_ne_infty _⟩
    have pc : IsPathConnected ((fun y : ℝ => realPt (t.sign * y)) '' Ici B) := img_path hF.continuousOn ((convex_Ici B).isPathConnected ⟨B, self_mem_Ici⟩)
    refine ⟨cc, wn, cl, ?_, ?_, ?_, hq, hn⟩
    · rw [e, e0]; exact Or.inl rfl
    · rw [e]
      refine pc.isConnected.isPreconnected.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
      exact mem_closure_of_tendsto (N10_7Fin.far_pole t) ((eventually_ge_atTop B).mono fun y hy => ⟨y, hy, rfl⟩)
    · rw [ep]; exact pc

end IGBlueprint.Lib.N11_4Tgm
