import IGBlueprint.Lib.N11_4TgnAlt
import IGBlueprint.Lib.N11_4TgmCls

/-! # Node 11.4, the banks of the alternative chord: sets joined by arcs

`Arcy K`: any two points of `K` are the ends of a simple arc in `K`, or equal. Images of intervals (`arcy_img`), unions (`Arcy.union`), the closing of a trimmed flank, with
and without the end point (`closing_arcy`), the wall near an end (`line_arcy`, `side_arcy`). The three pieces of the closing are those of `N11_4Tgm.closing_clo`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tgm

local notation "I" => unitInterval

/-- Any two points are joined by an arc. -/
def Arcy (K : Set Sph) : Prop := ∀ p ∈ K, ∀ q ∈ K, Wj K p q

theorem Arcy.union {A B : Set Sph} (hA : Arcy A) (hB : Arcy B) {z : Sph} (ha : z ∈ A) (hb : z ∈ B) : Arcy (A ∪ B) := by
  have sw : B ∪ A = A ∪ B := union_comm B A
  rintro p (hp | hp) q (hq | hq)
  · exact (hA p hp q hq).mono subset_union_left
  · exact (hA p hp z ha).trans (hB z hb q hq)
  · exact sw ▸ (hB p hp z hb).trans (hA z ha q hq)
  · exact (hB p hp q hq).mono subset_union_right

theorem arcy_empty : Arcy ∅ := fun _ h => h.elim

/-- An interval on a simple path. -/
theorem arcy_img {F : ℝ → Sph} {Q : Set ℝ} (hQ : OrdConnected Q) (hF : ContinuousOn F Q) (hi : InjOn F Q) : Arcy (F '' Q) := by
  have key : ∀ a ∈ Q, ∀ b ∈ Q, a ≤ b → Wj (F '' Q) (F a) (F b) := fun a ha b hb hab =>
    (wj_seg hab (hF.mono (hQ.out ha hb)) (hi.mono (hQ.out ha hb))).mono (image_mono (hQ.out ha hb))
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rcases le_total a b with h | h
  · exact key a ha b hb h
  · exact (key b hb a ha h).symm

/-! ### The closing -/

variable {J : Junction} {t : Side} {D₀ D : ℝ} {c₀ c : Curve}

/-- **The closing of a trimmed flank**, with and without the end point. -/
theorem closing_arcy (hJ : J.OK) (h : J.e.wallValue (J.p.wall t) ≠ 0) (hc : halfChord c₀) (sc : c₀.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D₀ (D₀ + (J.box .redraw).off) c₀) (hq : cutPoint J.e c ∈ cutOf J .redraw t D) :
    Arcy (closing J .redraw c₀ D₀ D t c) ∧ Arcy (closing J .redraw c₀ D₀ D t c \ {J.e.turn (pt 0)}) := by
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
  set A : Set Sph := (fun u => m (X u)) '' Icc w s with hA
  set R : Set ℝ → Set Sph := fun Q => (fun r => m (ray J.e (X w) r)) '' Q with hR
  set N : Set Sph := link P.X.B J.e (D + P.off) (m (X s)) q with hN
  have eK : closing J .redraw c₀ D₀ D t c = A ∪ R I ∪ N := by
    unfold closing
    rw [flank_some h]
    show m '' tailSet J .redraw c₀ D₀ t P ∪ link P.X.B J.e (D + P.off) (m (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish) q = _
    unfold tailSet
    rw [et, ec, (seg_ends cX I0 sI).2, (seg_ends cX sI wI).2, seg_trace cX sI wI, uIcc_of_ge ws, endRay_eq, image_union, image_image, image_image]
  have hXl : ∀ u ∈ Icc 0 s, X u ∈ J.e.near (-(5 * J.L) + J.deep D₀) := fun u hu => (dn_near _ _ _ _).1 (lv u hu)
  have hw' : X w ≠ farPt J := ((mem_near J).1 (hXl w ⟨wI.1, ws⟩)).1
  have hXg : ∀ u ∈ I, 0 < u → X u ≠ g := fun u hu h0 k => h0.ne' (frm_inj J sc hu I0 (k.trans (frm_zero hc).symm))
  have hms : m (X s) ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.v := by
    have h1 : X s ∈ P.X.gate J.e (D₀ + P.off) := gz D₀ ▸ hs
    obtain ⟨v, hv, e⟩ := h1
    refine ⟨v, hv, ?_⟩
    rw [← e, hm, dilation_dilation, ← Real.exp_add]
    congr 2; ring
  have hqs : q ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.v := by
    have h1 : q ∈ P.X.gate J.e (D + P.off) := by rw [← gz D]; exact hq
    exact h1
  have sub : Icc w s ⊆ I := Icc_subset_Icc wI.1 s1
  have pA : Arcy A := arcy_img ordConnected_Icc (cm.comp_continuousOn (cX.mono sub)) fun u hu v hv e => frm_inj J sc (sub hu) (sub hv) (im e)
  have pR : ∀ Q : Set ℝ, OrdConnected Q → Arcy (R Q) := fun Q hQ => by
    refine arcy_img hQ (cm.comp (ray_cont _ _)).continuousOn fun a _ b _ e => ?_
    have e1 : ray J.e (X w) a = ray J.e (X w) b := im e
    rw [ray_pt hw', ray_pt hw'] at e1
    have e2 := OnePoint.coe_injective (N11_4Rch.turn_inj J.e e1)
    have v0 : value (J.e.turn (X w)) ≠ 0 := fun k => hXg w wI w0 (by
      have := turn_pt J hw'
      rw [k] at this
      rw [hg, ← N11_4Tfa.turn_turn J.e (X w), this])
    exact Complex.ofReal_injective (mul_right_cancel₀ v0 e2)
  have pN : Arcy N := by
    set f : ℝ → ℝ := fun u => max (-4) (min 4 ((1 - u) * gateHeight P.X.B J.e (D + P.off) (m (X s)) + u * gateHeight P.X.B J.e (D + P.off) q)) with hf'
    have cf : Continuous f := by rw [hf']; fun_prop
    set G : ℝ → Sph := fun y => dilation (Real.exp (J.e.sign * (D + P.off))) (P.X.B.F ⟨0, y⟩) with hG
    have fr : ∀ y ∈ f '' Icc 0 1, (⟨0, y⟩ : ℂ) ∈ EndBox.frame := by
      rintro _ ⟨u, -, rfl⟩
      exact ⟨by norm_num, abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
    have e : N = G '' (f '' Icc 0 1) := by rw [image_image]; rfl
    rw [e]
    refine arcy_img (isPreconnected_Icc.image f cf.continuousOn).ordConnected ?_ fun a ha b hb k => ?_
    · refine (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp_continuousOn (hB.1.comp ?_ fr)
      have k : Continuous fun y : ℝ => ((y : ℝ) : ℂ) * Complex.I := by fun_prop
      exact (k.congr fun y => by apply Complex.ext <;> simp).continuousOn
    · have k1 := hB.2.1 (fr a ha) (fr b hb) (N6_5.dilation_inj (Real.exp_pos _).ne' k)
      exact congrArg Complex.im k1
  have n0 : m (X s) ∈ N := ⟨0, I0, linkPoint_zero hB _ _ _ hms⟩
  have a0 : m (X s) ∈ A := ⟨s, ⟨ws, le_rfl⟩, rfl⟩
  have a1 : m (X w) ∈ A := ⟨w, ⟨le_rfl, ws⟩, rfl⟩
  have r1 : ∀ Q : Set ℝ, (1 : ℝ) ∈ Q → m (X w) ∈ R Q := fun Q hQ => ⟨1, hQ, by show m (ray _ _ 1) = _; rw [ray_one]⟩
  have pp : ∀ Q : Set ℝ, OrdConnected Q → (1 : ℝ) ∈ Q → Arcy (A ∪ R Q ∪ N) := fun Q hQ h1 =>
    (pA.union (pR Q hQ) a1 (r1 Q h1)).union pN (Or.inl a0) n0
  have hNh : N ⊆ half := by
    rintro _ ⟨u, -, rfl⟩
    exact (dilP_half (Real.exp_pos _) _).2 (hB.2.2 ⟨_, N11_4F.vPoint_mem_frame _ _ _, rfl⟩)
  have gh : g ∉ half := turn_off' _
  have hm' : ∀ {p : Sph}, m p = g → p = g := fun {p} k => im (k.trans mg.symm)
  refine ⟨eK ▸ pp I ordConnected_Icc I1, ?_⟩
  have e : closing J .redraw c₀ D₀ D t c \ {g} = A ∪ R (Ioc 0 1) ∪ N := by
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
  rw [e]
  exact pp _ ordConnected_Ioc ⟨zero_lt_one, le_rfl⟩

/-! ### The wall near an end -/

theorem tl_cont (e : End) : Continuous fun y : ℝ => e.turn (realPt y) :=
  (continuous_turn e).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem tl_inj (e : End) : Function.Injective fun y : ℝ => e.turn (realPt y) := fun _ _ h =>
  Complex.ofReal_injective (OnePoint.coe_injective (N11_4Rch.turn_inj e h))

theorem tl_near (J : Junction) (d y : ℝ) : J.e.turn (realPt y) ∈ J.e.near d ↔ |y| < Real.exp (-d) := by
  have h : rad J (J.e.turn (realPt y)) = |y| := by
    unfold rad; rw [N11_4Tfa.turn_turn]
    show ‖((y : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [mem_near, h]
  exact and_iff_right fun k => OnePoint.coe_ne_infty _ (N11_4Rch.turn_inj J.e k)

/-- The wall near an end. -/
theorem line_eq (J : Junction) (d : ℝ) : (closure half \ half) ∩ J.e.near d = (fun y : ℝ => J.e.turn (realPt y)) '' {y | |y| < Real.exp (-d)} := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hp : p ≠ farPt J := ((mem_near J).1 h3).1
    have e1 := turn_pt J hp
    have h4 : J.e.turn p ∈ closure half := turn_cl h1
    have h5 : J.e.turn p ∉ half := fun k => h2 ((N11_4F.turn_mem_half J.e p).1 k)
    rw [e1] at h4 h5
    have h6 : 0 ≤ (value (J.e.turn p)).im := im_nonneg_of_mem_closure_half h4
    have h7 : ¬ 0 < (value (J.e.turn p)).im := fun k => h5 ⟨_, k, rfl⟩
    have e2 : J.e.turn (realPt (value (J.e.turn p)).re) = p := by
      rw [← N11_4Tfa.turn_turn J.e p]
      congr 1
      rw [N11_4Tfa.turn_turn, e1]
      exact congrArg pt (Complex.ext rfl (by simpa using (le_antisymm (not_lt.1 h7) h6).symm))
    exact ⟨_, (tl_near J d _).1 (e2.symm ▸ h3), e2⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨turn_cl (N9_8.realPt_mem_closure_half y), fun k => N7_3Fin.realPt_not_half y ((N11_4F.turn_mem_half _ _).1 k)⟩, (tl_near J d y).2 hy⟩

theorem abs_ord (B : ℝ) : OrdConnected {y : ℝ | |y| < B} := by
  have : {y : ℝ | |y| < B} = Ioo (-B) B := by ext y; exact abs_lt (a := y) (b := B)
  rw [this]; exact ordConnected_Ioo

theorem line_arcy (J : Junction) (d : ℝ) : Arcy ((closure half \ half) ∩ J.e.near d) := by
  rw [line_eq]
  exact arcy_img (abs_ord _) (tl_cont _).continuousOn (tl_inj _).injOn

/-- A point of the line on one side, in the turned coordinates. -/
theorem side_iff (e : End) (t : Side) : ∃ t' : Side, ∀ y : ℝ, e.turn (realPt y) ∈ closure t.physicalRay ↔ 0 ≤ t'.sign * y := by
  have key : ∀ y : ℝ, realPt y ∈ closure t.physicalRay ↔ 0 ≤ t.sign * y := fun y => by
    constructor
    · intro h
      rcases ray_cases h with k | ⟨z, hz, k⟩
      · exact absurd k (OnePoint.coe_ne_infty _)
      · have : y = t.sign * z := Complex.ofReal_injective (OnePoint.coe_injective k)
        rw [this, ← mul_assoc, sq_sign, one_mul]; exact hz
    · intro h
      have := ray_in t h
      rwa [← mul_assoc, sq_sign, one_mul] at this
  cases e
  · exact ⟨t, key⟩
  · refine ⟨t.opp, fun y => ?_⟩
    show exchange (realPt y) ∈ _ ↔ _
    by_cases h : y = 0
    · subst h
      rw [N7_3Fin.realPt_zero, N33_1Fin.exchange_zero, mul_zero]
      exact ⟨fun _ => le_rfl, fun _ => ChartChoice.pole_mem_closure_ray t⟩
    · rw [DefectA03.exchange_realPt h, key]
      have h2 : 0 < y * y := mul_self_pos.2 h
      have e1 : t.sign * -y⁻¹ = (t.opp.sign * y) / (y * y) := by
        cases t <;> simp only [Side.opp, Side.sign] <;> field_simp
      rw [e1, div_nonneg_iff]
      constructor
      · rintro (h | h)
        exacts [h.1, absurd h.2 (not_le.2 h2)]
      · exact fun h => Or.inl ⟨h, h2.le⟩

/-- The wall of one side near an end. -/
theorem side_arcy (J : Junction) (t : Side) (d : ℝ) : Arcy (closure t.physicalRay ∩ J.e.near d) := by
  obtain ⟨t', ht⟩ := side_iff J.e t
  have hl : closure t.physicalRay ⊆ closure half \ half := fun p hp => by
    rcases ray_cases hp with rfl | ⟨y, -, rfl⟩
    · exact ⟨N17_2Chart.pole_mem, N17_2Comp.pole_not_mem_half⟩
    · exact ⟨N9_8.realPt_mem_closure_half _, N7_3Fin.realPt_not_half _⟩
  have e : closure t.physicalRay ∩ J.e.near d = (fun y : ℝ => J.e.turn (realPt y)) '' ({y | |y| < Real.exp (-d)} ∩ {y | 0 ≤ t'.sign * y}) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (line_eq J d).subset ⟨hl h1, h2⟩
      obtain ⟨y, hy, rfl⟩ := h3
      exact ⟨y, ⟨hy, (ht y).1 h1⟩, rfl⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨(ht y).2 h2, (tl_near J d y).2 h1⟩
  rw [e]
  refine arcy_img ((abs_ord _).inter ⟨fun a ha b hb y hy => ?_⟩) (tl_cont _).continuousOn (tl_inj _).injOn
  have ha' : 0 ≤ t'.sign * a := ha
  have hb' : 0 ≤ t'.sign * b := hb
  show 0 ≤ t'.sign * y
  cases t' <;> simp only [Side.sign] at ha' hb' ⊢ <;> linarith [hy.1, hy.2]

end IGBlueprint.Lib.N11_4Tgn
