import IGBlueprint.Lib.N11_4TfaDefs
import IGBlueprint.Lib.N11_4TfcCrv
import IGBlueprint.Lib.N11_4TfcLin

/-! # Node 11.4, the third gate: the domain of the flanks in the plane

The coordinate `T p = J.e.turn p` brings the end to `0`; the levels up to `a L` become the disc of radius `exp (a L)`. `Fl`: a pair of flanks with
the times `t8`, `t11` of the first visits of the levels `8L` and `11L`. Its paths `cv` form a `Two` (`Fl.two`), its domain is `Do` (`Fl.dom_eq`). -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa
open IGBlueprint.Lib.SphereRiemann (LocConn)
open IGBlueprint.Lib.N11_4F (turnHomeo turn_mem_half near_eq_preimage closure_near_subset isOpen_near)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off on_line)

theorem tt (e : End) (p : Sph) : e.turn (e.turn p) = p := (turnHomeo e).symm_apply_apply p

theorem tcont (e : End) : Continuous e.turn := (turnHomeo e).continuous

theorem tinj (e : End) {p q : Sph} (h : e.turn p = e.turn q) : p = q := (turnHomeo e).injective h

theorem mem_lev {J : Junction} {a : ℝ} {p : Sph} : p ∈ lev J a ↔ ∃ z, J.e.turn p = pt z ∧ ‖z‖ < Real.exp (a * J.L) := by
  rw [lev, near_eq_preimage, neg_neg]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨z, e.symm, mem_ball_zero_iff.1 hz⟩, fun ⟨z, e, hz⟩ => ⟨z, mem_ball_zero_iff.2 hz, e.symm⟩⟩

theorem mem_clev {J : Junction} {a : ℝ} {p : Sph} : p ∈ closure (lev J a) ↔ ∃ z, J.e.turn p = pt z ∧ ‖z‖ ≤ Real.exp (a * J.L) := by
  constructor
  · intro h
    obtain ⟨z, hz, e⟩ := closure_near_subset J.e _ h
    rw [neg_neg] at hz
    exact ⟨z, e.symm, mem_closedBall_zero_iff.1 hz⟩
  · rintro ⟨z, e, hz⟩
    have h1 : z ∈ closure (Metric.ball (0 : ℂ) (Real.exp (a * J.L))) := by
      rw [closure_ball _ (Real.exp_pos _).ne']; exact mem_closedBall_zero_iff.2 hz
    have h2 : Continuous fun w => J.e.turn (pt w) := (tcont _).comp pt_cont
    have h3 := map_mem_closure (t := lev J a) h2 h1 fun w hw => mem_lev.2 ⟨w, tt _ _, mem_ball_zero_iff.1 hw⟩
    have h4 : J.e.turn (pt z) = p := by rw [← e, tt]
    exact h4 ▸ h3

theorem lev_mono {J : Junction} (hL : 0 < J.L) {a a' : ℝ} (h : a ≤ a') : lev J a ⊆ lev J a' := fun _ hp => by
  obtain ⟨z, e, hz⟩ := mem_lev.1 hp
  exact mem_lev.2 ⟨z, e, hz.trans_le (Real.exp_le_exp.2 (by nlinarith))⟩

/-- The first time at which a curve leaves the levels up to `a L`. -/
theorem exit_time {J : Junction} {a : ℝ} {c : Curve} (h0 : c.start = endPt J) (h1 : c.finish ∉ lev J a) :
    ∃ t ∈ Ioc (0 : ℝ) 1, c.run t ∉ lev J a ∧ c.run t ∈ closure (lev J a) ∧ ∀ u ∈ Ico 0 t, c.run u ∈ lev J a := by
  have hc := N1_2.continuousOn_run c
  have ho : IsOpen (lev J a) := isOpen_near _ _
  set S : Set ℝ := Icc 0 1 ∩ c.run ⁻¹' (lev J a)ᶜ with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc ho.isClosed_compl) inter_subset_left
  have hm := hSc.sInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hlt : ∀ u ∈ Ico 0 (sInf S), c.run u ∈ lev J a := fun u hu => by
    by_contra h
    exact absurd (csInf_le hSc.bddBelow ⟨⟨hu.1, hu.2.le.trans hm.1.2⟩, h⟩) (not_le.2 hu.2)
  have hpos : 0 < sInf S := by
    refine lt_of_le_of_ne hm.1.1 fun h => hm.2 ?_
    rw [← h, show c.run 0 = endPt J from h0]
    exact mem_lev.2 ⟨0, tt _ _, by rw [norm_zero]; exact Real.exp_pos _⟩
  refine ⟨sInf S, ⟨hpos, hm.1.2⟩, hm.2, ?_, hlt⟩
  have h2 := ((hc _ hm.1).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hm.1.2) : Ico 0 (sInf S) ⊆ Icc 0 1)).mem_closure_image
    (by rw [closure_Ico hpos.ne]; exact ⟨hm.1.1, le_rfl⟩)
  exact closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact hlt u hu) h2

/-- The two flanks with their times. -/
structure Fl (J : Junction) (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ) (g : Side → Curve) (t8 t11 : Side → ℝ) : Prop where
  L : 0 < J.L
  fat : Fat J N Q
  flk : Flk J N Q ε g
  meet : Meet J g
  mem8 : ∀ s, t8 s ∈ Ioo (0 : ℝ) 1
  mem11 : ∀ s, t11 s ∈ Ioo (t8 s) 1
  out8 : ∀ s, (on J g s).run (t8 s) ∉ lev J 8
  cl8 : ∀ s, (on J g s).run (t8 s) ∈ closure (lev J 8)
  in8 : ∀ s, ∀ u ∈ Ico 0 (t8 s), (on J g s).run u ∈ lev J 8
  out11 : ∀ s, (on J g s).run (t11 s) ∉ lev J 11
  cl11 : ∀ s, (on J g s).run (t11 s) ∈ closure (lev J 11)
  in11 : ∀ s, ∀ u ∈ Ico 0 (t11 s), (on J g s).run u ∈ lev J 11

theorem clev_lev {J : Junction} (hL : 0 < J.L) {a a' : ℝ} (h : a < a') : closure (lev J a) ⊆ lev J a' := fun _ hp => by
  obtain ⟨z, e, hz⟩ := mem_clev.1 hp
  exact mem_lev.2 ⟨z, e, hz.trans_lt (Real.exp_lt_exp.2 (by nlinarith))⟩

theorem fin_off {J : Junction} (hL : 0 < J.L) {c : Curve} (h : c.finish ∈ extendedLevel J.e (-(20 * J.L))) {a : ℝ} (ha : a ≤ 20) : c.finish ∉ lev J a :=
  fun k => N11_4Arv.level_off h (lev_mono hL ha k)

theorem exists_fl {J : Junction} (hL : 0 < J.L) {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {g : Side → Curve} (hF : Fat J N Q) (hg : Flk J N Q ε g)
    (hm : Meet J g) : ∃ t8 t11, Fl J N Q ε g t8 t11 := by
  have h8 := fun s => exit_time (hg.start (departSide J.e s)) (fin_off hL (hg.finish (departSide J.e s)) (by norm_num : (8 : ℝ) ≤ 20))
  have h11 := fun s => exit_time (hg.start (departSide J.e s)) (fin_off hL (hg.finish (departSide J.e s)) (by norm_num : (11 : ℝ) ≤ 20))
  choose t8 a1 a2 a3 a4 using h8
  choose t11 b1 b2 b3 b4 using h11
  have lt1 : ∀ s, t11 s < 1 := fun s => lt_of_le_of_ne (b1 s).2 fun e => by
    have := clev_lev hL (by norm_num : (11 : ℝ) < 20) (b3 s)
    rw [e] at this
    exact fin_off hL (hg.finish (departSide J.e s)) le_rfl this
  have lt2 : ∀ s, t8 s < t11 s := fun s => by
    by_contra h
    rcases (not_lt.1 h).eq_or_lt with e | h
    · exact b2 s (e ▸ clev_lev hL (by norm_num : (8 : ℝ) < 11) (a3 s))
    · exact b2 s (lev_mono hL (by norm_num) (a4 s _ ⟨(b1 s).1.le, h⟩))
  exact ⟨t8, t11, hL, hF, hg, hm, fun s => ⟨(a1 s).1, (lt2 s).trans (lt1 s)⟩, fun s => ⟨lt2 s, lt1 s⟩, a2, a3, a4, b2, b3, b4⟩

/-- The flank on the side `s` in the plane. -/
def cv (J : Junction) (g : Side → Curve) (s : Side) (u : ℝ) : ℂ := value (J.e.turn ((on J g s).run u))
/-- The fixed set in the plane. -/
def pn (J : Junction) (N : Set Sph) : Set ℂ := {z | J.e.turn (pt z) ∈ N}

theorem turn_base (J : Junction) : J.e.turn (pt (basePt J)) = pt ((Real.exp (21 * J.L) : ℂ) * Complex.I) := by
  unfold basePt
  cases J.e with
  | bottom => simp only [End.turn, End.sign, ite_eq_left, id]; norm_num
  | top =>
    show exchange (pt _) = _
    have h : (Real.exp (-(End.sign .top * (21 * J.L))) : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') Complex.I_ne_zero
    rw [N33_1Fin.exchange_pt h]
    congr 1
    simp only [End.sign, one_mul]
    rw [Real.exp_neg, Complex.ofReal_inv]
    have h2 : ((Real.exp (21 * J.L) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq

namespace Fl
variable {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {g : Side → Curve} {t8 t11 : Side → ℝ} (X : Fl J N Q ε g t8 t11)
include X

theorem run_cl (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : (on J g s).run u ∈ closure (lev J 20) := by
  rcases hu.2.eq_or_lt with h | h
  · have h2 := ((N1_2.continuousOn_run (on J g s) 1 ⟨zero_le_one, le_rfl⟩).mono (Ico_subset_Icc_self)).mem_closure_image
      (by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
    rw [h]
    exact closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact X.flk.near _ u hu) h2
  · exact subset_closure (X.flk.near _ u ⟨hu.1, h⟩)

theorem cv_pt (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : pt (cv J g s u) = J.e.turn ((on J g s).run u) := by
  obtain ⟨z, e, -⟩ := mem_clev.1 (X.run_cl s hu)
  exact N17_2Chart.pt_value (by rw [e]; exact not_pole)

theorem cv_run (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : J.e.turn (pt (cv J g s u)) = (on J g s).run u := by rw [X.cv_pt s hu, tt]

theorem cv_lev (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {a : ℝ} : (on J g s).run u ∈ lev J a ↔ ‖cv J g s u‖ < Real.exp (a * J.L) := by
  rw [mem_lev, ← X.cv_pt s hu]
  exact ⟨fun ⟨z, e, h⟩ => OnePoint.coe_injective e ▸ h, fun h => ⟨_, rfl, h⟩⟩

theorem cv_clev (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {a : ℝ} : (on J g s).run u ∈ closure (lev J a) ↔ ‖cv J g s u‖ ≤ Real.exp (a * J.L) := by
  rw [mem_clev, ← X.cv_pt s hu]
  exact ⟨fun ⟨z, e, h⟩ => OnePoint.coe_injective e ▸ h, fun h => ⟨_, rfl, h⟩⟩

theorem two : Two (cv J g) (Real.exp (20 * J.L)) where
  pos := Real.exp_pos _
  cont s u hu := by
    have h1 : ContinuousWithinAt (fun u => J.e.turn ((on J g s).run u)) (Icc 0 1) u := (tcont _).continuousAt.comp_continuousWithinAt (N1_2.continuousOn_run _ u hu)
    exact (N4_5.continuousAt_value (by rw [← X.cv_pt s hu]; exact not_pole)).comp_continuousWithinAt h1
  inj s u hu v hv e := by
    have h := congrArg (fun z => J.e.turn (pt z)) e
    simp only [X.cv_run s hu, X.cv_run s hv] at h
    exact X.flk.simple _ hu hv h
  im s u hu := by
    refine pt_cl.1 ?_
    rw [X.cv_pt s hu]
    exact N11_4FrC.turn_cl _ (X.flk.sub _ ⟨u, hu, rfl⟩)
  zero s := by
    show value (J.e.turn (on J g s).start) = 0
    rw [show (on J g s).start = endPt J from X.flk.start _, endPt, tt]; rfl
  one s := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact le_antisymm ((X.cv_clev s h1).1 (X.run_cl s h1)) (not_lt.1 fun h => fin_off X.L (X.flk.finish (departSide J.e s)) le_rfl ((X.cv_lev s h1).2 h))
  lt s u hu := (X.cv_lev s (Ico_subset_Icc_self hu)).1 (X.flk.near _ u hu)
  only u hu v hv e := by
    have h := congrArg (fun z => J.e.turn (pt z)) e
    simp only [X.cv_run _ hu, X.cv_run _ hv] at h
    have h2 : (on J g .left).run u ∈ (g .left).trace ∩ (g .right).trace := by
      have a : (on J g .left).run u ∈ (g (departSide J.e .left)).trace := ⟨u, hu, rfl⟩
      have b : (on J g .left).run u ∈ (g (departSide J.e .right)).trace := h ▸ ⟨v, hv, rfl⟩
      have hs : (departSide J.e .left = .left ∧ departSide J.e .right = .right) ∨ (departSide J.e .left = .right ∧ departSide J.e .right = .left) := by
        cases J.e <;> simp [departSide, Side.opp]
      generalize (on J g .left).run u = q at a b
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at a; rw [h2] at b; exact ⟨a, b⟩
      · rw [h1] at a; rw [h2] at b; exact ⟨b, a⟩
    have h3 : (on J g .left).run u = endPt J := X.meet.only h2
    show value (J.e.turn ((on J g .left).run u)) = 0
    rw [h3, endPt, tt]; rfl
  order := X.meet.order

theorem pn_img : pt '' pn J N = J.e.turn '' N := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨_, hz, tt _ _⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨z, e, -⟩ := mem_lev.1 (X.fat.near hq)
    exact ⟨z, by show J.e.turn (pt z) ∈ N; rw [← e, tt]; exact hq, e.symm⟩

theorem pn_norm {z : ℂ} (hz : z ∈ pn J N) : ‖z‖ < Real.exp (5 * J.L) := by
  obtain ⟨w, e, h⟩ := mem_lev.1 (X.fat.near hz)
  rw [tt] at e
  exact OnePoint.coe_injective e ▸ h

theorem exp_lt {a a' : ℝ} (h : a < a') : Real.exp (a * J.L) < Real.exp (a' * J.L) := Real.exp_lt_exp.2 (by nlinarith [X.L])

theorem late_off (s : Side) {u : ℝ} (hu : u ∈ Icc (t8 s) 1) : (on J g s).run u ∉ N := fun h => by
  have h0 := (X.mem8 s)
  exact (X.flk.late _ (t8 s) ⟨h0.1.le, h0.2.le⟩ u ⟨h0.1.le.trans hu.1, hu.2⟩ hu.1 (X.out8 s)).2 (lev_mono X.L (by norm_num) (X.fat.near h))

theorem pla : Pla (pn J N) (kk (cv J g) (Real.exp (20 * J.L))) t8 (Real.exp (20 * J.L)) ((Real.exp (21 * J.L) : ℂ) * Complex.I) := by
  have hi : pt '' pn J N = turnHomeo J.e '' N := X.pn_img
  have hcl : IsClosed (pn J N) := X.fat.closed.preimage ((tcont _).comp pt_cont)
  refine X.two.kk_pla hcl ?_ ?_ (fun z hz => ?_) (fun z hz => (X.pn_norm hz).trans (X.exp_lt (by norm_num))) ?_ X.mem8 (fun s u hu h => ?_) ?_ ?_
  · have h1 : IsPreconnected (pt '' pn J N) := by rw [hi]; exact X.fat.conn.image _ (turnHomeo J.e).continuous.continuousOn
    exact OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 h1
  · rw [hi]; exact X.fat.loc.image_homeomorph _
  · have := N11_4FrC.turn_cl J.e (X.fat.sub hz)
    rw [tt] at this
    exact pt_cl.1 this
  · exact X.fat.base
  · have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(X.mem8 s).1.le.trans hu.1, hu.2⟩
    have h : J.e.turn (pt (cv J g s u)) ∈ N := h
    rw [X.cv_run s hu'] at h
    exact X.late_off s hu h
  · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact Real.exp_pos _
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact X.exp_lt (by norm_num)

/-- The arcs of the circle. -/
theorem arc_eq (s : Side) : J.e.turn '' outArc J s (on J g s).finish = pt '' (arc (cv J g s 1).re (Real.exp (20 * J.L)) s '' Icc 1 2) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf : (on J g s).finish = J.e.turn (pt (cv J g s 1)) := (X.cv_run s h1).symm
  rw [arc_img (X.two.re_le s)]
  ext p
  constructor
  · rintro ⟨_, ⟨z, w, rfl, e, h2, h3, h4⟩, rfl⟩
    rw [tt]
    obtain rfl : cv J g s 1 = w := OnePoint.coe_injective (tinj _ (hf.symm.trans e))
    exact ⟨z, ⟨h2, h3.trans (X.two.one s), h4⟩, rfl⟩
  · rintro ⟨z, ⟨h2, h3, h4⟩, rfl⟩
    exact ⟨_, ⟨z, _, rfl, hf, h2, h3.trans (X.two.one s).symm, h4⟩, tt _ _⟩

theorem trace_eq (s : Side) : J.e.turn '' (on J g s).trace = pt '' (cv J g s '' Icc 0 1) := by
  rw [Curve.trace, ← image_comp, ← image_comp]
  exact image_congr fun u hu => (X.cv_pt s hu).symm

theorem cut_eq : turnHomeo J.e '' cut J N g = Kc (pn J N) (kk (cv J g) (Real.exp (20 * J.L))) := by
  have h1 : J.e.turn '' halfᶜ = halfᶜ := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; exact fun h => hq ((turn_mem_half _ _).1 h)
    · exact fun hp => ⟨J.e.turn p, fun h => hp ((turn_mem_half _ _).1 h), tt _ _⟩
  show J.e.turn '' _ = _
  rw [cut, Kc, Al, image_union, image_union, h1, ← X.pn_img, image_union, image_iUnion, image_iUnion, ← union_assoc]
  congr 1
  refine iUnion_congr fun s => ?_
  rw [image_union, X.arc_eq, X.trace_eq, X.two.kk_img, image_union]

/-- **The domain in the plane.** -/
theorem dom_eq : turnHomeo J.e '' dom J N g = Do (pn J N) (kk (cv J g) (Real.exp (20 * J.L))) ((Real.exp (21 * J.L) : ℂ) * Complex.I) := by
  have hb : pt (basePt J) ∈ (cut J N g)ᶜ := fun h => X.pla.base_off (by
    rw [← X.cut_eq]; exact ⟨_, h, turn_base J⟩)
  rw [dom, N11_4BorelChart.region, Do, (turnHomeo J.e).image_connectedComponentIn hb, Set.image_compl_eq (turnHomeo J.e).bijective, X.cut_eq]
  congr 1
  exact turn_base J

end Fl
end IGBlueprint.Lib.N11_4Tfc
