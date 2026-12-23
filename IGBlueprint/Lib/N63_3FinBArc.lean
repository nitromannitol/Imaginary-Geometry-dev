import IGBlueprint.Lib.N63_3FinBCar
import IGBlueprint.Lib.N63_3FinBSta
import IGBlueprint.Lib.N63_3FinBCon
import IGBlueprint.Lib.N63_3FinAPre

/-!
# Node 63.3: the arc of the common disk as a launch

`Sid`: what is used about one curve, its word, its field and its chart. `Ctc`: a genuine contact. `Beg`: the start. For the arc of the side `s` the chart is
`arM d s`. `arc_sid`, `arc_beg`, `arc_ctc`: the arc has these data. `arc_agr`: from the switch on the bank is the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N63_1Fin (lau Fs Fo Dep ft pos fr fr_iff olS Phi Rys val_new pos_ray ft_eq)
open IGBlueprint.Lib.N50_2Fin (field)
open IGBlueprint.Lib.N17_1Fin (lam_pos)
open InteractingSLE (sleLambda)

variable {d : Host} {s : Side}

/-- One curve with its word, its field, and its chart. -/
structure Sid (k φ : ℝ) (S : Set Sample) {U : Window} (h : Fld U) (O : SphereMap) (w : Word) (c : Curve) (g : HField) (M : SphereMap) : Prop where
  inc : N63_1Fin.Inc M
  gd : Gsm k S w g c
  rdg : Rdg (chi k) φ (localCoord (O ∘ M)) g h

/-- A genuine contact on the side `s`, of the weight `q`. -/
structure Ctc (M : SphereMap) (w : Word) (c : Curve) (s : Side) (q τ x₀ : ℝ) : Prop where
  time : τ ∈ Ioo (0 : ℝ) 1
  run : c.run τ = realPt x₀
  ray : x₀ ∈ s.ray
  mark : x₀ ∉ w.marks
  cum : w.cum s |x₀| = q
  real : ∀ᶠ x in 𝓝 x₀, M (realPt x) ∈ range realPt

/-- The start behind the curve `P`, which is at `p₀` at the time `t₀`. -/
structure Beg (M : SphereMap) (w : Word) (s : Side) (q : ℝ) (P : ℝ → Sph) (t₀ p₀ : ℝ) : Prop where
  near : w.cum s 0 = q
  back : w.cum s.opp 0 = 0
  bk : Bk P t₀ M s
  fw : Fw M s p₀

/-- **No contact on a side of weight at least `avoid k`.** -/
theorem no_avoid {k q τ x₀ : ℝ} {S : Set Sample} {w : Word} {g : HField} {c : Curve} {X : Stage} {e : Side} (St : Str k S w g c X) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hx : c.run τ = realPt x₀) (h : ∀ᶠ x in 𝓝 x₀, 0 < e.sign * x ∧ w.cum e |x| = q) (hq : avoid k ≤ q) : False := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine St.good.misses e (ball x₀ ε) q ⟨isOpen_ball, ⟨⟨x₀, mem_ball_self hε⟩, (convex_ball x₀ ε).isPreconnected⟩, fun y hy => (h1 y hy).1,
    fun y hy => (h1 y hy).2⟩ hq τ hτ ⟨x₀, mem_ball_self hε, ?_⟩
  rw [St.path, hx]

/-- The chart of the arc. -/
def arM (d : Host) (s : Side) : SphereMap := common d ∘ translate (pos (depth d) s : ℂ)

/-- The curve of the arc in its chart. -/
abbrev arC (d : Host) (s : Side) : Curve := N63_1Fin.pre d.K (depth d) (field d) s

/-! ### The weights of the arc -/

section Wgt

variable {K : ℝ} {e : Side → ℝ}

/-- **The weights on the two fresh shores.** -/
theorem lau_wgt (hK : narrow K) (he : Dep e) (hs : ft e s ≠ pole) {x₁ : ℝ} (e' : Side) (hx : realPt (x₁ + pos e s) ∈ fr e e') :
    0 < e'.sign * x₁ ∧ x₁ ∉ (lau K e s).marks ∧ (lau K e s).cum e' |x₁| = if e' = s then dual K - 4 else avoid (dual K) := by
  have hk := N63_1Fin.dual_flow hK
  obtain ⟨l, hl, e1, e2, e3, hc, hc'⟩ := N63_1Fin.consts' hK
  have hp := pos_ray he hs
  obtain ⟨f1, f2⟩ := (fr_iff he).1 hx
  have hp' := pos_ray he f1
  have h0 : 0 < e'.sign * x₁ := by
    rcases eq_or_ne e' s with rfl | hne
    · rw [mul_add] at f2; linarith
    · have : e' = s.opp := by cases e' <;> cases s <;> first | rfl | exact absurd rfl hne
      subst this
      cases s <;> simp only [Side.sign, Side.opp] at hp hp' f2 ⊢ <;> linarith
  have hx0 : x₁ ≠ 0 := fun h => by rw [h, mul_zero] at h0; exact lt_irrefl _ h0
  have ha : |x₁| = e'.sign * x₁ := by
    cases e' <;> simp only [Side.sign] at h0 ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hval := N63_1Fin.moved_valid (N19_1Cor.outS_valid (K := K) (w := N63_1Fin.wd K e)) (pos e s)
  refine ⟨h0, ?_, ?_⟩
  · rw [N63_1Fin.lau_eq, N5_2Fin.word_marks hval]
    have h1 : ∀ᶠ z in 𝓝 (x₁ + 0), ((N19_1Cor.outS K (N63_1Fin.wd K e)).moved (pos e s)).value z = -(e'.sign * (sleLambda K * (crit K + 1))) := by
      rw [add_zero]
      have hco : Continuous fun z : ℝ => e'.sign * (z + pos e s) := by fun_prop
      filter_upwards [(isOpen_lt continuous_const hco).mem_nhds f2] with z hz
      exact val_new hK he f1 hz
    rintro (h | h)
    · exact hx0 h
    · exact h ((N5_2Fin.limL_eq (nhdsWithin_le_nhds h1)).trans (N5_2Fin.limR_eq (nhdsWithin_le_nhds h1)).symm)
  · have e4 : s.θ * chi (dual K) = -s.sign * (l * (crit K + 2) / 2) := by rw [← e3]; unfold Side.θ; ring
    have hK0 : 0 < K := by linarith [hK.1]
    have h4c : (4 + crit K) ≠ 0 := by linarith
    have hd : dual K = 8 / (4 + crit K) := by
      have := hK0.ne'
      unfold dual crit; rw [show 4 + (K / 2 - 4) = K / 2 by ring]; field_simp; norm_num
    rw [N63_1Fin.lau_eq, N63_1Fin.cum_of (F := ∅) (A := if e' = s then -(l * (3 * crit K + 4) / 2) else -(l * crit K / 2)) hk.1 hval finite_empty (abs_nonneg _) (lt_add_one _) fun y hy _ => ?_]
    · rw [e2]
      split_ifs
      · rw [hd]; field_simp; ring
      · unfold avoid; rw [hd]; field_simp; ring
    · show e'.sign * (N63_1Fin.vl K e (y + 0 + pos e s) + s.θ * chi (dual K)) = _
      rw [ha] at hy
      rw [add_zero, e4, N63_1Fin.vl, val_new hK he f1 (by rw [mul_add] at f2 ⊢; linarith [hy.1]), e1]
      cases s <;> cases e' <;> simp [Side.sign] <;> ring

end Wgt

/-! ### The data of the arc -/

/-- **The arc is a side of the comparison.** -/
theorem arc_sid (C : Ctx d) {S : Set Sample} (G : Gsm (dual d.K) S (lau d.K (depth d) s) (Fs d.K (depth d) s (field d)) (arC d s))
    (hF : ∃ arg, Lift H (localCoord (Fo d s)) arg ∧
      Fs d.K (depth d) s (field d) = coordField hWin (localCoord (Fo d s)) arg (chi (dual d.K)) (shift d.b.h (s.opp.θ * chi (dual d.K)))) :
    Sid (dual d.K) s.opp.θ S d.b.h d.outC (lau d.K (depth d) s) (arC d s) (Fs d.K (depth d) s (field d)) (arM d s) := by
  refine ⟨N63_1Fin.inc_shift (N63_1Fin.com_inc C.X C.hc C.R) _, G, ?_⟩
  have h1 : Rdg (chi (dual d.K)) s.opp.θ (localCoord (Fo d s)) (Fs d.K (depth d) s (field d)) d.b.h := by
    refine ⟨fun z hz => ?_, N63_1Fin.Fo_inj C.S C.R C.X s, fun _ _ => mem_univ _, hF⟩
    obtain ⟨arg, hA, -⟩ := hF
    by_contra hn
    exact (hA.2 z hz).1 (deriv_zero_of_not_differentiableAt fun h => hn h.differentiableWithinAt)
  refine h1.congr fun z hz => ?_
  exact congrArg value (N63_1Fin.com_spec C.X C.R (subset_closure ⟨z + (pos (depth d) s : ℂ), N63_1Fin.H_real hz _, rfl⟩)).2

theorem locArc_ray {E : PlaneRay} (hE : N28_4Fin.Nice E) (u : ℂ) (t : ℝ) : N28_2Fin.LocArc (N28_4Fin.pos E u) t := by
  have h := N29_11Fin.locArc_line (N29_11Fin.properLine hE 0) u t
  rwa [show N29_11Fin.prj u (N29_11Fin.line E 0) = N28_4Fin.pos E u from funext fun r => N31_6Fin.exp_line hE _ _] at h

/-- **Just before the switch the bank goes along the old shore.** -/
theorem qr_old (C : Ctx d) (hEd : Edg d) (hR : Rys d) (s : Side) : Inc (qr d s) (fun r => common d ((olS (depth d) s).run r)) 1 1 := by
  obtain ⟨E, hE, -⟩ := hR
  obtain ⟨T, T1, T2, T3⟩ := N63_1Fin.v_wall C.S (hE d.j) s
  obtain ⟨φ₀, -, hφ⟩ := phi_foot C hEd s
  obtain ⟨k, hk, -⟩ := old_of C hEd (y := N28_4Fin.pos (E d.j s) d.u) ⟨T1, T2, T3⟩ hφ
  have hy := locArc_ray (hE d.j s).1 d.u
  obtain ⟨o1, o2, o3, o4⟩ := N63_1Fin.olS_ok C.dep s
  have hF : ContinuousOn (fun r => outD d ((olS (depth d) s).run r)) (Icc 0 1) :=
    (N63_1Fin.outD_cont C.R).comp (N17_2Window.continuous_run _).continuousOn fun r hr => o4 ⟨r, hr, rfl⟩
  have hf := C.fol s
  have hj : (Classical.epsilon (follows d s)).finish = outD d (olS (depth d) s).start := by
    rw [hf.2.1, o2]
    show d.V.chartAt d.u (exchange pole) = d.V.chartAt d.u (Phi d (pt 0))
    rw [N63_1Fin.phi_zero C.R, N17_2Ends.exchange_pole]
  obtain ⟨T₀, hT₀, φ, H⟩ : ∃ T₀ ∈ Ico (0 : ℝ) 1, ∃ φ, Agr (pre d s).run (fun r => outD d ((olS (depth d) s).run r)) T₀ 1 (1/2) 1 φ := join_inc hF hj fun a b ha hab hb => by
    have hkc : ContinuousOn k (Icc a b) := hk.cont.mono fun x hx => ⟨ha.trans_le hx.1, hx.2.trans hb⟩
    have hka : k a < k b := hk.mono ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
    obtain ⟨δ, hδ, -, hi⟩ := hy (k a)
    obtain ⟨t, t1, t2⟩ := exists_between (lt_min hka (show k a < k a + δ by linarith))
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab.le hkc ⟨t1.le, t2.le.trans (min_le_left _ _)⟩
    refine ⟨x, hx, fun e => ?_⟩
    have e : outD d ((olS (depth d) s).run x) = outD d ((olS (depth d) s).run a) := e
    rw [hk.eq x ⟨ha.trans_le hx.1, hx.2.trans hb⟩, hk.eq a ⟨ha, hab.le.trans hb⟩] at e
    have := hi ⟨by linarith, by linarith [min_le_right (k b) (k a + δ)]⟩ ⟨by linarith, by linarith⟩ (OnePoint.coe_injective e)
    exact t1.ne' this
  refine ⟨T₀, hT₀.2, 1/2, φ, H.cont, H.mono, H.lo, H.hi, fun r hr => ?_⟩
  unfold qr
  rw [ite_eq_left hr.2, H.eq r hr]; rfl

/-- The old shore as a function. -/
theorem old_run (he : Dep (depth d)) (hs : ft (depth d) s ≠ pole) : ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 1) ∧ StrictMonoOn (fun r => s.sign * y r) (Icc 0 1) ∧
    y 0 = 0 ∧ y 1 = pos (depth d) s ∧ ∀ r ∈ Icc (0 : ℝ) 1, (olS (depth d) s).run r = realPt (y r) := by
  obtain ⟨o1, o2, o3, o4⟩ := N63_1Fin.olS_ok he s
  have hp := pos_ray he hs
  have h4 : (olS (depth d) s).trace = realPt '' {z | 0 ≤ s.sign * z ∧ s.sign * z ≤ s.sign * pos (depth d) s} := by
    unfold olS; rw [ft_eq hs]; exact (N63_1Fin.old_facts hp).2.2.2
  set c := olS (depth d) s with hc
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, ∃ y : ℝ, c.run r = realPt y := fun r hr => by
    have : c.run r ∈ c.trace := ⟨r, hr, rfl⟩
    rw [h4] at this
    obtain ⟨y, -, e⟩ := this; exact ⟨y, e.symm⟩
  choose! y hy using h1
  have hyc := val_cont (N17_2Window.continuous_run c).continuousOn hy
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have y0 : y 0 = 0 := N7_3Fin.realPt_inj ((hy 0 z0).symm.trans (o2.trans N7_3Fin.realPt_zero.symm))
  have y1 : y 1 = pos (depth d) s := N7_3Fin.realPt_inj ((hy 1 z1).symm.trans (o3.trans (ft_eq hs)))
  refine ⟨y, hyc, ?_, y0, y1, hy⟩
  have hi : InjOn (fun r => s.sign * y r) (Icc 0 1) := fun a ha b hb e => by
    have e : s.sign * y a = s.sign * y b := e
    exact o1 ha hb (by rw [hy a ha, hy b hb, mul_left_cancel₀ (N7_3Fin.sign_ne s) e])
  rcases (continuousOn_const.mul hyc : ContinuousOn (fun r => s.sign * y r) (Icc 0 1)).strictMonoOn_of_injOn_Icc' zero_le_one hi with h | h
  · exact h
  · have : s.sign * y 1 < s.sign * y 0 := h z0 z1 one_pos
    rw [y0, y1, mul_zero] at this
    exact absurd this (not_lt.2 hp.le)

/-- **The arc starts behind the bank.** -/
theorem arc_beg (C : Ctx d) (hEd : Edg d) (hR : Rys d) (hs : active d s) : ∃ p₀, qr d s 1 = realPt p₀ ∧
    Beg (arM d s) (lau d.K (depth d) s) s (dual d.K - 4) (qr d s) 1 p₀ := by
  have he := C.dep
  have hs' : ft (depth d) s ≠ pole := hs
  have hp := pos_ray he hs'
  have hss : ∀ x : ℝ, s.sign * (s.sign * x) = x := N63_1Fin.sgn_eq
  obtain ⟨p₀, -, h1⟩ := C.foot_real hs
  have h1' : foot d s = realPt (pos (depth d) s) := ft_eq hs'
  obtain ⟨w1, w2⟩ := N63_1Fin.lau_cum C.hK he hs'
  refine ⟨p₀, (C.qr_one s).trans h1, w2, w1, Bk.trans ?_ (qr_old C hEd hR s).symm, ?_, 1, one_pos, fun x hx => ?_⟩
  · obtain ⟨y, y1, y2, y3, y4, y5⟩ := old_run he hs'
    set f : ℝ → ℝ := fun r => s.sign * y r with hf
    set L := s.sign * pos (depth d) s with hL
    have fc : ContinuousOn f (Icc 0 1) := continuousOn_const.mul y1
    have f0 : f 0 = 0 := by show s.sign * y 0 = 0; rw [y3, mul_zero]
    have f1 : f 1 = L := by show s.sign * y 1 = L; rw [y4]
    obtain ⟨χ, HX, -⟩ := (show Agr f id 0 1 0 L f from ⟨fc, y2, f0, f1, fun _ _ => rfl⟩).symm zero_le_one
    have hm : MapsTo (fun x => L - x) (Icc 0 L) (Icc 0 L) := fun x hx => ⟨by show 0 ≤ L - x; linarith [hx.2], by show L - x ≤ L; linarith [hx.1]⟩
    set ρ : ℝ → ℝ := fun x => χ (L - x) with hρd
    have hρ : ∀ x ∈ Icc 0 L, ρ x ∈ Icc (0 : ℝ) 1 ∧ f (ρ x) = L - x := fun x hx => ⟨HX.maps hp.le (hm hx), (HX.eq _ (hm hx)).symm⟩
    refine ⟨L, hp, ρ, HX.cont.comp (by fun_prop) hm, fun x hx x' hx' h => HX.mono (hm hx') (hm hx) (by show L - x' < L - x; linarith), by show χ (L - 0) = 1; rw [sub_zero, HX.hi], fun x hx => ?_⟩
    · show common d (translate _ (realPt _)) = common d ((olS (depth d) s).run (ρ x))
      rw [N7_3Fin.translate_realPt, y5 _ (hρ x hx).1]
      congr 2
      have h2 : s.sign * y (ρ x) = L - x := (hρ x hx).2
      rw [← hss (y (ρ x)), h2, mul_sub, hL, hss]; ring
  · show common d (translate _ (pt 0)) = _
    rw [← h1, h1', ← N7_3Fin.realPt_zero, N7_3Fin.translate_realPt, zero_add]
  · have hf : realPt (s.sign * x + pos (depth d) s) ∈ fr (depth d) s := (fr_iff he).2 ⟨hs', by rw [mul_add, hss]; linarith [hx.1]⟩
    refine ⟨N63_1Fin.cor (common d) (s.sign * x + pos (depth d) s), C.shr.far he hf (Ctx.foot_cl d s) (C.foot_not s s) h1, ?_⟩
    show common d (translate _ (realPt _)) = _
    rw [N7_3Fin.translate_realPt]; exact C.shr.val hf

/-- A curve with an injective path rests on no interval. -/
theorem mov_inj {f : ℝ → Sph} (h : InjOn f (Ico 0 1)) : Mov f 0 1 := fun x hx y hy hxy =>
  ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, fun e => by
    have := h ⟨by linarith [hx.1], by linarith [hy.2]⟩ ⟨hx.1, by linarith [hy.2]⟩ e
    linarith⟩

/-- **From the switch on the bank is the arc.** -/
theorem arc_agr (C : Ctx d) {S : Set Sample} (G : Gsm (dual d.K) S (lau d.K (depth d) s) (Fs d.K (depth d) s (field d)) (arC d s)) (hs : active d s) :
    ∃ φ, Agr (fun u => arM d s ((arC d s).run u)) (qr d s) 0 1 1 2 φ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, translate (pos (depth d) s : ℂ) ((arC d s).run u) = (finalArc d s).run (φ u - 1) := by
  obtain ⟨X, hX⟩ := G.2
  set P := pos (depth d) s with hP
  set c := arC d s with hc
  have hcc : Continuous c.run := N60_4Fin.run_cont c
  have hT : Continuous (translate (P : ℂ)) := N34_5Fin.continuous_translate' _
  have e1 : finalArc d s = c.map (translate (P : ℂ)) := by unfold finalArc; rw [ite_eq_left hs]; rfl
  have e2 : c.map (translate (P : ℂ)) = arc (fun u => translate (P : ℂ) (c.run u)) 0 1 := by
    have := piece_arc (c := c) zero_le_one (Φ := translate (P : ℂ)) hT.continuousOn
    rwa [N60_4Fin.part_all] at this
  have hinj : InjOn (fun u => translate (P : ℂ) (c.run u)) (Ico 0 1) := fun u hu v hv e => hX.inj hu hv (N63_1Fin.trl_inj P e)
  obtain ⟨φ, H⟩ := run_agr (f := fun u => translate (P : ℂ) (c.run u)) one_pos (hT.comp hcc).continuousOn (mov_inj hinj)
  rw [← e2, ← e1] at H
  refine ⟨fun u => φ u + 1, ⟨H.cont.add continuousOn_const, fun u hu v hv h => add_lt_add_left (H.mono hu hv h) 1, by rw [H.lo]; norm_num, by rw [H.hi]; norm_num, fun u hu => ?_⟩,
    fun u hu => by rw [add_sub_cancel_right]; exact H.eq u hu⟩
  show common d (translate _ (c.run u)) = _
  have h1 := H.eq u hu
  rcases hu.1.eq_or_lt with h | h
  · subst h
    rw [H.lo, zero_add, C.qr_one, hX.run0, ← N7_3Fin.realPt_zero, N7_3Fin.translate_realPt, zero_add]
    exact congrArg (common d) (ft_eq hs).symm
  · have h2 : 0 < φ u := by rw [← H.lo]; exact H.mono ⟨le_rfl, zero_le_one⟩ hu h
    unfold qr
    rw [ite_eq_right (by linarith), add_sub_cancel_right]
    exact congrArg (common d) h1

/-- **A visit of the arc to a fresh shore is a genuine contact of its own side.** -/
theorem arc_ctc (C : Ctx d) {S : Set Sample} (G : Gsm (dual d.K) S (lau d.K (depth d) s) (Fs d.K (depth d) s (field d)) (arC d s)) (hs : active d s)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {e : Side} (hf : translate (pos (depth d) s : ℂ) ((arC d s).run u) ∈ fresh d e) :
    ∃ x₁, Ctc (arM d s) (lau d.K (depth d) s) (arC d s) s (dual d.K - 4) u x₁ := by
  obtain ⟨X, hX⟩ := G.2
  have he := C.dep
  have hs' : ft (depth d) s ≠ pole := hs
  have hf : translate (pos (depth d) s : ℂ) ((arC d s).run u) ∈ fr (depth d) e := hf
  obtain ⟨y, hy⟩ : ∃ y, translate (pos (depth d) s : ℂ) ((arC d s).run u) = realPt y := by
    by_cases h1 : ft (depth d) e = pole
    · unfold fr at hf; rw [ite_eq_left h1] at hf; exact absurd hf (notMem_empty _)
    · rw [N63_1Fin.fr_eq he h1] at hf; obtain ⟨y, -, h2⟩ := hf; exact ⟨y, h2.symm⟩
  have hx := N63_1Fin.trl_real hy
  rw [hy] at hf
  set x₁ := y - pos (depth d) s with hx₁
  have hsum : x₁ + pos (depth d) s = y := by rw [hx₁]; ring
  have hev : ∀ᶠ x in 𝓝 x₁, realPt (x + pos (depth d) s) ∈ fr (depth d) e := by
    obtain ⟨f1, f2⟩ := (fr_iff he).1 hf
    rw [← hsum] at f2
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun x : ℝ => e.sign * (x + pos (depth d) s))).mem_nhds f2] with x hx
    exact (fr_iff he).2 ⟨f1, hx⟩
  have hw := lau_wgt C.hK he hs' e (by rw [hsum]; exact hf)
  have hes : e = s := by
    by_contra hne
    refine no_avoid (q := avoid (dual d.K)) (e := e) hX hu hx ?_ le_rfl
    filter_upwards [hev] with x hx
    have h3 := lau_wgt C.hK he hs' e hx
    rw [ite_eq_right hne] at h3
    exact ⟨h3.1, h3.2.2⟩
  subst hes
  rw [ite_eq_left rfl] at hw
  refine ⟨x₁, hu, hx, hw.1, hw.2.1, hw.2.2, ?_⟩
  filter_upwards [hev] with x hx
  refine ⟨N63_1Fin.cor (common d) (x + pos (depth d) e), ?_⟩
  show _ = common d (translate _ (realPt x))
  rw [N7_3Fin.translate_realPt]; exact (C.shr.val hx).symm

end IGBlueprint.Lib.N63_3Fin
