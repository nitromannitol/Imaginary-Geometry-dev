import IGBlueprint.Lib.N53_3FinRlC
import IGBlueprint.Lib.N53_3FinRlE
import IGBlueprint.Lib.N53_3FinChD

/-!
# Node 53.3: the flank against the lifted chart of the target

`right_pt`: a point on the right bank near the new right end. `mid_flank`: the change of coordinates `gb` from the half-plane of the cut to the half-plane of
the target. `turn_two`: the lift of its secants from a free point of the flank to the right end is minus one full turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Fk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Ba IGBlueprint.Lib.N53_3Fin.Ch
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N48_2Fin (Fc Ac)
open IGBlueprint.Lib.N53_2Fin (CCut Om Cell Fl lo up psi psi_mem psi_diff psi_inj lift_psi lift_mem Fl_H Fl_diff)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet logSecants_spec)
open IGBlueprint.Lib.N40_4Fin (LineP)

variable {U : Window} {s : ℝ} {f : SphereMap} {c : ThinCut} {G : HGraph} {T : Set ℂ} {l h : ℝ} {a : ℝ → ℝ} {σ₁ τ₁ β : ℝ}

theorem Fl_lm (C : CCut c.cut (N53_2Fin.driver c)) (t : ℝ) : Fl c.l c.cut t = c.l.liftMap (-(Fc c.cut t)⁻¹) := by
  have h0 := C.ne t
  have h1 : invert (pt (Fc c.cut t)) = pt (Fc c.cut t)⁻¹ := by
    show (if Fc c.cut t = 0 then pole else pt (Fc c.cut t)⁻¹) = _
    exact ite_eq_right h0
  have h2 : exchange (pt (Fc c.cut t)) = pt (-(Fc c.cut t)⁻¹) := by
    show dilation (-1) (invert (pt (Fc c.cut t))) = _
    rw [h1]
    show pt (((-1 : ℝ) : ℂ) * (Fc c.cut t)⁻¹) = _
    congr 1; push_cast; ring
  show unpack (c.l.chart (exchange (c.cut.hydroChart (pt t)))) = unpack (c.l.chart (pt _))
  rw [C.chart t (by simp), h2]

/-- The flank is continuous up to the line. -/
theorem Fl_cl (hv : N53_1Fin.valid G c) (C : Cell c U T l h) : ContinuousOn (Fl c.l c.cut) {z | 0 ≤ z.im} := by
  have hl := hv.1.1.1
  have hC : ContinuousOn c.cut.hydroChart (closure half) := C.cut.cut.hydroAt.hydro.1.2
  have h1 : ContinuousOn (fun z : ℂ => c.C (c.cut.hydroChart (pt z))) {z | 0 ≤ z.im} :=
    (hl.2.2.1.comp N17_2Rev.continuous_exchange.continuousOn fun x hx => N48_4Fin.exch_closure hx).comp
      (hC.comp OnePoint.continuous_coe.continuousOn fun z hz => N59_2Fin.pt_mem_closure hz) fun z hz => N53_2Fin.hyd_cl C.cut hz
  have h2 : ContinuousOn (fun z : ℂ => pt (N29_5Fin.pk (Fl c.l c.cut z))) {z | 0 ≤ z.im} := h1.congr fun z hz => (C.log z hz).symm
  have h3 : ContinuousOn (fun z : ℂ => N29_5Fin.pk (Fl c.l c.cut z)) {z | 0 ≤ z.im} := fun z hz =>
    OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 (h2 z hz)
  exact (N29_5Fin.continuousOn_unpk.comp h3 fun z _ => N29_5Fin.pk_mem _).congr fun z _ => (N29_5Fin.unpk_pk _).symm

/-- **A point on the right bank** near the new right end. -/
theorem right_pt (hv : N53_1Fin.valid G c) (C : Cell c U T l h) : ∃ y : ℝ, c.newEdge .right < y ∧ ∃ ρ < h, Fl c.l c.cut y = up c ρ := by
  set e := c.newEdge .right with he
  set r := e - c.newEdge .left with hr
  have hr0 : 0 < r := sub_pos.2 C.flank.lt
  obtain ⟨t, h1, h2⟩ := ((C.flank.nearP r hr0).and self_mem_nhdsWithin).exists
  have hK : IsCompact (closedBall (e : ℂ) r ∩ {z | 0 ≤ z.im}) := (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage Complex.continuous_im)
  have h3 : up c t ∈ Fl c.l c.cut '' (closedBall (e : ℂ) r ∩ {z | 0 ≤ z.im}) :=
    closure_minimal (image_mono (show H ∩ ball (e : ℂ) r ⊆ closedBall (e : ℂ) r ∩ {z | 0 ≤ z.im} from fun z hz =>
      ⟨ball_subset_closedBall hz.2, le_of_lt (show 0 < z.im from hz.1)⟩))
      (hK.image_of_continuousOn ((Fl_cl hv C).mono inter_subset_right)).isClosed h1
  obtain ⟨z, ⟨h4, h5⟩, h6⟩ := h3
  rcases (show 0 ≤ z.im from h5).eq_or_lt with h7 | h7
  · have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h7])
    refine ⟨z.re, not_le.1 fun hn => ?_, t, h2, by rw [← hz]; exact h6⟩
    have h8 : |z.re - e| ≤ r := by
      have := mem_closedBall.1 h4
      rwa [hz, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    have h9 := C.flank.mem z.re ⟨by linarith [(abs_le.1 h8).1], hn⟩
    rw [← hz, h6] at h9
    exact absurd ((C.raw.memP t).1 h9) (not_le.2 h2)
  · exact absurd (h6 ▸ C.flank.down z h7) (N29_5Fin.range_notMem_sides C.raw.hP t).2

/-- The change of coordinates from the half-plane of the cut to the half-plane of the target. -/
def gb (f : SphereMap) (s : ℝ) (c : ThinCut) (a : ℝ → ℝ) (z : ℂ) : ℂ := by
  classical exact if z ∈ H then psi f s (Fl c.l c.cut z) else a z.re

theorem gb_H {z : ℂ} (hz : z ∈ H) : gb f s c a z = psi f s (Fl c.l c.cut z) := by unfold gb; exact ite_eq_left hz
theorem gb_R (x : ℝ) : gb f s c a x = a x := by unfold gb; rw [ite_eq_right (real_notMem x), Complex.ofReal_re]

theorem gb_cont (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) : ContinuousOn (gb f s c a) (HI (Icc (c.newEdge .left) (c.newEdge .right))) := by
  have hd : DifferentiableOn ℂ (fun z => psi f s (Fl c.l c.cut z)) H := (psi_diff t.ch).comp C.flank.diff C.flank.dom
  rintro z (hz | ⟨x, hx, rfl⟩)
  · refine ContinuousAt.continuousWithinAt ?_
    refine ((hd.differentiableAt (isOpen_H.mem_nhds hz)).continuousAt).congr ?_
    filter_upwards [isOpen_H.mem_nhds hz] with w hw using (gb_H hw).symm
  · unfold ContinuousWithinAt
    rw [gb_R, HI, nhdsWithin_union, tendsto_sup]
    constructor
    · exact (t.bd.tend x hx).congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (gb_H hw).symm)
    · have h1 : Tendsto (fun w : ℂ => (a w.re : ℂ)) (𝓝[Complex.ofReal '' Icc (c.newEdge .left) (c.newEdge .right)] (x : ℂ)) (𝓝 (a x)) := by
        refine (Complex.continuous_ofReal.tendsto _).comp ((t.bd.cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
        · exact (Complex.continuous_re.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          obtain ⟨y, hy, rfl⟩ := hw; exact hy
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      obtain ⟨y, hy, rfl⟩ := hw
      rw [gb_R, Complex.ofReal_re]

/-- The value on the flank. -/
theorem fl_val (t : Turn c U l h s f a σ₁ τ₁ β) {x : ℝ} (hx : x ∈ Icc (c.newEdge .left) (c.newEdge .right)) : Fn f (a x) ∧ lift f s (a x) = Fl c.l c.cut x :=
  val_of_imp (t.bd.val x hx)

theorem gb_mid (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) {x : ℝ} (hx : x ∈ Icc (c.newEdge .left) (c.newEdge .right)) :
    Mid (lift f s) (Fl c.l c.cut) (gb f s c a) x (c.newEdge .right) (a x) (a (c.newEdge .right)) := by
  have he : c.newEdge .right ∈ Icc (c.newEdge .left) (c.newEdge .right) := ⟨C.flank.lt.le, le_rfl⟩
  have hs : ∀ y ∈ Icc (c.newEdge .left) (c.newEdge .right), Hx y ⊆ HI (Icc (c.newEdge .left) (c.newEdge .right)) := fun y hy => by
    rintro z (rfl | hz)
    · exact Or.inr ⟨y, hy, rfl⟩
    · exact Or.inl hz
  have hq : ∀ y ∈ Icc (c.newEdge .left) (c.newEdge .right), ∀ z ∈ Hx y, Fl c.l c.cut z = lift f s (gb f s c a z) := by
    rintro y hy z (rfl | hz)
    · rw [gb_R]; exact (fl_val t hy).2.symm
    · rw [gb_H hz]; exact (lift_psi t.ch (C.flank.dom z hz)).symm
  exact ⟨((psi_diff t.ch).comp C.flank.diff C.flank.dom).congr fun z hz => gb_H hz, fun z hz w hw e => by
      rw [gb_H hz, gb_H hw] at e
      exact C.flank.inj hz hw (psi_inj t.ch (C.flank.dom z hz) (C.flank.dom w hw) e),
    fun z hz => by rw [gb_H hz]; exact psi_mem t.ch (C.flank.dom z hz), (gb_cont C t).mono (hs x hx), (gb_cont C t).mono (hs _ he), gb_R x, gb_R _, hq x hx, hq _ he⟩

theorem off_flank (C : Cell c U T l h) {y : ℝ} (hy : y ∈ Icc (c.newEdge .left) (c.newEdge .right)) : ∀ z ∈ H, Fl c.l c.cut y ≠ Fl c.l c.cut z := fun z hz e =>
  off_T C (C.flank.mem y hy) (by rw [e]; exact C.flank.dom z hz)

theorem fk_adm (hv : N53_1Fin.valid G c) (C : Cell c U T l h) {x : ℝ} (h1 : ∀ z ∈ H, Fl c.l c.cut x ≠ Fl c.l c.cut z) (h2 : x ≠ c.newEdge .right)
    (h3 : Fl c.l c.cut x ≠ up c h) : Adm (Fl c.l c.cut) (thF c.l c.cut) x (c.newEdge .right) := by
  have hcl := Fl_cl hv C
  have hs : ∀ y : ℝ, Hx y ⊆ {z | 0 ≤ z.im} := fun y z hz => Hx_cl hz
  exact ⟨C.flank.diff, C.flank.inj, thF_lift hv.1.1.1 C.cut, hcl.mono (hs _), hcl.mono (hs _), h1, off_flank C ⟨C.flank.lt.le, le_rfl⟩, h2,
    fun e => h3 (e.trans C.flank.right)⟩

/-- The argument along the upper wall. -/
theorem wall_late {P : ℝ → ℂ} (hP : ProperLine P) {ρ h : ℝ} (hρ : ρ < h) : Late (fun t => P (h + t)) (P ρ) (fun t => logSecants univ P ρ (h + t)) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := logSecants_spec hP
  have hm : ∀ t : ℝ, 0 ≤ t → (ρ, h + t) ∈ secantDomain univ := fun t ht => ⟨mem_univ _, mem_univ _, by show ρ < h + t; linarith⟩
  refine ⟨h1.comp (by fun_prop : Continuous fun t : ℝ => (ρ, h + t)).continuousOn fun t ht => hm t ht, fun t ht => h2 _ (hm t ht), ?_⟩
  have h3 := (tendsto_atTop_add_const_left _ h tendsto_id).eventually (N53_1Fin.late_right hP ρ)
  filter_upwards [h3] with t ht
  exact N53_1Fin.secant_principal hP ht

/-- **The argument on the right bank.** -/
theorem bank_const (hv : N53_1Fin.valid G c) (C : Cell c U T l h) (hb : LineP (wallLines c.p c.d).2) {y : ℝ} (hy : c.newEdge .right < y) {ρ : ℝ} (hρ : ρ < h)
    (hyρ : Fl c.l c.cut y = up c ρ) (hB : Adm (Fl c.l c.cut) (thF c.l c.cut) y (c.newEdge .right)) {S : ℂ × ℂ → ℝ}
    (hS : Sc2 (Fl c.l c.cut) (thF c.l c.cut) y (c.newEdge .right) S) : Nn S (c.newEdge .right) y = logSecants univ (up c) ρ h + -(2 * π) := by
  have hee : Fl c.l c.cut (c.newEdge .right) = up c h := C.flank.right
  have k1 : S (y, c.newEdge .right) = c.l.turn (-(Fc c.cut y)⁻¹) (-(Fc c.cut (c.newEdge .right))⁻¹) := bank_sec hv.1.1.1 C.cut hy hB (Fl_lm C.cut) hS
  obtain ⟨u, u1, u2, -⟩ := Fc_right C.cut (y := y) hy.le
  obtain ⟨u', u1', u2', -⟩ := Fc_right C.cut (y := c.newEdge .right) le_rfl
  have hr : ∀ {u : ℝ}, 0 < u → -u⁻¹ ∈ Side.left.ray := fun {u} hu => by show 0 < Side.left.sign * -u⁻¹; simp [Side.sign, hu]
  have hcast : ∀ u : ℝ, ((-u⁻¹ : ℝ) : ℂ) = -((u : ℂ))⁻¹ := fun u => by push_cast; rfl
  have g1 : c.l.liftMap ((-u⁻¹ : ℝ) : ℂ) = (wallLines c.p c.d).2.pos ρ := by rw [hcast, ← u2, ← Fl_lm C.cut, hyρ]; rfl
  have g2 : c.l.liftMap ((-u'⁻¹ : ℝ) : ℂ) = (wallLines c.p c.d).2.pos h := by rw [hcast, ← u2', ← Fl_lm C.cut, hee]; rfl
  have k2 := hv.1.2.2 ρ (by rw [hb.I]; trivial) h (by rw [hb.I]; trivial) hρ (-u⁻¹) (hr u1) (-u'⁻¹) (hr u1') g1 g2
  have k4 : Side.left.select π 0 = π := by simp [Side.select]
  rw [hcast, hcast, ← u2, ← u2', hb.arg, k4] at k2
  have k5 : logSecants univ (up c) ρ h = c.l.turn (-(Fc c.cut y)⁻¹) (-(Fc c.cut (c.newEdge .right))⁻¹) + π := k2
  rw [Nn, dn_left hy, k1, k5]; ring

/-- **One turn between the arguments of the flank and of the target.** -/
theorem turn_two (hv : N53_1Fin.valid G c) (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) (hb : LineP (wallLines c.p c.d).2) {x : ℝ}
    (hx : x ∈ Ico (c.newEdge .left) (c.newEdge .right)) (hf : Fl c.l c.cut x ∉ range (up c)) :
    Adm (gb f s c a) (thG (thE f s) (thF c.l c.cut) (gb f s c a)) x (c.newEdge .right) ∧
      ∃ S, Sc2 (gb f s c a) (thG (thE f s) (thF c.l c.cut) (gb f s c a)) x (c.newEdge .right) S ∧ S (x, c.newEdge .right) = -(2 * π) := by
  have hx' := Ico_subset_Icc_self hx
  have he : c.newEdge .right ∈ Icc (c.newEdge .left) (c.newEdge .right) := ⟨C.flank.lt.le, le_rfl⟩
  have hee : Fl c.l c.cut (c.newEdge .right) = up c h := C.flank.right
  have hP := C.raw.hP
  have hA := fk_adm hv C (off_flank C hx') hx.2.ne fun e => hf ⟨h, e.symm⟩
  obtain ⟨y, hy, ρ, hρ, hyρ⟩ := right_pt hv C
  have hB := fk_adm hv C (x := y) (fun z hz e => (N29_5Fin.range_notMem_sides hP ρ).2 (by rw [← hyρ, e]; exact C.flank.down z hz)) hy.ne'
    (fun e => hρ.ne (hP.inj (by rw [← hyρ, e])))
  have hM := gb_mid C t hx'
  have hE : Adm (lift f s) (thE f s) (a x) (a (c.newEdge .right)) := adm_E t.ch (fl_val t hx').1 (fl_val t he).1 (by
    rw [(fl_val t hx').2, (fl_val t he).2]; exact hA.ne')
  have hab : a x < a (c.newEdge .right) := t.bd.mono hx' he hx.2
  have hL := wall_late hP hρ
  rw [← hyρ] at hL
  have hX0 : (fun t => up c (h + t)) 0 = Fl c.l c.cut (c.newEdge .right) := by
    show up c (h + 0) = _
    rw [add_zero, hee]
  refine ⟨hM.adm hA hE, flank_const hA hB hx.2 hE hab (far_E t.ch) hM (hP.cont.comp (by fun_prop)).continuousOn
    (hP.hi.comp (tendsto_atTop_add_const_left _ h tendsto_id)) hX0
    (fun t' ht z hz e => off_T C ((C.raw.memP (h + t')).2 (by linarith)) (by rw [show up c (h + t') = lift f s z from e]; exact lift_mem t.ch hz)) (fun t' _ e => hf ⟨_, e⟩)
    (fun t' ht e => by
      have h1 : up c (h + t') = up c ρ := e.trans hyρ
      have := hP.inj h1; linarith) hL fun S hS => ?_⟩
  have := bank_const hv C hb hy hρ hyρ hB hS
  rw [this, add_zero]

end IGBlueprint.Lib.N53_3Fin.Fk
