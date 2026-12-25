import IGBlueprint.Lib.N29_12FinTest
import IGBlueprint.Lib.N29_12FinUniq
import IGBlueprint.Lib.N29_12FinShift
import IGBlueprint.Lib.N37_3CM
import IGBlueprint.Lib.PrintedR4AHalfField

/-!
# Half discs at real points: the line with the singularity is a line of a plane field

`follow_flat`: let `N` be a window in the lower half-plane in which the field `f` is `g` together with the singular
part on the principal branch, and in which `f` is the good plane field `H` up to the period. As long as it stays in
`N`, the line of `g` with the logarithm `u` and the angle `θ` is the line of `H` from `exp u` of the angle
`branchAngle k α θ u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

variable {k α β θ : ℝ} {F : WPField (sd k).r → PlaneRay} {hk : flowing k} {hG : PlaneGraph (sd k)}
  {U N : Window} {g f : Fld U} {H : PlaneField} {u : ℂ}

/-- The charge of the seed. -/
theorem flow_charge (hk : flowing k) (α β : ℝ) : (Seed.flow k α β).A = α := by
  have hl : lam k ≠ 0 := (IGBlueprint.Lib.N27_3.lam_pos' hk).ne'
  have hf : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have h : (2 - k + fullTurn * 0 / lam k + 2) * lam k / fullTurn - chi k = 0 :=
    IGBlueprint.Lib.N25_6Fin.flow_A hk.1
  have e1 : fullTurn * α / lam k * lam k = fullTurn * α := div_mul_cancel₀ _ hl
  have e2 : (2 - k + fullTurn * α / lam k + 2) * lam k =
      (2 - k + fullTurn * 0 / lam k + 2) * lam k + α * fullTurn := by
    rw [mul_zero, zero_div, add_zero]
    linear_combination e1
  show (2 - k + fullTurn * α / lam k + 2) * lam k / fullTurn - chi k = α
  rw [e2, add_div, mul_div_cancel_right₀ _ hf]
  linarith

/-- In the window `N` of the lower half-plane the field `f` is `g` with the singular part. -/
def Cut (α β : ℝ) (g f : Fld U) (N : Window) : Prop :=
  N ≤ U ∧ (∀ v ∈ points N, v.im < 0) ∧ ∀ ψ : Test U, (∀ w, ψ w ≠ 0 → w ∈ points N) →
    f ψ = g ψ + ∫ w, sing α β w * ψ w

theorem mem_slit {v : ℂ} (h : v.im < 0) : v ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr h.ne)

/-- **The conic field on a sheet**, from the field `f`. -/
theorem field_cut (hk : flowing k) (hC : Cut α β g f N) {L : Lab} (hL : L.ok U) (hLN : L.win ≤ N) {n : ℤ}
    {x : ℂ} (hx : x ∈ points L.win) (hlog : L.sh.log x = Complex.log x + n * (2 * π * Complex.I)) :
    L.sh.field L.win (.flow k α β) g = shift (restrictField L.win f) (-α * (2 * π * n)) := by
  obtain ⟨-, him, hf⟩ := hC
  let l : Sheet := ⟨0, fun w => Complex.log w + n * (2 * π * Complex.I)⟩
  have hl : l.over N := by
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · exact ((Complex.differentiableAt_log (mem_slit (him w hw))).add_const _).differentiableWithinAt
    · show Complex.exp (Complex.log w + n * (2 * π * Complex.I)) = w - 0
      have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (mem_slit (him w hw))
      rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_zero]
  have hlL : l.over L.win := IGBlueprint.Lib.N28_2Fin.over_mono hLN hl
  have hE : EqOn L.sh.log l.log (points L.win) := by
    refine sheet_eqOn (l := L.sh) (l' := l) rfl hL.over hlL ?_ hx hlog
    rw [L.points_win]; exact (convex_ball _ _).isPreconnected
  rw [field_eq hE]
  have e1 : l.insertion (.flow k α β) = fun w => sing α β w + -α * (2 * π * n) := by
    funext w
    show -(Seed.flow k α β).A * (Complex.log w + n * (2 * π * Complex.I)).im -
      β * (Complex.log w + n * (2 * π * Complex.I)).re = -α * w.arg - β * Real.log ‖w‖ + -α * (2 * π * n)
    have e2 : (n : ℂ) * (2 * π * Complex.I) = ((2 * π * n : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [flow_charge hk, e2, Complex.add_im, Complex.add_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.I_re, Complex.I_im, Complex.log_im, Complex.log_re]
    ring
  have h1 : ContinuousOn (l.insertion (.flow k α β)) (points L.win) :=
    IGBlueprint.Lib.N28_2Fin.continuousOn_insertion hlL _
  have h2 : ContinuousOn (sing α β) (points L.win) := by
    have h3 := h1.sub (continuousOn_const (c := -α * (2 * π * n)))
    refine h3.congr fun w _ => ?_
    show sing α β w = l.insertion (.flow k α β) w - -α * (2 * π * n)
    rw [e1]; ring
  refine N25_2.fld_ext fun ψ => ?_
  have hs : ∀ w, InteractingSLE.GFF.testIncl L.win U ψ w = ψ w := fun w =>
    congrFun (InteractingSLE.GFF.coe_testIncl hL.le ψ) w
  have h4 := hf (InteractingSLE.GFF.testIncl L.win U ψ) fun w hw => by
    rw [hs] at hw
    exact hLN (ψ.tsupport_subset (subset_tsupport _ hw))
  simp only [hs] at h4
  have h5 : Integrable fun w => sing α β w * ψ w :=
    IGBlueprint.Lib.N37_3.integrable_mul_test_of_loc
      (h2.locallyIntegrableOn L.win.isOpen.measurableSet) ψ
  have h6 : Integrable fun w => -α * (2 * π * n) * ψ w :=
    IGBlueprint.Lib.N37_3.integrable_mul_test_of_loc
      (continuousOn_const.locallyIntegrableOn L.win.isOpen.measurableSet) ψ
  have h7 : ∫ w, l.insertion (.flow k α β) w * ψ w =
      (∫ w, sing α β w * ψ w) + -α * (2 * π * n) * mass ψ := by
    rw [e1]
    have e3 : (fun w => (sing α β w + -α * (2 * π * n)) * ψ w) =
        fun w => sing α β w * ψ w + -α * (2 * π * n) * ψ w := by funext w; ring
    rw [e3, integral_add h5 h6, integral_const_mul]
    rfl
  show restrictField L.win g ψ + regular L.win (l.insertion (.flow k α β)) ψ = _
  rw [N25_2Pin.shift_apply, N25_2.restrictField_eq hL.le, N25_2.restrictField_eq hL.le,
    InteractingSLE.GFF.restrictDist_apply, InteractingSLE.GFF.restrictDist_apply,
    N25_2.regular_apply (h1.locallyIntegrableOn L.win.isOpen.measurableSet), h7, h4]
  ring

/-- **The good plane field of a sheet** is, up to a constant, the plane field `H`. -/
theorem near_plane (hk : flowing k) (hC : Cut α β g f N) (hfH : fieldCongr (sd k).r (restrictField N f) (restrictField N H))
    {L : Lab} (hL : L.ok U) {G : PlaneField} (hf : Fits k (.flow k α β) g L G) {n : ℤ} {x : ℂ}
    (hx : x ∈ points L.win) (hxN : x ∈ points N)
    (hlog : L.sh.log x = Complex.log x + n * (2 * π * Complex.I)) :
    ∃ δ > 0, fieldCongr (sd k).r
      (restrictField (ballWin x δ) (shift G (-(-α * (2 * π * n))))) (restrictField (ballWin x δ) H) := by
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero (mem_slit (hC.2.1 x hxN))
  obtain ⟨L', hL', hxL', hEq⟩ := exists_lab (N := L.win ⊓ N) (l := L.sh) rfl
    (IGBlueprint.Lib.N28_2Fin.over_mono inf_le_left hL.over) (x := x) ⟨hx, hxN⟩ hx0
  have h1 : L'.win ≤ L.win := hL'.le.trans inf_le_left
  have h2 : L'.win ≤ N := hL'.le.trans inf_le_right
  have hLU : L'.ok U := hL'.mono (inf_le_right.trans hC.1)
  have hf' : fieldCongr (sd k).r (L'.sh.field L'.win (.flow k α β) g) (restrictField L'.win G) := by
    rw [← field_eq hEq]; exact hf.restrict hL h1
  rw [field_cut hk hC hLU h2 hxL' ((hEq hxL').symm.trans hlog)] at hf'
  have h3 : fieldCongr (sd k).r (restrictField L'.win f)
      (restrictField L'.win (shift G (-(-α * (2 * π * n))))) := by
    obtain ⟨j, hj⟩ := hf'
    refine ⟨j, ?_⟩
    rw [restrict_shift le_top, hj, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
    congr 1; ring
  have h4 : fieldCongr (sd k).r (restrictField L'.win f) (restrictField L'.win H) := by
    have := fc_restrict h2 hfH
    rwa [restrict_restrict h2 hC.1, restrict_restrict h2 le_top] at this
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 L'.win.isOpen _ hxL'
  have h5 : ballWin x δ ≤ L'.win := by
    show points (ballWin x δ) ⊆ _
    rw [points_ball]; exact hsub
  refine ⟨δ, hδ, ?_⟩
  have h6 := fc_restrict h5 (fc_trans (fc_symm h3) h4)
  rwa [restrict_restrict h5 le_top, restrict_restrict h5 le_top] at h6

theorem branch_eq (n : ℤ) (hu : u = Complex.log (Complex.exp u) + n * (2 * π * Complex.I)) :
    θ + -α * (2 * π * n) / (sd k).σ = branchAngle k α θ u := by
  have h1 : u.im - (Complex.exp u).arg = 2 * π * n := by
    have e2 : (n : ℂ) * (2 * π * Complex.I) = ((2 * π * n : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 := congrArg Complex.im hu
    rw [e2, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, Complex.log_im] at h2
    linarith
  show θ + -α * (2 * π * n) / chi k = θ - α * (u.im - (Complex.exp u).arg) / chi k
  rw [h1]; ring

variable {w : ℂ}

/-- **A visit in `N`** has the germ of a line of `H`. -/
theorem germ_plane (hC : Cut α β g f N) (hfH : fieldCongr (sd k).r (restrictField N f) (restrictField N H))
    {n : ℤ} (hH : Gd hk hG F (θ + -α * (2 * π * n) / (sd k).σ) w H) {y : ℝ → ℂ} {t : ℝ}
    (hy : Fl hk hG F θ w (.flow k α β) g y t) (hyN : Complex.exp (y t) ∈ points N)
    (hlog : y t = Complex.log (Complex.exp (y t)) + n * (2 * π * Complex.I)) :
    ∃ j v, N28_4Fin.Germ (fun r => Complex.exp (y r)) (ln F (θ + -α * (2 * π * n) / (sd k).σ) (rs j) H) t v := by
  obtain ⟨L, G, -, -, -, hL, hg, hf, hx, hl, -, -, -⟩ := id hy
  obtain ⟨δ, hδ, hN⟩ := near_plane hk hC hfH hL hf hx hyN (hl.trans hlog)
  obtain ⟨i, v, v', -, -, hgm, -⟩ := hy.chart hL hg hf hx hl one_pos
  have e2 := ln_shift (F := F) hk θ (-α * (2 * π * n)) (rs i) G
  have h1 : ln F (θ + -α * (2 * π * n) / (sd k).σ) (sk w (i + 1)) (shift G (-(-α * (2 * π * n)))) v =
      Complex.exp (y t) := by
    show ln F _ (rs i) _ v = _
    rw [e2]; exact hgm.pos
  obtain ⟨j, s, s', -, -, hgm2, -⟩ := move_field (hg.shift (-α * (2 * π * n))) hH hN (i := i + 1) h1
    (half_pos hδ) (half_lt_self hδ)
  have hgm3 : N28_4Fin.Germ (ln F (θ + -α * (2 * π * n) / (sd k).σ) (rs i) (shift G (-(-α * (2 * π * n)))))
    (ln F (θ + -α * (2 * π * n) / (sd k).σ) (rs j) H) v s := hgm2
  rw [e2] at hgm3
  exact ⟨j, s, hgm.trans hgm3⟩

/-- **The beginning.** -/
theorem begin_plane (hC : Cut α β g f N) (hfH : fieldCongr (sd k).r (restrictField N f) (restrictField N H))
    {n : ℤ} (hH : Gd hk hG F (θ + -α * (2 * π * n) / (sd k).σ) (Complex.exp u) H)
    (hh : Gh (p := .flow k α β) hk hG F θ (Complex.exp u) g) {a : OffRay}
    (ha : a.continuation (.flow k α β) u (θ * chi k) g) (huN : Complex.exp u ∈ points N)
    (hu : u = Complex.log (Complex.exp u) + n * (2 * π * Complex.I)) (S : ℝ) :
    Co a.pos (ini (Complex.exp u) (ln F (θ + -α * (2 * π * n) / (sd k).σ) (Complex.exp u) H) S) 0 0 := by
  have hv : θ * (sd (Seed.flow k α β).q).σ = θ * chi k := rfl
  obtain ⟨d, l, hd, hin, hl0, hl, hlog, -⟩ := exists_travel (hC.1 huN) (c := u) rfl
  obtain ⟨s, hs, h1⟩ := ha.2.1 d hd hin l hl0 hl hlog
  obtain ⟨L, G, hL, hg, hf, hwin, hlogs, hread⟩ :=
    reading (p := .flow k α β) (hk := hk) (hG := hG) hv hh hd hl0 hl
  obtain ⟨T, R⟩ := hread 0 hin
  have hR : Ridge (ln F θ (Complex.exp u) G) (Complex.exp u) := (hg.rd 0).ridge
  have hac : Continuous a.pos := Complex.continuous_exp.comp ha.1.1
  have he : arc a.pos 0 s = arc (ini (Complex.exp u) (ln F θ (Complex.exp u) G) T) 0 1 := h1.trans R.read
  obtain ⟨σ, s0, -, hσ⟩ := fol_of_arcs hs one_pos hac.continuousOn
    (fun q hq => Fl.locArc (p := .flow k α β) (F := F) (hk := hk) (hG := hG)
      (fl_of_cont (p := .flow k α β) (hk := hk) (hG := hG) hv hh ha hq.1))
    (ini_continuous hR T).continuousOn (fun q hq => ini_arc hR hq.1) he
  have hwc : Complex.exp u ∈ points d.collar := inside_sub_collar d hd.1 (subset_closure hin)
  obtain ⟨δ, hδ, hN⟩ := near_plane hk hC hfH hL hf (by rw [hwin]; exact hwc) huN
    ((hlogs hwc).symm.trans (hlog.trans hu))
  obtain ⟨S₀, hS₀⟩ := eventually_atBot.1 (hR.bot.eventually (Metric.ball_mem_nhds (Complex.exp u) hδ))
  have e2 := ln_shift (F := F) hk θ (-α * (2 * π * n)) (Complex.exp u) G
  have hg' : Gd hk hG F θ (Complex.exp u) G := hg
  obtain ⟨A, A', -, e, he'⟩ := start_same ((hg'.shift (-α * (2 * π * n))).rd 0) (hH.rd 0) hN
    (by rw [points_ball]; exact Metric.mem_ball_self hδ) (t := S₀) fun q hq => by
      show ln F _ (Complex.exp u) _ q ∈ _
      rw [e2, points_ball]; exact hS₀ q hq
  change ∀ r : Iic A, ln F (θ + -α * (2 * π * n) / (sd k).σ) (Complex.exp u) H (e r : ℝ) =
    ln F (θ + -α * (2 * π * n) / (sd k).σ) (Complex.exp u) (shift G (-(-α * (2 * π * n)))) (r : ℝ) at he'
  rw [e2] at he'
  obtain ⟨ψ, h0, -, hψ⟩ := fol_ini_iso (z := Complex.exp u) e he' T S ⟨A, mem_Iic.2 le_rfl⟩
  exact Co.trans ⟨s, hs, σ, s0, hσ⟩ ⟨_, Real.exp_pos _, ψ, h0, hψ⟩

/-- **The line with the singularity is a line of the plane field** as long as it stays in `N`. -/
theorem follow_flat (hC : Cut α β g f N)
    (hfH : fieldCongr (sd k).r (restrictField N f) (restrictField N H))
    (hH : Gd hk hG F (branchAngle k α θ u) (Complex.exp u) H)
    (hh : Gh (p := .flow k α β) hk hG F θ (Complex.exp u) g) {a : OffRay}
    (ha : a.continuation (.flow k α β) u (θ * chi k) g) {T : ℝ} (hT : 0 < T)
    (hN : ∀ t ∈ Icc 0 T, a.pos t ∈ points N) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧
      Fol a.pos (ini (Complex.exp u) (ln F (branchAngle k α θ u) (Complex.exp u) H) 0) 0 T σ := by
  have hv : θ * (sd (Seed.flow k α β).q).σ = θ * chi k := rfl
  have hac : Continuous a.pos := Complex.continuous_exp.comp ha.1.1
  have ha0 : a.u 0 = u := ha.1.2.1 0 le_rfl
  -- the branch of the logarithm
  have hb : ∀ z : ℂ, ∃ m : ℤ, z = Complex.log (Complex.exp z) + m * (2 * π * Complex.I) := fun z =>
    Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero z)).symm
  have hbi : ∀ (z : ℂ) (m : ℤ), z = Complex.log (Complex.exp z) + m * (2 * π * Complex.I) →
      (z - Complex.log (Complex.exp z)).im = m * fullTurn := fun z m h => by
    have h2 : z - Complex.log (Complex.exp z) = ((2 * π * m : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination h
    rw [h2, Complex.im_ofReal_mul, Complex.I_im]
    unfold fullTurn; ring
  obtain ⟨n, hn⟩ := hb u
  have hlog : ∀ t ∈ Icc 0 T, a.u t = Complex.log (Complex.exp (a.u t)) + n * (2 * π * Complex.I) := by
    intro t ht
    have hc : ContinuousOn (fun t => (a.u t - Complex.log (Complex.exp (a.u t))).im) (Icc 0 T) := by
      refine Complex.continuous_im.comp_continuousOn (ha.1.1.continuousOn.sub fun q hq => ?_)
      exact (hac.continuousAt.clog (mem_slit (hC.2.1 _ (hN q hq)))).continuousWithinAt
    have h1 := IGBlueprint.Lib.N29_1.connected_turn_constant isPreconnected_Icc hc
      (fun q _ => by obtain ⟨m, hm⟩ := hb (a.u q); exact ⟨m, hbi _ m hm⟩)
      (x := 0) (y := t) ⟨le_rfl, hT.le⟩ ht
    obtain ⟨m, hm⟩ := hb (a.u t)
    have h2 : (a.u 0 - Complex.log (Complex.exp (a.u 0))).im = (n : ℝ) * fullTurn := by
      rw [ha0]; exact hbi u n hn
    have h3 : (n : ℝ) * fullTurn = m * fullTurn := h2.symm.trans (h1.trans (hbi _ m hm))
    have h4 : fullTurn ≠ 0 := by unfold fullTurn; positivity
    have h5 : n = m := by exact_mod_cast mul_right_cancel₀ h4 h3
    rw [h5]; exact hm
  rw [← branch_eq (k := k) (α := α) (θ := θ) n hn] at hH ⊢
  have h0N : Complex.exp u ∈ points N := by
    have := hN 0 ⟨le_rfl, hT.le⟩
    change Complex.exp (a.u 0) ∈ _ at this
    rwa [ha0] at this
  have hR : Ridge (ln F (θ + -α * (2 * π * n) / (sd k).σ) (Complex.exp u) H) (Complex.exp u) := (hH.rd 0).ridge
  set Y := ini (Complex.exp u) (ln F (θ + -α * (2 * π * n) / (sd k).σ) (Complex.exp u) H) 0 with hY
  have hYc : Continuous Y := ini_continuous hR 0
  obtain ⟨s₀, hs₀, σ₀, h0, hσ⟩ := begin_plane hC hfH hH hh ha h0N hn 0
  rcases le_or_gt T s₀ with hTs | hsT
  · exact ⟨σ₀, h0, hσ.mono' le_rfl hTs⟩
  set s₁ := s₀ / 2 with hs1
  have h1 : 0 < s₁ := half_pos hs₀
  have h2 : s₁ < s₀ := half_lt_self hs₀
  have ht₁ : 0 < σ₀ s₁ := by rw [← h0]; exact hσ.mono ⟨le_rfl, hs₀.le⟩ ⟨h1.le, h2.le⟩ h1
  -- the line of the plane field has no limit
  have hinf : Tendsto (fun r => ‖Y r‖) atTop atTop := by
    have h3 : Tendsto (fun r => ‖ln F (θ + -α * (2 * π * n) / (sd k).σ) (Complex.exp u) H (0 + Real.log r)‖)
        atTop atTop := by
      refine tendsto_norm_cobounded_atTop.comp (hR.top.comp ?_)
      simpa using Real.tendsto_log_atTop
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [hY, ini_pos hr]
  have hco : Co a.pos Y s₁ (σ₀ s₁) :=
    ⟨s₀, h2, σ₀, rfl, hσ.mono' h1.le le_rfl⟩
  obtain ⟨τ, hτ, hfol⟩ := follow (x := a.pos) (y := Y) (s := s₁) (t := σ₀ s₁) (B := T) hac.continuousOn hYc
    (fun b hb => ini_arc hR (ht₁.trans_le hb))
    (fun r _ hl => not_tendsto_atTop_of_tendsto_nhds hl.norm hinf)
    (fun q hq b hb hqb hc => by
      have hq0 : 0 < q := h1.trans hq.1
      have hqT : q ∈ Icc 0 T := ⟨hq0.le, hq.2.le⟩
      obtain ⟨j, v, hgm⟩ := germ_plane hC hfH hH
        (fl_of_cont (p := .flow k α β) (hk := hk) (hG := hG) hv hh ha hq0) (hN q hqT) (hlog q hqT)
      have hgY := germ_ini (z := Complex.exp u)
        (x := ln F (θ + -α * (2 * π * n) / (sd k).σ) (Complex.exp u) H) (T := 0) (ht₁.trans hb)
      refine (CR.germ hgm hgY (hH.cr (j + 1) 0 v (0 + Real.log b) ?_)).keep hc
      exact hgm.pos.trans (Eq.trans hqb hgY.pos.symm)) hco
  refine ⟨_, ?_, Fol.glue (hσ.mono' le_rfl h2.le) hfol h1.le (h2.le.trans hsT.le) hτ.symm⟩
  show (if (0 : ℝ) ≤ s₁ then σ₀ 0 else τ 0) = 0
  rw [ite_eq_left h1.le, h0]

end IGBlueprint.PrintedIV.HalfDisc
