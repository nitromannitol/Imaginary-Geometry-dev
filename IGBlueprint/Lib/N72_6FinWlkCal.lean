import IGBlueprint.Lib.N72_6FinWlkJnt

/-!
# Node 72.6, `WalkStep`: no extra full turn

`joint_far`: the joint lift between the tip and a far point is `arg F w - arg w`. `tip_turn`: let the curve `R` run from `0` to the tip `F 0` of the chart, off the image of
`F`. Then the secant from the tip to a point `F w`, followed from the principal argument at the time `0`, is `arg w` plus the joint lift. `no_turn`: the secants of the next
part of the walk are those of its picture plus the turn of the chart, exactly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N66_1Fin (Far farH far_plate far_lift slit_near)
open QuantumZipper (Hbar)

variable {F : ℂ → ℂ} {θ : ℂ → ℝ} {J : ℂ → ℂ → ℝ}

theorem farH_conn (R : ℝ) (hR : 0 ≤ R) : IsPreconnected (farH R) := by
  have h : farH R = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi R ×ˢ Ioo 0 π) := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      have h1' : 0 < z.im := h1
      have h0 : z ≠ 0 := by rintro rfl; simp at h1'
      refine ⟨(‖z‖, z.arg), ⟨h2, lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1'.le) fun h => ?_, Complex.arg_lt_pi_iff.2 (Or.inr h1'.ne')⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith
    · rintro ⟨⟨r, t⟩, ⟨h1, h2⟩, rfl⟩
      have hr : 0 < r := hR.trans_lt h1
      constructor
      · show 0 < ((r : ℂ) * Complex.exp (t * Complex.I)).im
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos hr (Real.sin_pos_of_mem_Ioo h2)
      · dsimp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; exact h1
  rw [h]
  exact ((convex_Ioi R).prod (convex_Ioo 0 π)).isPreconnected.image _ (by fun_prop)

/-- The argument along a segment of times, when the ratio stays near `1`. -/
theorem arg_run {c : ℝ} (hc : 0 ≤ c) {u : ℝ → ℂ} {x : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 c)) (hx : ContinuousOn x (Icc 0 c))
    (h : ∀ r ∈ Icc 0 c, ArgOf (x r) (u r)) (hs : ∀ r ∈ Icc 0 c, ‖u r / u 0 - 1‖ < 1) : x c - x 0 = (u c / u 0).arg := by
  have h0 : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hc⟩
  have hsl : ∀ r ∈ Icc 0 c, u r / u 0 ∈ Complex.slitPlane := fun r hr => slit_near (by rw [norm_sub_rev]; exact hs r hr)
  exact N5_3LiftBase.arg_lifts_eqOn (D := Icc 0 c) isPreconnected_Icc (f := fun r => u r / u 0) (a := fun r => x r - x 0) (b := fun r => (u r / u 0).arg)
    (hx.sub continuousOn_const) (fun r hr => ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun r => u r / u 0) (Complex.continuousAt_arg (hsl r hr))
      ((hu.div_const _) r hr)) (fun r hr => N27_1Fin.argOf_div' (h r hr) (h 0 h0)) (fun r hr => N27_3Fin.argOf_arg (Complex.slitPlane_ne_zero (hsl r hr))) h0
    (by rw [sub_self, div_self (h 0 h0).1, Complex.arg_one]) ⟨hc, le_rfl⟩

theorem ratio_near {M δ : ℝ} (hδ : 0 < δ) {A p p₀ : ℂ} (h1 : ‖p‖ ≤ M) (h2 : ‖p₀‖ ≤ M) (hA : M + 2 * M / δ < ‖A‖) :
    A - p₀ ≠ 0 ∧ ‖(A - p) / (A - p₀) - 1‖ < δ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h1
  have h3 : 2 * M / δ < ‖A - p₀‖ := by have := norm_sub_norm_le A p₀; linarith
  have h4 : 0 < ‖A - p₀‖ := lt_of_le_of_lt (by positivity) h3
  have h5 : A - p₀ ≠ 0 := norm_pos_iff.1 h4
  refine ⟨h5, ?_⟩
  rw [show (A - p) / (A - p₀) - 1 = (p₀ - p) / (A - p₀) by field_simp; ring, norm_div, div_lt_iff₀ h4]
  rw [div_lt_iff₀ hδ] at h3
  have := norm_sub_le p₀ p
  linarith

theorem arg_lim {α : Type*} {l : Filter α} {q : α → ℂ} (h : ∀ ε > 0, ∀ᶠ w in l, ‖q w - 1‖ < ε) : Tendsto (fun w => (q w).arg) l (𝓝 0) := by
  have h1 : Tendsto q l (𝓝 1) := Metric.tendsto_nhds.2 fun ε hε => by simpa only [dist_eq_norm] using h ε hε
  have := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h1
  rwa [Complex.arg_one] at this

abbrev linf : Filter ℂ := Bornology.cobounded ℂ ⊓ 𝓟 H

theorem linf_far (M : ℝ) : ∀ᶠ w : ℂ in linf, M < ‖w‖ :=
  (tendsto_norm_atTop_iff_cobounded.2 tendsto_id |>.eventually (eventually_gt_atTop M)).filter_mono inf_le_left

theorem linf_map (h : Plate F θ) (M : ℝ) : ∀ᶠ w : ℂ in linf, M < ‖F w‖ :=
  (h.far.eventually (eventually_gt_atTop M)).filter_mono (inf_le_inf_left _ (principal_mono.2 fun _ => up_sub))

theorem linf_mem : ∀ᶠ w : ℂ in linf, w ∈ H := mem_inf_of_right (mem_principal_self _)

instance linf_ne : linf.NeBot := by
  have h : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (atTop ⊓ 𝓟 (Ioi 0)) linf := by
    refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 (mem_inf_of_right fun y hy => ?_)⟩
    · refine (tendsto_abs_atTop_atTop.mono_left inf_le_left).congr fun y => ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · show 0 < ((y : ℂ) * Complex.I).im
      simpa using hy
  have h1 : (atTop ⊓ 𝓟 (Ioi (0 : ℝ))).NeBot := by
    rw [inf_eq_left.2 (le_principal_iff.2 (Ioi_mem_atTop 0))]; infer_instance
  exact h.neBot

/-- **The joint lift between the tip and a far point.** -/
theorem joint_far (h : Plate F θ) (ht : ∀ e, FarTame e F θ) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H))
    (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w)) (j3 : ∀ w ∈ H, J w w = θ w) :
    Tendsto (fun w => J 0 w + w.arg - (F w).arg) linf (𝓝 0) := by
  obtain ⟨R, hR⟩ := far_plate h ht
  obtain ⟨T, t1, t2, t3⟩ := far_lift hR
  have hR0 := hR.pos
  set z₀ : ℂ := ((2 * R + 1 : ℝ) : ℂ) * Complex.I with hz₀
  have z1 : z₀ ∈ farH (2 * R) := by
    constructor
    · show 0 < (((2 * R + 1 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.im_ofReal_mul, Complex.I_im]; linarith
    · rw [hz₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hz₀H : z₀ ∈ H := z1.1
  -- the lift near infinity is the joint lift
  have e1 : ∀ w ∈ farH (2 * R), w ≠ z₀ → T z₀ w = J z₀ w := fun w hw hne => by
    have h1 := N5_3LiftBase.arg_lifts_eqOn (D := farH (2 * R)) (farH_conn _ (by linarith)) (f := fun w => dd F z₀ w) (a := Function.update (T z₀) z₀ (θ z₀)) (b := J z₀)
      (fun w hw => by
        by_cases e : w = z₀
        · rw [e]; exact (continuousAt_update_same.2 (t2 z₀ z1)).continuousWithinAt
        · refine ((continuousWithinAt_update_of_ne e).2 ?_)
          have h2 : ContinuousAt (Function.uncurry T) (z₀, w) := t1.1.continuousAt (by
            filter_upwards [((N66_1Fin.farH_open _).prod (N66_1Fin.farH_open _)).mem_nhds ⟨z1, hw⟩, (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
              (show (z₀, w).1 ≠ (z₀, w).2 from Ne.symm e)] with p hp hq using ⟨hp.1, hp.2, hq⟩)
          exact (h2.comp (f := fun w => (z₀, w)) (by fun_prop)).continuousWithinAt)
      (j1.comp (f := fun w : ℂ => (z₀, w)) (by fun_prop) fun w hw => ⟨up_sub hz₀H, hw.1⟩)
      (fun w hw => by
        by_cases e : w = z₀
        · rw [e, Function.update_self, dd_same]; exact h.lift.2 _ hz₀H
        · rw [Function.update_of_ne e, dd_ne (Ne.symm e)]; exact (t1.2 z₀ z1 w hw (Ne.symm e)).1)
      (fun w hw => j2 _ (up_sub hz₀H) _ hw.1) z1 (by rw [Function.update_self, j3 _ hz₀H]) hw
    rwa [Function.update_of_ne hne] at h1
  -- from `z₀` to `0`
  let P : ℝ → ℂ := fun r => ((1 - r : ℝ) : ℂ) * z₀
  have hPc : Continuous P := by unfold P; fun_prop
  have hPm : ∀ r ∈ Icc (0 : ℝ) 1, P r ∈ Hbar := fun r hr => by
    show 0 ≤ (((1 - r : ℝ) : ℂ) * z₀).im
    rw [Complex.im_ofReal_mul]; exact mul_nonneg (by linarith [hr.2]) (le_of_lt hz₀H)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cont.comp hPc.continuousOn hPm)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hPc.continuousOn (s := Icc (0 : ℝ) 1))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have near : ∀ ε > 0, ∀ᶠ w in linf, ∀ r ∈ Icc (0 : ℝ) 1, ‖dd F (P r) w / dd F (P 0) w - 1‖ < ε := fun ε hε => by
    set δ := min ε 1 / 4 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 4 := by have := min_le_right ε 1; linarith
    have hδε : 4 * δ ≤ ε := by have := min_le_left ε 1; linarith
    filter_upwards [linf_far (M₂ + 2 * M₂ / δ), linf_map h (M₁ + 2 * M₁ / δ), linf_far M₂] with w w1 w2 w3 r hr
    obtain ⟨a1, a2⟩ := ratio_near hδ0 (hM₁ r hr) (hM₁ 0 h01) w2
    obtain ⟨b1, b2⟩ := ratio_near hδ0 (hM₂ 0 h01) (hM₂ r hr) w1
    have n1 : ∀ r ∈ Icc (0 : ℝ) 1, P r ≠ w := fun r hr e => by have := hM₂ r hr; rw [e] at this; linarith
    have b3 : w - P 0 ≠ 0 := sub_ne_zero.2 (n1 0 h01).symm
    rw [dd_ne (n1 r hr), dd_ne (n1 0 h01), show (F w - F (P r)) / (w - P r) / ((F w - F (P 0)) / (w - P 0)) - 1 =
      ((F w - F (P r)) / (F w - F (P 0)) - 1) * ((w - P 0) / (w - P r) - 1) + ((F w - F (P r)) / (F w - F (P 0)) - 1) + ((w - P 0) / (w - P r) - 1) by
        have a1' : F w - F (P 0) ≠ 0 := a1
        field_simp; ring]
    have a2' : ‖(F w - F (P r)) / (F w - F (P 0)) - 1‖ < δ := a2
    refine (norm_add₃_le).trans_lt ?_
    rw [norm_mul]
    have := mul_le_mul a2'.le b2.le (norm_nonneg _) hδ0.le
    nlinarith
  have e2 : ∀ᶠ w in linf, J 0 w - J z₀ w = (dd F (P 1) w / dd F (P 0) w).arg := by
    filter_upwards [near 1 one_pos, linf_mem] with w w1 w2
    have h1 := arg_run zero_le_one (u := fun r => dd F (P r) w) (x := fun r => J (P r) w)
      ((dd_cont h).comp (f := fun r => (P r, w)) (hPc.prodMk continuous_const).continuousOn fun r hr => ⟨hPm r hr, w2⟩)
      (j1.comp (f := fun r => (P r, w)) (hPc.prodMk continuous_const).continuousOn fun r hr => ⟨hPm r hr, w2⟩) (fun r hr => j2 _ (hPm r hr) _ w2) w1
    have p0 : P 0 = z₀ := by simp [P]
    have p1 : P 1 = 0 := by simp [P]
    rwa [p0, p1] at h1 ⊢
  have e3 : Tendsto (fun w => (dd F (P 1) w / dd F (P 0) w).arg) linf (𝓝 0) := arg_lim fun ε hε => (near ε hε).mono fun w hw => hw 1 h11
  have h4 := (t3 z₀ z1).add e3
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [e2, linf_mem, linf_far (2 * R), linf_far ‖z₀‖] with w w1 w2 w3 w4
  rw [← w1, e1 w ⟨w2, w3⟩ fun e => by rw [e] at w4; exact lt_irrefl _ w4]; ring

/-- **The secant from the tip.** -/
theorem tip_turn (h : Plate F θ) (ht : ∀ e, FarTame e F θ) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H))
    (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w)) (j3 : ∀ w ∈ H, J w w = θ w) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {R : ℝ → ℂ} (hR : ContinuousOn R (Icc 0 t₀))
    (R0 : R 0 = 0) (Rt : F 0 = R t₀) (off : ∀ s ∈ Icc 0 t₀, ∀ w ∈ H, R s ≠ F w) {w : ℂ} (hw : w ∈ H) {x : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 t₀))
    (hx1 : ∀ s ∈ Icc 0 t₀, ArgOf (x s) (F w - R s)) (hx0 : x 0 = (F w).arg) : x t₀ = w.arg + J 0 w := by
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have h0 : (0 : ℝ) ∈ Icc 0 t₀ := ⟨le_rfl, ht₀⟩
  have h1 : t₀ ∈ Icc 0 t₀ := ⟨ht₀, le_rfl⟩
  have hne : ∀ {w : ℂ}, w ∈ H → w ≠ 0 := fun hw e => by rw [e] at hw; exact lt_irrefl (0 : ℝ) hw
  have hsl : ∀ {w : ℂ}, w ∈ H → w ∈ Complex.slitPlane := fun hw => Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hw))
  have hup : ∀ w ∈ H, F w ∈ H := fun w hw => h.up hw
  have cF : ContinuousOn F H := h.hol.continuousOn
  have cu : ContinuousOn (fun p : ℝ × ℂ => F p.2 - R p.1) (Icc 0 t₀ ×ˢ H) :=
    (cF.comp continuousOn_snd fun p hp => hp.2).sub (hR.comp continuousOn_fst fun p hp => hp.1)
  obtain ⟨B, b1, b2, b3⟩ := N5_3LiftBase.exists_arg_lift_convex ((convex_Icc 0 t₀).prod conv_H) cu (fun p hp => sub_ne_zero.2 (off _ hp.1 _ hp.2).symm)
    (z₀ := ((0 : ℝ), Complex.I)) ⟨h0, hI⟩ (a₀ := (F Complex.I).arg) (by dsimp only; rw [R0, sub_zero]; exact N27_3Fin.argOf_arg (hne (hup _ hI)))
  have carg : ∀ {g : ℂ → ℂ}, ContinuousOn g H → MapsTo g H H → ContinuousOn (fun w => (g w).arg) H := fun {g} hg hm w hw =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := g) (Complex.continuousAt_arg (hsl (hm hw))) (hg w hw)
  -- the time `0`
  have B0 : ∀ w ∈ H, B (0, w) = (F w).arg := fun w hw =>
    N5_3LiftBase.arg_lifts_eqOn (D := H) conv_H.isPreconnected (f := F) (a := fun w => B (0, w)) (b := fun w => (F w).arg)
      (b1.comp (f := fun w : ℂ => ((0 : ℝ), w)) (by fun_prop) fun w hw => ⟨h0, hw⟩) (carg cF h.up)
      (fun w hw => by have := b3 (0, w) ⟨h0, hw⟩; rwa [R0, sub_zero] at this) (fun w hw => N27_3Fin.argOf_arg (hne (hup w hw))) hI b2 hw
  have secB : ∀ w ∈ H, ContinuousOn (fun s => B (s, w)) (Icc 0 t₀) := fun w hw => b1.comp (f := fun s : ℝ => (s, w)) (by fun_prop) fun s hs => ⟨hs, hw⟩
  -- the time `t₀`, far out
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  have near : ∀ ε > 0, ∀ᶠ w in linf, ∀ s ∈ Icc 0 t₀, ‖(F w - R s) / (F w - R 0) - 1‖ < ε := fun ε hε => by
    filter_upwards [linf_map h (M + 2 * M / ε)] with w hw s hs using (ratio_near hε (hM s hs) (hM 0 h0) hw).2
  have e1 : ∀ᶠ w in linf, B (t₀, w) - (F w).arg = ((F w - R t₀) / (F w - R 0)).arg := by
    filter_upwards [near 1 one_pos, linf_mem] with w w1 w2
    rw [← B0 w w2]
    exact arg_run ht₀ (u := fun s => F w - R s) (x := fun s => B (s, w)) (continuousOn_const.sub hR) (secB w w2) (fun s hs => b3 (s, w) ⟨hs, w2⟩) w1
  have e2 := (arg_lim fun ε hε => (near ε hε).mono fun w hw => hw t₀ h1).congr' (e1.mono fun w hw => hw.symm)
  -- the two lifts
  obtain ⟨n, hn⟩ := N29_7Fin.arg_const (S := H) conv_H.isPreconnected (x := fun w => B (t₀, w)) (y := fun w => w.arg + J 0 w) (z := fun w => F w - F 0)
    (b1.comp (f := fun w : ℂ => (t₀, w)) (by fun_prop) fun w hw => ⟨h1, hw⟩)
    ((carg continuousOn_id fun _ h => h).add (j1.comp (f := fun w : ℂ => ((0 : ℂ), w)) (by fun_prop) fun w hw => ⟨N27_4Fin.real_mem_Hbar 0, hw⟩))
    (fun w hw => by rw [Rt]; exact b3 (t₀, w) ⟨h1, hw⟩)
    (fun w hw => by
      have h2 := N27_3Fin.argOf_mul (N27_3Fin.argOf_arg (hne hw)) (j2 0 (by simpa using N27_4Fin.real_mem_Hbar 0) w hw)
      have h3 := dd_mul (g := F) (hne hw).symm
      rw [sub_zero] at h3
      rwa [h3] at h2)
  have h3 : Tendsto (fun _ : ℂ => (n : ℝ) * (2 * π)) linf (𝓝 0) := by
    have h4 := e2.sub (joint_far h ht j1 j2 j3)
    rw [sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [linf_mem] with w hw
    have := hn w hw
    rw [this]; ring
  have h4 : (n : ℝ) * (2 * π) = 0 := tendsto_nhds_unique tendsto_const_nhds h3
  have h5 := hn w hw
  rw [h4, add_zero] at h5
  rw [← h5]
  exact N5_3LiftBase.arg_lifts_eqOn (D := Icc 0 t₀) isPreconnected_Icc (f := fun s => F w - R s) (a := x) (b := fun s => B (s, w)) hx (secB w hw) hx1
    (fun s hs => b3 (s, w) ⟨hs, hw⟩) h0 (by rw [hx0, B0 w hw]) h1

/-- The normalised secant from the origin is the principal argument. -/
theorem first_arg {y : ℝ} {z : ℂ} (hz : z ∈ H) (hy : y ∈ Icc 0 π) (h : ArgOf y z) : y = z.arg := by
  obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff h (N27_3Fin.argOf_arg h.1)
  have h1 : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (le_of_lt hz)) fun e => by
    have h2 : 0 < z.im := hz
    rw [(Complex.arg_eq_zero_iff.1 e.symm).2] at h2; exact lt_irrefl _ h2
  have h2 : z.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr (ne_of_gt hz))
  have hp := Real.pi_pos
  unfold fullTurn at hj
  have h3 : j = 0 := by
    have a1 : (j : ℝ) < 1 := by by_contra hc; nlinarith [not_lt.1 hc, hy.2]
    have a2 : (-1 : ℝ) < j := by by_contra hc; nlinarith [not_lt.1 hc, hy.1]
    have a1' : j < 1 := by exact_mod_cast a1
    have a2' : -1 < j := by exact_mod_cast a2
    omega
  rw [h3, Int.cast_zero, zero_mul] at hj
  linarith

/-- **No extra full turn.** -/
theorem no_turn (h : Plate F θ) (ht : ∀ e, FarTame e F θ) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H))
    (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w)) (j3 : ∀ w ∈ H, J w w = θ w) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {R : ℝ → ℂ} {β : ℝ → ℝ → ℝ}
    (hR : ContinuousOn R (Icc 0 t₀)) (R0 : R 0 = 0) (Rt : F 0 = R t₀) (off : ∀ s ∈ Icc 0 t₀, ∀ w ∈ H, R s ≠ F w)
    (hβ : liftedSecants (Ico 0 1) R β) (hβ0 : ∀ t ∈ Ioo (0 : ℝ) 1, β 0 t ∈ Icc 0 π)
    {X : ℝ → ℂ} {a : ℝ → ℝ → ℝ} {r₁ : ℝ} (hr₁ : r₁ < 1) (hX : ContinuousOn X (Icc 0 r₁)) (X0 : X 0 = 0) (Xi : InjOn X (Icc 0 r₁)) (Xu : ∀ r ∈ Icc 0 r₁, X r ∈ Hbar)
    (ha : liftedSecants (Ico 0 1) X a) (ha0 : ∀ r ∈ Ioo (0 : ℝ) 1, a 0 r = (X r).arg)
    {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Icc 0 r₁)) (hζm : StrictMonoOn ζ (Icc 0 r₁)) (ζ0 : ζ 0 = t₀) (hζ1 : ∀ r ∈ Icc 0 r₁, ζ r ∈ Ico t₀ 1)
    (hF : ∀ r ∈ Icc 0 r₁, R (ζ r) = F (X r)) {r r' : ℝ} (hr : 0 ≤ r) (hrr : r < r') (hr' : r' ≤ r₁) (hH : X r' ∈ H) :
    β (ζ r) (ζ r') = a r r' + J (X r) (X r') := by
  have m' : r' ∈ Icc 0 r₁ := ⟨hr.trans hrr.le, hr'⟩
  have m0 : (0 : ℝ) ∈ Icc 0 r₁ := ⟨le_rfl, m'.1.trans hr'⟩
  have p' : 0 < r' := hr.trans_lt hrr
  have t1 := hζ1 r' m'
  have t2 : t₀ < ζ r' := by rw [← ζ0]; exact hζm m0 m' p'
  have t0 : 0 < ζ r' := ht₀.trans_lt t2
  have hFH : F (X r') ∈ H := h.up hH
  have dom : ∀ s ∈ Icc 0 t₀, (s, ζ r') ∈ secantDomain (Ico (0 : ℝ) 1) := fun s hs => ⟨⟨hs.1, (hs.2.trans_lt t2).trans t1.2⟩, ⟨t0.le, t1.2⟩, hs.2.trans_lt t2⟩
  -- the secant from the tip
  have h1 : β t₀ (ζ r') = (X r').arg + J 0 (X r') :=
    tip_turn h ht j1 j2 j3 ht₀ hR R0 Rt off hH (x := fun s => β s (ζ r')) (hβ.1.comp (f := fun s : ℝ => (s, ζ r')) (by fun_prop) dom)
      (fun s hs => by have := hβ.2 _ (dom s hs); dsimp only at this; rwa [hF r' m'] at this) (by
        have h2 := hβ.2 _ (dom 0 ⟨le_rfl, ht₀⟩)
        rw [R0, sub_zero, hF r' m'] at h2
        exact first_arg hFH (hβ0 _ ⟨t0, t1.2⟩) h2)
  have hs : Icc 0 r ⊆ Icc 0 r₁ := Icc_subset_Icc le_rfl (hrr.le.trans hr')
  have dX : ∀ q ∈ Icc 0 r, (q, r') ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq => ⟨⟨hq.1, (hs hq).2.trans_lt hr₁⟩, ⟨p'.le, hr'.trans_lt hr₁⟩, hq.2.trans_lt hrr⟩
  have dR : ∀ q ∈ Icc 0 r, (ζ q, ζ r') ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
    ⟨⟨ht₀.trans (hζ1 q (hs hq)).1, (hζ1 q (hs hq)).2⟩, ⟨t0.le, t1.2⟩, hζm (hs hq) m' (hq.2.trans_lt hrr)⟩
  exact N5_3LiftBase.arg_lifts_eqOn (D := Icc 0 r) isPreconnected_Icc (f := fun q => F (X r') - F (X q)) (a := fun q => β (ζ q) (ζ r')) (b := fun q => a q r' + J (X q) (X r'))
    (hβ.1.comp (f := fun q : ℝ => (ζ q, ζ r')) ((hζ.mono hs).prodMk continuousOn_const) dR)
    ((ha.1.comp (f := fun q : ℝ => (q, r')) (by fun_prop) dX).add (j1.comp (f := fun q : ℝ => (X q, X r')) ((hX.mono hs).prodMk continuousOn_const)
      fun q hq => ⟨Xu q (hs hq), hH⟩))
    (fun q hq => by have := hβ.2 _ (dR q hq); dsimp only at this; rwa [hF r' m', hF q (hs hq)] at this)
    (fun q hq => by
      have hne : X q ≠ X r' := fun e => (hq.2.trans_lt hrr).ne (Xi (hs hq) m' e)
      have h2 := N27_3Fin.argOf_mul (ha.2 _ (dX q hq)) (j2 _ (Xu q (hs hq)) _ hH)
      dsimp only at h2
      rwa [dd_mul hne] at h2)
    (z₀ := 0) ⟨le_rfl, hr⟩ (by rw [ζ0, h1, ha0 r' ⟨p', hr'.trans_lt hr₁⟩, X0]) ⟨hr, le_rfl⟩

end IGBlueprint.Lib.N72_6Fin
