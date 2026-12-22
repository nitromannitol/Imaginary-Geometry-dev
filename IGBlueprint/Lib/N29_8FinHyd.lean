import IGBlueprint.Lib.N29_7FinOld

/-!
# Node 29.8: secants of a hydrodynamic chart

`exists_secArg`: the normalized argument of the secants of a univalent map of the half-plane which stays
near the identity. `sec_tip`: between the tip of a curve and a later point it is the secant argument of
the curve, normalized at its real starting point, minus the argument in the chart.
`Lam_next`: the same for the logarithmic cover, between the tip and a later tip.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin

/-- **The tip and a later tip in the logarithmic cover.** -/
theorem Lam_next {e : PlaneRay} (h : Fine e) {s : ℝ} {c : ℝ≥0} (hc : 0 < c) :
    Lam e s (((-e.U s : ℝ) : ℂ), om e s c) =
      arc e s (s + c) - (om e s c - ((-e.U s : ℝ) : ℂ)).arg := by
  set y : ℂ := ((-e.U s : ℝ) : ℂ) with hyd
  have hL := Lam_spec h.gen s
  have hv : Vis e s y := vis_tip h.gen h.ne s
  have hy : Psi e s y = e.tipLog s := Psi_tip e s
  have hvo := vis_om h.gen h.ne s
  have hPo := Psi_om h.gen h.ne s
  have hT : ∀ c ∈ Ioi (0 : ℝ≥0), s < s + (c : ℝ) := fun c hc => by
    have : (0 : ℝ) < c := NNReal.coe_pos.2 hc
    linarith
  have hTp : ∀ c ∈ Ioi (0 : ℝ≥0), (y, om e s c) ∈ Tp e s := fun c hc => Or.inr ⟨hv, hvo c, by
    simp only
    rw [hy, hPo]
    exact fun h0 => (hT c hc).ne (h.line.inj h0)⟩
  have hne : ∀ c ∈ Ioi (0 : ℝ≥0), om e s c ≠ y := fun c hc h0 => by
    refine (hT c hc).ne (h.line.inj ?_)
    rw [← hPo, h0, hy]
  have hsec : ∀ c ∈ Ioi (0 : ℝ≥0), om e s c - y ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun c hc =>
    ⟨by rw [Complex.sub_im, hyd, Complex.ofReal_im, sub_zero]; exact (hvo c).1, sub_ne_zero.2 (hne c hc)⟩
  have hx : ContinuousOn (fun c : ℝ≥0 => Lam e s (y, om e s c)) (Ioi 0) :=
    hL.cont.comp (f := fun c : ℝ≥0 => (y, om e s c)) (continuous_const.prodMk (om_cont h.gen s)).continuousOn
      fun c hc => hTp c hc
  have hy' : ContinuousOn (fun c : ℝ≥0 => arc e s (s + c) - (om e s c - y).arg) (Ioi 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (arc_cont h).comp (f := fun c : ℝ≥0 => (s, s + (c : ℝ))) (by fun_prop) fun c hc =>
        ⟨mem_univ _, mem_univ _, hT c hc⟩
    · exact contOn_arg.comp ((om_cont h.gen s).sub continuous_const).continuousOn fun c hc => hsec c hc
  obtain ⟨j, hj⟩ := arg_const isPreconnected_Ioi hx hy' (fun c hc => hL.arg _ (hTp c hc)) (fun c hc => by
    simp only
    rw [dslope_of_ne _ (hne c hc), slope_def_field, hy, hPo]
    exact argOf_div (arc_arg h (hT c hc)) (argOf_principal (hsec c hc).2))
  obtain ⟨R, hR⟩ := hL.norm y hv
  obtain ⟨T, hT'⟩ := arc_late h s
  obtain ⟨d, ⟨hc1, hc2⟩, hc3⟩ := (((om_infty h.gen h.log s).eventually (eventually_ge_atTop R)).and
    ((tendsto_atTop_add_const_left _ s (NNReal.tendsto_coe_atTop.2 tendsto_id)).eventually
      (eventually_ge_atTop T)) |>.and (eventually_gt_atTop 0)).exists
  have h1 := hj d hc3
  have h2 := abs_lt.1 (hR _ hc1)
  have h3 := abs_lt.1 (hT' _ hc2).2
  have h4 := arg_mem (hsec d hc3).1
  have hpi := Real.pi_pos
  have h5 := eq_of_near_turn h1 (by
    simp only [id] at h3 ⊢
    rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2])
  have h6 : (j : ℝ) * (2 * π) = 0 := by linarith
  have h7 := hj c hc
  simp only [h6, add_zero] at h7
  exact h7

/-- A univalent map of the half-plane at bounded distance from the identity. -/
structure NearId (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F H
  inj : InjOn F H
  cont : ContinuousOn F {z | 0 ≤ z.im}
  near : ∃ C, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.im → ‖F z - z‖ ≤ C

/-- Pairs at which the secant has a direction. -/
def Tq (F : ℂ → ℂ) : Set (ℂ × ℂ) := {p | p ∈ H ×ˢ H ∨ (0 ≤ p.1.im ∧ 0 ≤ p.2.im ∧ F p.1 ≠ F p.2)}

structure SecArg (F : ℂ → ℂ) (Λ : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn Λ (Tq F)
  arg : ∀ p ∈ Tq F, ArgOf (Λ p) (dslope F p.1 p.2)
  norm : ∀ u : ℂ, 0 ≤ u.im → ∃ R, ∀ v : ℂ, R ≤ v.im → |Λ (u, v)| < π / 2
  high : ∃ R > 0, ∀ u v : ℂ, R ≤ u.im → R ≤ v.im → |Λ (u, v)| < π / 2

/-- A continuous argument of a function which stays near `1`. -/
theorem near_one {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {x : X → ℝ}
    (hx : ContinuousOn x S) {z : X → ℂ} (hz : ContinuousOn z S) (h1 : ∀ u ∈ S, ArgOf (x u) (z u))
    (hn : ∀ u ∈ S, ‖z u - 1‖ ≤ 1 / 2) : ∃ j : ℤ, ∀ u ∈ S, |x u - j * (2 * π)| < π / 2 := by
  have hre : ∀ u ∈ S, 0 < (z u).re := fun u hu => by
    have h3 := (Complex.abs_re_le_norm (z u - 1)).trans (hn u hu)
    rw [Complex.sub_re, Complex.one_re] at h3
    linarith [(abs_le.1 h3).1]
  obtain ⟨j, hj⟩ := arg_const hS hx (y := fun u => (z u).arg)
    (fun u hu => (Complex.continuousAt_arg (Or.inl (hre u hu))).tendsto.comp (hz u hu)) h1
    (fun u hu => argOf_principal fun h => by have := hre u hu; rw [h] at this; simp at this)
  refine ⟨j, fun u hu => ?_⟩
  rw [hj u hu, add_sub_cancel_right]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre u hu))

theorem im_nonneg_closure : {z : ℂ | 0 ≤ z.im} ⊆ closure H := fun _ hz => H_mem_closure hz

namespace NearId
variable {F : ℂ → ℂ} (h : NearId F)
include h

theorem ds_ne {p : ℂ × ℂ} (hp : p ∈ Tq F) : dslope F p.1 p.2 ≠ 0 := by
  rcases hp with hp | hp
  · exact N29_5Fin.dslope_ne_zero H_open h.diff h.inj hp.1 hp.2
  · have hne : p.2 ≠ p.1 := fun h0 => hp.2.2 (by rw [h0])
    rw [dslope_of_ne _ hne, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm hp.2.2)) (sub_ne_zero.2 hne)

theorem ds_cont : ContinuousOn (fun p : ℂ × ℂ => dslope F p.1 p.2) (Tq F) := by
  rintro p (hp | hp)
  · exact ((N29_5Fin.continuousOn_dslope H_open h.diff).continuousAt
      ((H_open.prod H_open).mem_nhds hp)).continuousWithinAt
  · have hne : p.2 ≠ p.1 := fun h0 => hp.2.2 (by rw [h0])
    have hsub : Tq F ⊆ {z : ℂ | 0 ≤ z.im} ×ˢ {z : ℂ | 0 ≤ z.im} := by
      rintro q (hq | hq)
      · exact ⟨le_of_lt (show 0 < q.1.im from hq.1), le_of_lt (show 0 < q.2.im from hq.2)⟩
      · exact ⟨hq.1, hq.2.1⟩
    have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => (F q.2 - F q.1) / (q.2 - q.1)) (Tq F) p := by
      refine ContinuousWithinAt.div ?_ ?_ (sub_ne_zero.2 hne)
      · exact (((h.cont p.2 hp.2.1).comp continuousWithinAt_snd (fun q hq => (hsub hq).2)).sub
          ((h.cont p.1 hp.1).comp continuousWithinAt_fst (fun q hq => (hsub hq).1)))
      · exact (continuous_snd.sub continuous_fst).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ ?_
    · have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.2 ≠ q.1 :=
        (continuous_snd.sub continuous_fst).continuousAt.eventually_ne (sub_ne_zero.2 hne) |>.mono
          fun q hq => sub_ne_zero.1 hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with q hq
      rw [dslope_of_ne _ hq, slope_def_field]
    · rw [dslope_of_ne _ hne, slope_def_field]

theorem ds_far : ∃ C > 0, ∀ u v : ℂ, 0 ≤ u.im → 0 ≤ v.im → C ≤ ‖v - u‖ → (u, v) ∈ Tq F ∧
    ‖dslope F u v - 1‖ ≤ 1 / 2 := by
  obtain ⟨C, hC, hn⟩ := h.near
  refine ⟨4 * C, by linarith, fun u v hu hv hd => ?_⟩
  have hpos : 0 < ‖v - u‖ := by linarith
  have hne : v ≠ u := sub_ne_zero.1 (norm_pos_iff.1 hpos)
  have h1 : ‖(F v - F u) - (v - u)‖ ≤ 2 * C := by
    rw [show (F v - F u) - (v - u) = (F v - v) - (F u - u) by ring]
    linarith [norm_sub_le (F v - v) (F u - u), hn u hu, hn v hv]
  refine ⟨Or.inr ⟨hu, hv, fun he => ?_⟩, ?_⟩
  · simp only at he
    rw [he, sub_self, zero_sub, norm_neg] at h1
    linarith
  · rw [dslope_of_ne _ hne, slope_def_field, show (F v - F u) / (v - u) - 1 =
      ((F v - F u) - (v - u)) / (v - u) by
        rw [sub_div (F v - F u), div_self (sub_ne_zero.2 hne)], norm_div,
      div_le_iff₀ hpos]
    linarith

theorem ds_high : ∃ R > 0, ∀ u v : ℂ, R ≤ u.im → R ≤ v.im → ‖dslope F u v - 1‖ ≤ 1 / 2 := by
  obtain ⟨C, hC, hn⟩ := h.near
  set g : ℂ → ℂ := fun y => F y - y with hgd
  have hd : ∀ y : ℂ, 0 < y.im → DifferentiableAt ℂ g y := fun y hy =>
    (h.diff.differentiableAt (H_open.mem_nhds hy)).sub differentiableAt_id
  have hder : ∀ y : ℂ, 2 * C + 1 ≤ y.im → ‖deriv g y‖ ≤ 1 / 2 := by
    intro y hy
    have hb : ∀ w ∈ closedBall y (2 * C), 0 < w.im := fun w hw => by
      have h1 := (Complex.abs_im_le_norm (w - y)).trans (by simpa [dist_eq_norm] using hw)
      rw [Complex.sub_im] at h1
      linarith [(abs_le.1 h1).1]
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := y) (R := 2 * C) (C := C) (f := g)
      (by linarith) ⟨fun w hw => (hd w (hb w (ball_subset_closedBall hw))).differentiableWithinAt, by
        rw [closure_ball _ (by linarith)]
        exact fun w hw => (hd w (hb w hw)).continuousAt.continuousWithinAt⟩
      (fun w hw => hn w (hb w (sphere_subset_closedBall hw)).le)
    have h3 : C / (2 * C) = 1 / 2 := by field_simp
    rwa [h3] at h2
  refine ⟨2 * C + 1, by linarith, fun u v hu hv => ?_⟩
  have hc : Convex ℝ {y : ℂ | 2 * C + 1 ≤ y.im} := convex_halfSpace_im_ge _
  have hpos : ∀ y : ℂ, 2 * C + 1 ≤ y.im → 0 < y.im := fun y hy => by linarith
  by_cases huv : v = u
  · have h1 : deriv g u = deriv F u - 1 := by
      have h2 := (h.diff.differentiableAt (H_open.mem_nhds (hpos u hu))).hasDerivAt.sub (hasDerivAt_id u)
      exact h2.deriv
    rw [huv, dslope_same, ← h1]
    exact hder u hu
  · have h1 := hc.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := g) (C := 1 / 2)
      (fun y hy => hd y (hpos y hy)) hder hu hv
    have hne : v - u ≠ 0 := sub_ne_zero.2 huv
    rw [dslope_of_ne _ huv, slope_def_field]
    have h2 : (F v - F u) / (v - u) - 1 = (g v - g u) / (v - u) := by
      simp only [hgd]; field_simp; ring
    rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
    exact h1

/-- **The normalized secant argument.** -/
theorem exists_secArg : ∃ Λ, SecArg F Λ := by
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (convex_H.prod convex_H) (H_open.prod H_open)
    (H_nonempty.prod H_nonempty) (N29_5Fin.continuousOn_dslope H_open h.diff)
    (fun p hp => h.ds_ne (Or.inl hp))
  have hcl : Tq F ⊆ closure (H ×ˢ H) := by
    rintro p (hp | hp)
    · exact subset_closure hp
    · rw [closure_prod_eq]; exact ⟨H_mem_closure hp.1, H_mem_closure hp.2.1⟩
  obtain ⟨m, hmc, hme, -⟩ := N29_5Fin.extend_log (ℓ := ℓ) (fun p hp => Or.inl hp) hcl
    h.ds_cont (fun p hp => h.ds_ne hp) hℓ he (by
      intro b _ U hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨ball b ε, ball_mem_nhds b hε, hεU,
        ((convex_ball b ε).inter (convex_H.prod convex_H)).isPreconnected⟩)
  have hma : ∀ p ∈ Tq F, ArgOf (m p).im (dslope F p.1 p.2) := by
    intro p hp
    rw [← hme _ hp]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hmi : ContinuousOn (fun p => (m p).im) (Tq F) := Complex.continuous_im.comp_continuousOn hmc
  obtain ⟨C, hC, hfar⟩ := h.ds_far
  obtain ⟨R₀, hR0, hhigh⟩ := h.ds_high
  have hS : IsPreconnected ({v : ℂ | R₀ ≤ v.im} ×ˢ {v : ℂ | R₀ ≤ v.im}) :=
    ((convex_halfSpace_im_ge R₀).prod (convex_halfSpace_im_ge R₀)).isPreconnected
  have hST : {v : ℂ | R₀ ≤ v.im} ×ˢ {v : ℂ | R₀ ≤ v.im} ⊆ Tq F := fun p hp =>
    Or.inl ⟨lt_of_lt_of_le hR0 hp.1, lt_of_lt_of_le hR0 hp.2⟩
  obtain ⟨j, hj⟩ := near_one hS (hmi.mono hST) (h.ds_cont.mono hST) (fun p hp => hma p (hST hp))
    fun p hp => hhigh _ _ hp.1 hp.2
  refine ⟨fun p => (m p).im - j * (2 * π), hmi.sub continuousOn_const, fun p hp => ?_, fun u hu => ?_,
    ⟨R₀, hR0, fun u v hu hv => hj (u, v) ⟨hu, hv⟩⟩⟩
  · have := N27_3Fin.argOf_add_turn (hma p hp) (-j)
    convert this using 1
    unfold fullTurn; push_cast; ring
  · -- lift `u` vertically
    refine ⟨max R₀ (u.im + R₀ + C), fun v hv => ?_⟩
    have hv1 := (le_max_left _ _).trans hv
    have hv2 := (le_max_right _ _).trans hv
    set γ : ℝ → ℂ := fun t => u + t * I with hγ
    have hγi : ∀ t, (γ t).im = u.im + t := fun t => by simp [hγ]
    have hd : ∀ t ∈ Icc 0 R₀, C ≤ ‖v - γ t‖ := fun t ht => by
      have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm (v - γ t))
      rw [Complex.sub_im, hγi] at h1
      linarith [ht.2]
    have hm2 : MapsTo (fun t : ℝ => (γ t, v)) (Icc 0 R₀) (Tq F) := fun t ht =>
      (hfar _ _ (by rw [hγi]; linarith [ht.1]) (by linarith) (hd t ht)).1
    have hc2 : ContinuousOn (fun t : ℝ => (γ t, v)) (Icc 0 R₀) := by fun_prop
    obtain ⟨i, hi⟩ := near_one isPreconnected_Icc (hmi.comp hc2 hm2) (h.ds_cont.comp hc2 hm2)
      (fun t ht => hma _ (hm2 ht)) (fun t ht =>
        (hfar _ _ (by rw [hγi]; linarith [ht.1]) (by linarith) (hd t ht)).2)
    have h0 := hi 0 (left_mem_Icc.2 hR0.le)
    have h1 := hi R₀ (right_mem_Icc.2 hR0.le)
    have h2 := hj (γ R₀, v) ⟨by show R₀ ≤ (γ R₀).im; rw [hγi]; linarith, hv1⟩
    have g0 : γ 0 = u := by simp [hγ]
    simp only [Function.comp_apply, g0] at h0 h1 h2
    have hij : (j : ℝ) = i := by
      have h3 : |(j : ℝ) - i| < 1 := by
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
      have h4 : |j - i| < 1 := by exact_mod_cast h3
      have := Int.abs_lt_one_iff.1 h4
      exact_mod_cast (sub_eq_zero.1 this)
    rw [hij]
    exact h0

end NearId

/-- **The tip of a curve and a later point.** Let `F` omit the curve `η` on `[0, s]`, with `F W = η s`. If `R u` is the
continuous argument of `F y - η u`, principal at the real start, then the secant argument of `F` between `W` and `y`
is `R s` minus the argument in the chart. -/
theorem sec_tip {F : ℂ → ℂ} (h : NearId F) {Λ : ℂ × ℂ → ℝ} (hΛ : SecArg F Λ) {η : ℝ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hη : ContinuousOn η (Icc 0 s)) (h0 : (η 0).im = 0) (hm : MapsTo F H H)
    (hav : ∀ u ∈ Icc 0 s, ∀ z ∈ H, F z ≠ η u) {W : ℝ} (hW : F W = η s) {y : ℂ} (hy : y ∈ H) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc 0 s)) (hRa : ∀ u ∈ Icc 0 s, ArgOf (R u) (F y - η u)) (hR0 : R 0 = (F y - η 0).arg) :
    Λ ((W : ℂ), y) = R s - (y - W).arg := by
  have hy0 : 0 < y.im := hy
  set c : ℝ → ℂ := fun t => y + (max t 0 : ℝ) * I with hcd
  have hci : ∀ t, (c t).im = y.im + max t 0 := fun t => by simp [hcd]
  have hcH : ∀ t, c t ∈ H := fun t => by
    show 0 < (c t).im
    rw [hci]; linarith [le_max_right t 0]
  have hcc : Continuous c := by fun_prop
  have hFc : Continuous fun t => F (c t) :=
    h.diff.continuousOn.comp_continuous hcc hcH
  have hηc : Continuous fun u : ℝ => η (projIcc 0 s hs u) :=
    hη.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u => (projIcc 0 s hs u).2
  set Φ : ℝ × ℝ → ℂ := fun p => F (c p.2) - η (projIcc 0 s hs p.1) with hΦ
  have hΦc : Continuous Φ := (hFc.comp continuous_snd).sub (hηc.comp continuous_fst)
  have hΦ0 : ∀ p, Φ p ≠ 0 := fun p => sub_ne_zero.2 (hav _ (projIcc 0 s hs p.1).2 _ (hcH _))
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)) isOpen_univ
    ⟨0, mem_univ _⟩ hΦc.continuousOn fun p _ => hΦ0 p
  have hθc : Continuous fun p => (ℓ p).im := Complex.continuous_im.comp (continuousOn_univ.1 hℓ)
  have hθa : ∀ p, ArgOf (ℓ p).im (Φ p) := fun p => by
    rw [← he p (mem_univ _)]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hp0 : ((projIcc 0 s hs 0 : Icc 0 s) : ℝ) = 0 := by rw [projIcc_left]
  have hps : ((projIcc 0 s hs s : Icc 0 s) : ℝ) = s := by rw [projIcc_right]
  have hpu : ∀ u ∈ Icc 0 s, ((projIcc 0 s hs u : Icc 0 s) : ℝ) = u := fun u hu => by
    rw [projIcc_of_mem hs hu]
  have hc0 : c 0 = y := by simp [hcd]
  -- the side `u = 0`
  have hup0 : ∀ t, 0 < (Φ (0, t)).im := fun t => by
    simp only [hΦ, hp0, Complex.sub_im, h0, sub_zero]
    exact hm (hcH t)
  obtain ⟨j, hj⟩ := arg_const (S := (univ : Set ℝ)) isPreconnected_univ (x := fun t => (ℓ (0, t)).im)
    (y := fun t => (Φ (0, t)).arg) (hθc.comp (by fun_prop)).continuousOn
    (contOn_arg.comp (hΦc.comp (by fun_prop)).continuousOn fun t _ => ⟨(hup0 t).le, hΦ0 _⟩)
    (fun t _ => hθa _) (fun t _ => argOf_principal (hΦ0 _))
  -- the side `t = 0`
  obtain ⟨j₁, hj1⟩ := arg_const (isPreconnected_Icc (a := (0 : ℝ)) (b := s)) hR
    (y := fun u => (ℓ (u, 0)).im) (hθc.comp (by fun_prop)).continuousOn hRa (fun u hu => by
      have := hθa (u, 0)
      simp only [hΦ, hpu u hu, hc0] at this
      exact this)
  have hj1' : R s = (ℓ (s, 0)).im - j * (2 * π) := by
    have a1 := hj1 0 (left_mem_Icc.2 hs)
    have a2 := hj 0 (mem_univ _)
    have a3 := hj1 s (right_mem_Icc.2 hs)
    simp only [hΦ, hp0, hc0] at a2
    rw [hR0] at a1
    linarith
  -- far up
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := s)).image_of_continuousOn hη).isBounded.exists_norm_le
  obtain ⟨C, hC, hn⟩ := h.near
  have hfar : ∀ t, |B| + C + 1 ≤ t → ∀ u, 0 < (Φ (u, t)).im := fun t ht u => by
    have h1 := (Complex.abs_im_le_norm _).trans (hn (c t) (le_of_lt (hcH t)))
    have h2 := (Complex.abs_im_le_norm _).trans (hB _ ⟨_, (projIcc 0 s hs u).2, rfl⟩)
    rw [Complex.sub_im, hci] at h1
    simp only [hΦ, Complex.sub_im]
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).2, le_max_left t 0, le_abs_self B]
  have hs1 : ∀ t, |B| + C + 1 ≤ t → (ℓ (s, t)).im = (Φ (s, t)).arg + j * (2 * π) := fun t ht => by
    obtain ⟨j₂, hj2⟩ := arg_const (isPreconnected_Icc (a := (0 : ℝ)) (b := s))
      (x := fun u => (ℓ (u, t)).im) (y := fun u => (Φ (u, t)).arg) (hθc.comp (by fun_prop)).continuousOn
      (contOn_arg.comp (hΦc.comp (by fun_prop)).continuousOn fun u _ => ⟨(hfar t ht u).le, hΦ0 _⟩)
      (fun u _ => hθa _) (fun u _ => argOf_principal (hΦ0 _))
    have a1 := hj2 0 (left_mem_Icc.2 hs)
    have a2 := hj t (mem_univ _)
    have a3 := hj2 s (right_mem_Icc.2 hs)
    linarith
  -- the side `u = s`
  have hTq : ∀ t, ((W : ℂ), c t) ∈ Tq F := fun t => Or.inr ⟨by simp, le_of_lt (hcH t), by
    simp only; rw [hW]; exact fun h1 => hav s (right_mem_Icc.2 hs) _ (hcH t) h1.symm⟩
  have hcW : ∀ t, 0 < (c t - W).im := fun t => by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hcH t
  have hcW0 : ∀ t, c t - W ≠ 0 := fun t h1 => by have := hcW t; rw [h1] at this; simp at this
  obtain ⟨j₃, hj3⟩ := arg_const (S := (univ : Set ℝ)) isPreconnected_univ (x := fun t => (ℓ (s, t)).im)
    (y := fun t => Λ ((W : ℂ), c t) + (c t - W).arg) (hθc.comp (by fun_prop)).continuousOn
    ((hΛ.cont.comp (continuous_const.prodMk hcc).continuousOn fun t _ => hTq t).add
      (contOn_arg.comp (hcc.sub continuous_const).continuousOn fun t _ => ⟨(hcW t).le, hcW0 t⟩))
    (fun t _ => hθa _) (fun t _ => by
      have h1 := N27_3Fin.argOf_mul (hΛ.arg _ (hTq t)) (argOf_principal (hcW0 t))
      have h2 : c t ≠ (W : ℂ) := sub_ne_zero.1 (hcW0 t)
      simp only at h1
      rw [dslope_of_ne _ h2, slope_def_field, div_mul_cancel₀ _ (hcW0 t), hW] at h1
      simpa only [hΦ, hps] using h1)
  obtain ⟨T, hT⟩ := hΛ.norm (W : ℂ) (by simp)
  set t := max T (|B| + C + 1) with ht
  have a1 := hs1 t (le_max_right _ _)
  have a2 := hj3 t (mem_univ _)
  have a3 := hj3 0 (mem_univ _)
  have a4 := abs_lt.1 (hT (c t) (by rw [hci]; linarith [le_max_left t 0, le_max_left T (|B| + C + 1)]))
  have a5 := arg_mem (hcW t).le
  have a6 := arg_mem (hfar t (le_max_right _ _) s).le
  simp only [hc0] at a1 a2 a3
  have a7 : (j : ℝ) = j₃ := by
    have hpi := Real.pi_pos
    have h3 : |(j : ℝ) - j₃| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
    have h4 : |j - j₃| < 1 := by exact_mod_cast h3
    have := Int.abs_lt_one_iff.1 h4
    exact_mod_cast (sub_eq_zero.1 this)
  rw [hj1', a3, a7]
  ring

end IGBlueprint.Lib.N29_8Fin
