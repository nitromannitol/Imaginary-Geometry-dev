import IGBlueprint.Lib.N29_7FinOld
import IGBlueprint.Lib.N21_3ExtLog

/-!
# Node 29.8: the exterior mean of a conical ray in the logarithmic cover

`mean_formula`: read through the cover map `Psi`, with all singular terms and the normalized argument
of the derivative, the exterior mean is an explicit function of the disk. `mean_right`, `mean_left`: it
has the boundary values `λ` before the force and after the tip, and `-λ` on the other side of the tip.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin

variable {e : PlaneRay}

/-- A continuous logarithm of one which is small somewhere vanishes. -/
theorem log_one {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℂ}
    (hf : ContinuousOn f S) (h1 : ∀ u ∈ S, cexp (f u) = 1) {a : X} (ha : a ∈ S) (hs : ‖f a‖ < 1) :
    ∀ u ∈ S, f u = 0 := by
  have h2 : ∀ u ∈ S, (f u).re = 0 ∧ ArgOf (f u).im 1 := fun u hu => by
    have h3 := h1 u hu
    have h4 : ‖cexp (f u)‖ = 1 := by rw [h3, norm_one]
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at h4
    refine ⟨h4, one_ne_zero, ?_⟩
    rw [norm_one, ← h3, cis]
    have h5 : f u = ((f u).im : ℂ) * I := Complex.ext (by simp [h4]) (by simp)
    rw [← h5]; simp
  have hz : ArgOf 0 (1 : ℂ) := ⟨one_ne_zero, by simp [cis]⟩
  obtain ⟨j, hj⟩ := arg_const hS (Complex.continuous_im.comp_continuousOn hf)
    (continuousOn_const (c := (0 : ℝ))) (fun u hu => (h2 u hu).2) (fun u _ => hz)
  have h3 := hj a ha
  have h4 : |(f a).im| < 1 := (Complex.abs_im_le_norm _).trans_lt hs
  have hj0 : (f a).im = 0 := eq_of_near_turn h3 (by
    simp only [sub_zero]
    linarith [Real.pi_gt_three])
  have h5 : (j : ℝ) * (2 * π) = 0 := by
    simp only [Function.comp_apply, zero_add] at h3; rw [← h3, hj0]
  intro u hu
  have h6 := hj u hu
  simp only [Function.comp_apply, zero_add, h5] at h6
  exact Complex.ext (h2 u hu).1 h6

theorem ext_Psi (hg : e.generated) (s : ℝ) {y : ℂ} (hy : 0 < y.im) :
    cexp (Psi e s y) ∈ e.exterior s ∧ e.jCoord s (cexp (Psi e s y)) = cexp (I * y) := by
  have hf := gen_disk hg s
  have h1 : N21_3.chart (e.inv s) (cexp (I * y)) = cexp (Psi e s y) := by
    unfold N21_3.chart
    rw [inv_exp hg (vis_of_pos hg s hy)]
    exact value_pt _
  have h2 : cexp (I * y) ∈ (N21_3.puncDisc : Set ℂ) := ⟨exp_mem_D hy, Complex.exp_ne_zero _⟩
  rw [← h1]
  exact ⟨N21_3.chart_mem_exterior hf h2, N21_3.jCoord_chart hf h2⟩

/-- Far up all secants point almost downwards. -/
theorem ds_high (hg : e.generated) (s : ℝ) : ∃ R > 0, ∀ u v : ℂ, R ≤ u.im → R ≤ v.im →
    ‖dslope (Psi e s) u v + I‖ ≤ 1 / 2 := by
  obtain ⟨R, hR0, hR⟩ := Psi_infty hg s (ε := 1 / 2) (by norm_num)
  set g : ℂ → ℂ := fun y => Psi e s y - (s - I * y) with hgd
  have hd : ∀ y : ℂ, 0 < y.im → DifferentiableAt ℂ g y := fun y hy =>
    ((Psi_diff hg s).differentiableAt (H_open.mem_nhds hy)).sub (by fun_prop)
  have hder : ∀ y : ℂ, R + 1 ≤ y.im → ‖deriv g y‖ ≤ 1 / 2 := by
    intro y hy
    have hb : ∀ w ∈ closedBall y 1, R ≤ w.im := fun w hw => by
      have h1 := (Complex.abs_im_le_norm (w - y)).trans (by simpa [dist_eq_norm] using hw)
      rw [Complex.sub_im] at h1
      linarith [(abs_le.1 h1).1]
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := y) (R := 1) (C := 1 / 2) (f := g)
      one_pos ⟨fun w hw => (hd w (by linarith [hb w (ball_subset_closedBall hw)])).differentiableWithinAt, by
        rw [closure_ball _ one_ne_zero]
        exact fun w hw => (hd w (by linarith [hb w hw])).continuousAt.continuousWithinAt⟩
      (fun w hw => hR w (hb w (sphere_subset_closedBall hw)))
    simpa using h2
  refine ⟨R + 1, by linarith, fun u v hu hv => ?_⟩
  have hc : Convex ℝ {y : ℂ | R + 1 ≤ y.im} := convex_halfSpace_im_ge _
  have hpos : ∀ y : ℂ, R + 1 ≤ y.im → 0 < y.im := fun y hy => by linarith
  have hsplit : ∀ y, 0 < y.im → HasDerivAt (Psi e s) (deriv g y - I) y := fun y hy => by
    have h1 := (hd y hy).hasDerivAt.add (((hasDerivAt_id y).const_mul I).const_sub (s : ℂ))
    refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [hgd]
  by_cases huv : v = u
  · rw [huv, dslope_same, (hsplit u (hpos u hu)).deriv, sub_add_cancel]
    exact hder u hu
  · have h1 := hc.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := g) (C := 1 / 2)
      (fun y hy => hd y (hpos y hy)) hder hu hv
    have hne : v - u ≠ 0 := sub_ne_zero.2 huv
    rw [dslope_of_ne _ huv, slope_def_field]
    have h2 : (Psi e s v - Psi e s u) / (v - u) + I = (g v - g u) / (v - u) := by
      simp only [hgd]; field_simp; ring
    rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
    exact h1

theorem Lam_high (hg : e.generated) (s : ℝ) : ∃ R > 0, ∀ u v : ℂ, R ≤ u.im → R ≤ v.im →
    |Lam e s (u, v) - -(π / 2)| < π / 2 := by
  obtain ⟨R, hR0, hR⟩ := ds_high hg s
  have hL := Lam_spec hg s
  refine ⟨R, hR0, fun u v hu hv => ?_⟩
  have hsub : MapsTo (fun v : ℂ => (u, v)) {v : ℂ | R ≤ v.im} (Tp e s) := fun w hw =>
    Or.inl ⟨show 0 < u.im by linarith, show 0 < w.im from lt_of_lt_of_le hR0 hw⟩
  have hcp : ContinuousOn (fun v : ℂ => (u, v)) {v : ℂ | R ≤ v.im} := by fun_prop
  obtain ⟨j, hj⟩ := near_down (convex_halfSpace_im_ge R).isPreconnected (hL.cont.comp hcp hsub)
    ((ds_cont hg).comp hcp hsub) (fun w hw => hL.arg _ (hsub hw)) fun w hw => hR u w hu hw
  obtain ⟨T, hT⟩ := hL.norm u (vis_of_pos hg s (by linarith))
  have h1 := hj (((max R T : ℝ) : ℂ) * I) (by simp)
  have h2 := hT (((max R T : ℝ) : ℂ) * I) (by simp)
  have h3 := hj v hv
  simp only [Function.comp_apply] at h1 h3
  have hj0 : (j : ℝ) = 0 := by
    have h4 : |(j : ℝ)| < 1 := by
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
    have h5 : |j| < 1 := by exact_mod_cast h4
    exact_mod_cast Int.abs_lt_one_iff.1 h5
  rw [hj0] at h3
  simpa using h3

/-- The logarithms of the chart term, read in the cover. -/
theorem logs_cover (hg : e.generated) (s : ℝ) {y : ℂ} (hy : 0 < y.im) :
    e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (cexp (Psi e s y)) = Psi e s y - s + I * y ∧
      Lam e s (y, y) = (Psi e s y - s + I * y).im -
        (e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) (cexp (Psi e s y))).im - π / 2 := by
  have hf := gen_disk hg s
  obtain ⟨hQ1, hQ2, hQ3⟩ := N21_3.extLog_Q_spec hf
  obtain ⟨hL1, hL2, hL3⟩ := N21_3.extLog_L_spec hf
  set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s) with hQ
  set L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) with hLd
  have hes : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hes' : (Real.exp s : ℂ) = cexp s := Complex.ofReal_exp s
  have hPc : ContinuousOn (fun y => cexp (Psi e s y)) H :=
    Complex.continuous_exp.comp_continuousOn (Psi_diff hg s).continuousOn
  have hPm : MapsTo (fun y => cexp (Psi e s y)) H (e.exterior s) := fun y hy => (ext_Psi hg s hy).1
  -- far up
  have hfar : Tendsto (fun t : ℝ => cexp (Psi e s ((t : ℂ) * I))) atTop (cocompact ℂ) := by
    obtain ⟨R, hR0, hR⟩ := Psi_infty hg s one_pos
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (s - 1) tendsto_id))
    filter_upwards [eventually_ge_atTop R] with t ht
    have h1 := hR ((t : ℂ) * I) (by simpa using ht)
    have h2 := (Complex.abs_re_le_norm _).trans h1
    simp only [Function.comp_apply, id, Complex.norm_exp, Real.exp_le_exp]
    have h3 : (Psi e s ((t : ℂ) * I) - (s - I * ((t : ℂ) * I))).re = (Psi e s ((t : ℂ) * I)).re - s - t := by
      have : I * ((t : ℂ) * I) = -t := by linear_combination (t : ℂ) * Complex.I_mul_I
      rw [this]; simp; ring
    rw [h3] at h2
    linarith [(abs_le.1 h2).1]
  have hQe : ∀ y ∈ H, Q (cexp (Psi e s y)) = Psi e s y - s + I * y := by
    have h0 : ∀ y ∈ H, Q (cexp (Psi e s y)) - (Psi e s y - s + I * y) = 0 := by
      have hc : ContinuousOn (fun y => Q (cexp (Psi e s y)) - (Psi e s y - s + I * y)) H :=
        (hQ1.continuousOn.comp hPc hPm).sub
          (((Psi_diff hg s).continuousOn.sub continuousOn_const).add (by fun_prop))
      have hex : ∃ a ∈ H, ‖Q (cexp (Psi e s a)) - (Psi e s a - s + I * a)‖ < 1 := by
        obtain ⟨R, hR0, hR⟩ := Psi_infty hg s (ε := 1 / 3) (by norm_num)
        have h1 := (hQ2.comp hfar).eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 3 by norm_num))
        obtain ⟨t, h2, h3⟩ := (h1.and (eventually_ge_atTop R)).exists
        refine ⟨(t : ℂ) * I, show 0 < ((t : ℂ) * I).im by simpa using lt_of_lt_of_le hR0 h3, ?_⟩
        have h4 := hR ((t : ℂ) * I) (by simpa using h3)
        have h5 : ‖Q (cexp (Psi e s ((t : ℂ) * I)))‖ < 1 / 3 := by simpa using h2
        rw [show Psi e s ((t : ℂ) * I) - s + I * ((t : ℂ) * I) =
          Psi e s ((t : ℂ) * I) - (s - I * ((t : ℂ) * I)) by ring]
        linarith [norm_sub_le (Q (cexp (Psi e s ((t : ℂ) * I))))
          (Psi e s ((t : ℂ) * I) - (s - I * ((t : ℂ) * I)))]
      obtain ⟨a, ha, hs⟩ := hex
      refine log_one convex_H.isPreconnected hc (fun y hy => ?_) ha hs
      obtain ⟨h1, h2⟩ := ext_Psi hg s hy
      rw [Complex.exp_sub, hQ3 _ h1, h2, Complex.exp_add, Complex.exp_sub, hes']
      have := Complex.exp_ne_zero (Psi e s y)
      have := Complex.exp_ne_zero (I * y)
      have := Complex.exp_ne_zero (s : ℂ)
      field_simp
    exact fun y hy => sub_eq_zero.1 (h0 y hy)
  refine ⟨hQe y hy, ?_⟩
  have hder : ∀ y ∈ H, deriv (Psi e s) y = -I * cexp ((Psi e s y - s + I * y) - L (cexp (Psi e s y))) := by
    intro y hy
    obtain ⟨h1, h2⟩ := ext_Psi hg s hy
    have hP : HasDerivAt (Psi e s) (deriv (Psi e s) y) y :=
      ((Psi_diff hg s).differentiableAt (H_open.mem_nhds hy)).hasDerivAt
    have hj := (N21_3.differentiableOn_jCoord hf).differentiableAt ((hf.1.1.2.1.1.preimage OnePoint.continuous_coe).mem_nhds h1)
    have h3 := hj.hasDerivAt.comp y hP.cexp
    have h4 : HasDerivAt (fun y => cexp (I * y)) (cexp (I * y) * I) y := by
      simpa using ((hasDerivAt_id y).const_mul I).cexp
    have h5 := (h3.congr_of_eventuallyEq (eventuallyEq_of_mem (H_open.mem_nhds hy) fun w hw =>
      ((ext_Psi hg s hw).2).symm)).unique h4
    have h6 := hL3 _ h1
    have hz := Complex.exp_ne_zero (Psi e s y)
    have hdj : deriv (e.jCoord s) (cexp (Psi e s y)) ≠ 0 := by
      intro h0
      rw [h0] at h5
      simp [Complex.exp_ne_zero] at h5
    have hD : deriv (Psi e s) y = cexp (I * y) * I / (deriv (e.jCoord s) (cexp (Psi e s y)) * cexp (Psi e s y)) := by
      rw [eq_div_iff (mul_ne_zero hdj hz)]; linear_combination h5
    rw [Complex.exp_sub, h6, Complex.exp_add, Complex.exp_sub, ← hes', hD]
    field_simp
  have hL := Lam_spec hg s
  have hdg : MapsTo (fun y : ℂ => (y, y)) H (Tp e s) := fun y hy => Or.inl ⟨hy, hy⟩
  have hc1 : ContinuousOn (fun y : ℂ => Lam e s (y, y)) H := hL.cont.comp (by fun_prop) hdg
  have hc2 : ContinuousOn (fun y : ℂ => (Psi e s y - s + I * y).im - (L (cexp (Psi e s y))).im - π / 2) H :=
    ((Complex.continuous_im.comp_continuousOn
      (((Psi_diff hg s).continuousOn.sub continuousOn_const).add (by fun_prop))).sub
      (Complex.continuous_im.comp_continuousOn (hL1.continuousOn.comp hPc hPm))).sub continuousOn_const
  obtain ⟨j, hj⟩ := arg_const convex_H.isPreconnected hc1 hc2 (fun u hu => by
      have := hL.arg _ (hdg hu)
      rwa [dslope_same] at this) (fun u hu => by
      rw [hder u hu]
      refine ⟨mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.exp_ne_zero _), ?_⟩
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp, cis]
      have h1 : -I = cexp (-(π / 2 : ℝ) * I) := by
        have := Complex.exp_neg_pi_div_two_mul_I
        rw [← this]; push_cast; ring_nf
      conv_lhs => rw [h1]
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      set c := Psi e s u - s + I * u with hc
      set l := L (cexp (Psi e s u))
      refine Complex.ext (by simp) (by simp; ring))
  obtain ⟨R, hR0, hR⟩ := Lam_high hg s
  have h1 := (hL2.comp hfar).eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 3 by norm_num))
  obtain ⟨R', hR0', hR'⟩ := Psi_infty hg s (ε := 1 / 3) (by norm_num)
  obtain ⟨t, h2, h3⟩ := (h1.and (eventually_ge_atTop (max R R'))).exists
  have ht : 0 < ((t : ℂ) * I).im := by simpa using lt_of_lt_of_le hR0 ((le_max_left _ _).trans h3)
  have h4 := hR' ((t : ℂ) * I) (by simpa using (le_max_right _ _).trans h3)
  have h5 : ‖L (cexp (Psi e s ((t : ℂ) * I)))‖ < 1 / 3 := by simpa using h2
  have h6 := hR ((t : ℂ) * I) ((t : ℂ) * I) (by simpa using (le_max_left _ _).trans h3)
    (by simpa using (le_max_left _ _).trans h3)
  have h7 := hj _ ht
  rw [show Psi e s ((t : ℂ) * I) - (s - I * ((t : ℂ) * I)) =
    Psi e s ((t : ℂ) * I) - s + I * ((t : ℂ) * I) by ring] at h4
  have h8 := (Complex.abs_im_le_norm _).trans h4
  have h9 := (Complex.abs_im_le_norm _).trans h5.le
  have h10 := eq_of_near_turn h7 (by
    rw [abs_lt] at h6 ⊢
    rw [abs_le] at h8 h9
    constructor <;> linarith [h6.1, h6.2, h8.1, h8.2, h9.1, h9.2, Real.pi_gt_three])
  have h11 : (j : ℝ) * (2 * π) = 0 := by linarith
  have h12 := hj y hy
  rw [h11, add_zero] at h12
  exact h12

/-- **The exterior mean in the cover.** -/
theorem mean_formula (hg : e.generated) (p : Seed) (s : ℝ) {y : ℂ} (hy : 0 < y.im) :
    e.extMean p s (cexp (Psi e s y)) - (p.A + p.σ) * (Psi e s y).im - p.b * (Psi e s y).re -
        p.σ * Lam e s (y, y) =
      (e.lifted p.ρ s).harmonic p.q p.C (cexp (I * y)) - π * p.σ / 2 + (p.A + p.σ) * y.re - p.b * y.im := by
  obtain ⟨h1, h2⟩ := logs_cover hg s hy
  unfold PlaneRay.extMean PlaneRay.chartTerm
  rw [(ext_Psi hg s hy).2, h2]
  simp only
  rw [h1]
  have h3 : (Psi e s y - s + I * y).im = (Psi e s y).im + y.re := by simp
  have h4 : (Psi e s y - s + I * y).re = (Psi e s y).re - s - y.im := by simp; ring
  rw [h3, h4]
  unfold Seed.a
  ring

theorem arg_one_sub {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) :
    Tendsto (fun z : ℂ => (1 - cexp (I * z)).arg) (𝓝 (x : ℂ)) (𝓝 ((x - π) / 2)) := by
  have hne : (1 : ℂ) - cexp (I * x) ≠ 0 ∧ 0 < (1 - cexp (I * x)).re := by
    have h1 : (cexp (I * (x : ℂ))).re = Real.cos x := by
      rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re x
    have h2 : Real.cos x < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one x) fun h => ?_
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff x).1 h
      have hp := Real.pi_pos
      have h3 : (0 : ℝ) < n := by
        by_contra h0
        have := hx.1; rw [← hn] at this; nlinarith [not_lt.1 h0]
      have h4 : (n : ℝ) < 1 := by
        by_contra h0
        have := hx.2; rw [← hn] at this; nlinarith [not_lt.1 h0]
      have h5 : 0 < n := by exact_mod_cast h3
      have h6 : n < 1 := by exact_mod_cast h4
      omega
    have h3 : 0 < (1 - cexp (I * (x : ℂ))).re := by rw [Complex.sub_re, h1]; simpa using h2
    exact ⟨fun h => by rw [h] at h3; simp at h3, h3⟩
  have h1 : (1 - cexp (I * (x : ℂ))).arg = (x - π) / 2 := by
    have := N21_1.arg_one_sub_cis hx
    rw [cis, mul_comm] at this
    rw [this]; ring
  rw [← h1]
  have h2 : ContinuousAt (fun z : ℂ => 1 - cexp (I * z)) (x : ℂ) := by fun_prop
  exact (Complex.continuousAt_arg (Or.inl hne.2)).tendsto.comp h2

theorem harmonic_lifted (p : Seed) (s : ℝ) (y : ℂ) :
    (e.lifted p.ρ s).harmonic p.q p.C (cexp (I * y)) =
      p.C + (e.U s + p.ρ * e.V s / 2) / Real.sqrt p.q -
        2 / Real.sqrt p.q * (1 - cexp (I * (y + e.U s))).arg -
        p.ρ / Real.sqrt p.q * (1 - cexp (I * (y + e.V s))).arg := by
  have h : ∀ x : ℝ, cexp (I * y) * cis (-(-x)) = cexp (I * (y + x)) := fun x => by
    rw [cis, neg_neg, ← Complex.exp_add]; ring_nf
  have hs : ∀ f : (e.lifted p.ρ s).Idx → ℝ, ∑ i, f i = f ⟨0, Nat.one_pos⟩ := fun f => Fin.sum_univ_one f
  have h1 := h (e.U s)
  have h2 := h (e.V s)
  unfold CircleWord.harmonic
  rw [hs, hs]
  show p.C - (-e.U s + p.ρ * (-e.V s) / 2) / Real.sqrt p.q -
    2 / Real.sqrt p.q * (1 - cexp (I * y) * cis (-(-e.U s))).arg -
    p.ρ / Real.sqrt p.q * (1 - cexp (I * y) * cis (-(-e.V s))).arg = _
  rw [h1, h2]
  ring

/-- The value of the formula at a point of the line. -/
theorem mean_limit {p : Seed} (hp : p.good) (s : ℝ) {θ i : ℝ} (hi : i = 0 ∨ i = 1)
    (h1 : θ + e.U s + i * (2 * π) ∈ Ioo 0 (2 * π)) (h2 : θ + e.V s ∈ Ioo 0 (2 * π)) :
    Tendsto (fun y : ℂ => (e.lifted p.ρ s).harmonic p.q p.C (cexp (I * y)) - π * p.σ / 2 +
      (p.A + p.σ) * y.re - p.b * y.im) (𝓝 (θ : ℂ)) (𝓝 (lam p.q * (1 - 2 * i))) := by
  have hq := Real.sqrt_pos.2 hp.1
  have a1 := arg_one_sub h1
  have a2 := arg_one_sub h2
  have t1 : Tendsto (fun y : ℂ => (1 - cexp (I * (y + e.U s))).arg) (𝓝 (θ : ℂ))
      (𝓝 ((θ + e.U s + i * (2 * π) - π) / 2)) := by
    have h3 : Tendsto (fun y : ℂ => y + e.U s + (i : ℂ) * (2 * π)) (𝓝 (θ : ℂ))
        (𝓝 ((θ + e.U s + i * (2 * π) : ℝ) : ℂ)) := by
      have : Continuous fun y : ℂ => y + e.U s + (i : ℂ) * (2 * π) := by fun_prop
      have h4 := this.tendsto (θ : ℂ)
      push_cast; exact h4
    refine (a1.comp h3).congr fun y => ?_
    have h5 : cexp (I * (y + e.U s + (i : ℂ) * (2 * π))) = cexp (I * (y + e.U s)) := by
      rcases hi with h | h
      · rw [h]; simp
      · have h6 := exp_period (y + e.U s) 1
        rw [h]; push_cast at h6 ⊢; rw [← h6]; ring_nf
    simp only [Function.comp_apply]; rw [h5]
  have t2 : Tendsto (fun y : ℂ => (1 - cexp (I * (y + e.V s))).arg) (𝓝 (θ : ℂ))
      (𝓝 ((θ + e.V s - π) / 2)) := by
    have h3 : Tendsto (fun y : ℂ => y + e.V s) (𝓝 (θ : ℂ)) (𝓝 ((θ + e.V s : ℝ) : ℂ)) := by
      have : Continuous fun y : ℂ => y + e.V s := by fun_prop
      have h4 := this.tendsto (θ : ℂ)
      push_cast; exact h4
    exact a2.comp h3
  have t3 : Tendsto (fun y : ℂ => y.re) (𝓝 (θ : ℂ)) (𝓝 θ) := by
    simpa using Complex.continuous_re.tendsto (θ : ℂ)
  have t4 : Tendsto (fun y : ℂ => y.im) (𝓝 (θ : ℂ)) (𝓝 0) := by
    simpa using Complex.continuous_im.tendsto (θ : ℂ)
  have key := ((((t1.const_mul (2 / Real.sqrt p.q)).const_sub
    (p.C + (e.U s + p.ρ * e.V s / 2) / Real.sqrt p.q)).sub (t2.const_mul (p.ρ / Real.sqrt p.q))).sub_const
    (π * p.σ / 2)).add (t3.const_mul (p.A + p.σ)) |>.sub (t4.const_mul p.b)
  have hv : p.C + (e.U s + p.ρ * e.V s / 2) / Real.sqrt p.q -
      2 / Real.sqrt p.q * ((θ + e.U s + i * (2 * π) - π) / 2) - p.ρ / Real.sqrt p.q * ((θ + e.V s - π) / 2) -
      π * p.σ / 2 + (p.A + p.σ) * θ - p.b * 0 = lam p.q * (1 - 2 * i) := by
    unfold Seed.C Seed.A Seed.r lam fullTurn InteractingSLE.sleLambda
    field_simp
    ring
  rw [hv] at key
  exact key.congr fun y => by rw [harmonic_lifted]

/-- The reading of the exterior mean in the cover: the field of the ray with all singular terms. -/
def reading (e : PlaneRay) (p : Seed) (s : ℝ) (y : ℂ) : ℝ :=
  e.extMean p s (cexp (Psi e s y)) - (p.A + p.σ) * (Psi e s y).im - p.b * (Psi e s y).re -
    p.σ * Lam e s (y, y)

/-- **After the tip, up to the force, the reading is `λ`.** -/
theorem reading_right (hg : e.generated) {p : Seed} (hp : p.good) {s θ : ℝ}
    (h : θ + e.U s ∈ Ioo 0 (2 * π - e.X s)) :
    Tendsto (reading e p s) (𝓝[H] (θ : ℂ)) (𝓝 (lam p.q)) := by
  have hX := X_mem hg s
  have h1 := (mean_limit (e := e) hp s (θ := θ) (i := 0) (Or.inl rfl)
    ⟨by linarith [h.1], by linarith [h.2, hX.1]⟩
    ⟨by unfold PlaneRay.V; linarith [h.1, hX.1], by unfold PlaneRay.V; linarith [h.2]⟩).mono_left
    (nhdsWithin_le_nhds (s := H))
  rw [mul_zero, sub_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (mean_formula hg p s hy).symm

/-- **Before the tip, down to the force, the reading is `-λ`.** -/
theorem reading_left (hg : e.generated) {p : Seed} (hp : p.good) {s θ : ℝ}
    (h : θ + e.U s ∈ Ioo (-e.X s) 0) :
    Tendsto (reading e p s) (𝓝[H] (θ : ℂ)) (𝓝 (-lam p.q)) := by
  have hX := X_mem hg s
  have h1 := (mean_limit (e := e) hp s (θ := θ) (i := 1) (Or.inr rfl)
    ⟨by linarith [h.1, hX.2], by linarith [h.2]⟩
    ⟨by unfold PlaneRay.V; linarith [h.1], by unfold PlaneRay.V; linarith [h.2, hX.2]⟩).mono_left
    (nhdsWithin_le_nhds (s := H))
  rw [show lam p.q * (1 - 2 * 1) = -lam p.q by ring] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (mean_formula hg p s hy).symm

end IGBlueprint.Lib.N29_8Fin
