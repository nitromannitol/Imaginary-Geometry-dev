import Mathlib

/-! A ring which contains a long round annulus, winding once,
    has a large modulus. No modulus theory: the inverse map
sends the middle circle of a long annulus into a tiny disk away from zero (Cauchy),
    and a logarithm of the map on the
strip then gives a periodic logarithm of the circle. By s1, for node 78.1. -/

set_option autoImplicit false
noncomputable section

open Set Metric Complex Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_RingDepth

/-- The inverse of an injective holomorphic function is holomorphic. -/
theorem inverse_diff {F : ℂ → ℂ} {U Ω : Set ℂ} (hU : IsOpen U) (hpre : IsPreconnected U)
    (hd : DifferentiableOn ℂ F U) (hb : BijOn F U Ω) :
    IsOpen Ω ∧ DifferentiableOn ℂ (Function.invFunOn F U) Ω := by
  have han : AnalyticOnNhd ℂ F U := hd.analyticOnNhd hU
  have hopen : ∀ s ⊆ U, IsOpen s → IsOpen (F '' s) := by
    intro s hsU hs
    rcases han.is_constant_or_isOpen hpre with ⟨w, hw⟩ | h
    · have : s = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have h1 : ∀ᶠ y in 𝓝[≠] x, y ∈ s ∧ y ≠ x :=
          Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx)) self_mem_nhdsWithin
        obtain ⟨y, hy, hne⟩ := h1.exists
        exact hne (hb.injOn (hsU hy) (hsU hx) ((hw y (hsU hy)).trans (hw x (hsU hx)).symm))
      rw [this, image_empty]
      exact isOpen_empty
    · exact h s hsU hs
  have hΩ : IsOpen Ω := hb.image_eq ▸ hopen U Subset.rfl hU
  refine ⟨hΩ, fun y0 hy0 => ?_⟩
  set g := Function.invFunOn F U with hg
  have hgU : ∀ y ∈ Ω, g y ∈ U := fun y hy => hb.surjOn.mapsTo_invFunOn hy
  have hFg : ∀ y ∈ Ω, F (g y) = y := fun y hy => hb.invOn_invFunOn.2 hy
  have hgF : ∀ x ∈ U, g (F x) = x := fun x hx => hb.invOn_invFunOn.1 hx
  have hcont : ∀ y ∈ Ω, ContinuousAt g y := by
    intro y hy
    rw [ContinuousAt, _root_.tendsto_nhds]
    intro V hV hyV
    refine mem_of_superset ((hopen (V ∩ U) inter_subset_right (hV.inter hU)).mem_nhds
      ⟨g y, ⟨hyV, hgU y hy⟩, hFg y hy⟩) ?_
    rintro _ ⟨w, ⟨hwV, hwU⟩, rfl⟩
    show g (F w) ∈ V
    rw [hgF w hwU]
    exact hwV
  have hx0 := hgU y0 hy0
  have hne : ∀ᶠ x in 𝓝[≠] (g y0), deriv F x ≠ 0 := by
    rcases (han _ hx0).deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.Eventually.and h0 (hU.mem_nhds hx0))
      have h1 : ∀ᶠ y in 𝓝[≠] (g y0), y ∈ ball (g y0) ε ∧ y ≠ g y0 :=
        Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin
      obtain ⟨y, hy, hyne⟩ := h1.exists
      have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (g y0) ε).isPreconnected
        (hd.mono fun z hz => (hball hz).2) (fun z hz => (hball hz).1) hy (mem_ball_self hε)
      exact hyne (hb.injOn (hball hy).2 hx0 this)
    · exact h1
  have htend : Tendsto g (𝓝[≠] y0) (𝓝[≠] (g y0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hcont y0 hy0).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hy0), self_mem_nhdsWithin] with y hy
        hyne
    intro h
    exact hyne (by rw [← hFg y hy, h, hFg y0 hy0]; rfl)
  have hpunct : ∀ᶠ y in 𝓝[≠] y0, DifferentiableAt ℂ g y := by
    filter_upwards [htend.eventually hne, mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hy0)]
      with y hy hyΩ
    have hFd : HasDerivAt F (deriv F (g y)) (g y) :=
      (hd.differentiableAt (hU.mem_nhds (hgU y hyΩ))).hasDerivAt
    exact (HasDerivAt.of_local_left_inverse (hcont y hyΩ) hFd hy
      (Filter.mem_of_superset (hΩ.mem_nhds hyΩ) fun z hz => hFg z hz)).differentiableAt
  exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hpunct
    (hcont y0 hy0)).differentiableAt.differentiableWithinAt

/-- A bounded function on a long annulus is almost constant on the middle circle. -/
theorem osc {g : ℂ → ℂ} {r1 r2 : ℝ} (h1 : 0 < r1) (h4 : 4 * r1 ≤ r2)
    (hg : ∀ w : ℂ, r1 ≤ ‖w‖ → ‖w‖ ≤ r2 → DifferentiableAt ℂ g w)
    (hb : ∀ w : ℂ, r1 ≤ ‖w‖ → ‖w‖ ≤ r2 → ‖g w‖ ≤ 1) {z z' : ℂ}
    (hz : ‖z‖ = √(r1 * r2)) (hz' : ‖z'‖ = √(r1 * r2)) :
    ‖g z - g z'‖ ≤ 16 * √(r1 / r2) := by
  have h2 : 0 < r2 := by linarith
  set ρ := √(r1 * r2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (mul_pos h1 h2)
  have hρ1 : 2 * r1 ≤ ρ := by
    rw [hρ]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hρ2 : 2 * ρ ≤ r2 := by
    have : ρ ≤ r2 / 2 := by
      rw [hρ, Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hr12 : r1 ≤ r2 := by linarith
  have hsph : ∀ r, r1 ≤ r → r ≤ r2 → ∀ u : ℂ, ‖u‖ = ρ → r ≠ ρ →
      ContinuousOn (fun w => (w - u)⁻¹ * g w) (sphere 0 r) := by
    intro r hr1 hr2 u hu hne w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hwu : w - u ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      exact hne (hw ▸ hu)
    exact (((continuousAt_id.sub continuousAt_const).inv₀ hwu).mul
      (hg w (hw ▸ hr1) (hw ▸ hr2)).continuousAt).continuousWithinAt
  have formula : ∀ u : ℂ, ‖u‖ = ρ → 2 * π * I * g u =
      (∮ w in C(0, r2), (w - u)⁻¹ * g w) - ∮ w in C(0, r1), (w - u)⁻¹ * g w := by
    intro u hu
    have hu1 : r1 ≤ ‖u‖ := by rw [hu]; linarith
    have hu2 : ‖u‖ ≤ r2 := by rw [hu]; linarith
    have hgu := hg u hu1 hu2
    have key := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := 0)
      (r := r1) (R := r2) h1 hr12 (f := dslope g u) (s := {u}) (countable_singleton u)
      (fun w hw => by
        have hw2 : ‖w‖ ≤ r2 := mem_closedBall_zero_iff.1 hw.1
        have hw1 : r1 ≤ ‖w‖ := not_lt.1 fun h => hw.2 (mem_ball_zero_iff.2 h)
        rcases eq_or_ne w u with rfl | hne
        · exact (continuousAt_dslope_same.2 hgu).continuousWithinAt
        · exact ((continuousAt_dslope_of_ne hne).2 (hg w hw1 hw2).continuousAt).continuousWithinAt)
      (fun w hw => by
        have hw2 : ‖w‖ < r2 := mem_ball_zero_iff.1 hw.1.1
        have hw1 : r1 < ‖w‖ := not_le.1 fun h => hw.1.2 (mem_closedBall_zero_iff.2 h)
        exact (differentiableAt_dslope_of_ne hw.2).2 (hg w hw1.le hw2.le))
    have split : ∀ r, r1 ≤ r → r ≤ r2 → r ≠ ρ → (∮ w in C(0, r), dslope g u w) =
        (∮ w in C(0, r), (w - u)⁻¹ * g w) - g u * ∮ w in C(0, r), (w - u)⁻¹ := by
      intro r hr1 hr2 hne
      have hr0 : 0 ≤ r := h1.le.trans hr1
      have hinv : ContinuousOn (fun w => (w - u)⁻¹) (sphere (0 : ℂ) r) := by
        refine (continuousOn_id.sub continuousOn_const).inv₀ fun w hw => ?_
        show w - u ≠ 0
        rw [sub_ne_zero]
        rintro rfl
        rw [mem_sphere_zero_iff_norm] at hw
        exact hne (hw ▸ hu)
      rw [← circleIntegral.integral_const_mul,
        ← circleIntegral.integral_sub ((hsph r hr1 hr2 u hu hne).circleIntegrable hr0)
          ((continuousOn_const.fun_mul hinv).circleIntegrable hr0)]
      refine circleIntegral.integral_congr hr0 fun w hw => ?_
      rw [mem_sphere_zero_iff_norm] at hw
      have hwu : w ≠ u := by
        rintro rfl
        exact hne (hw ▸ hu)
      simp only [dslope_of_ne _ hwu, slope, vsub_eq_sub, smul_eq_mul]
      ring
    have n1 : r1 ≠ ρ := by intro h; linarith
    have n2 : r2 ≠ ρ := by intro h; linarith
    rw [split r2 hr12 le_rfl n2, split r1 le_rfl hr12 n1] at key
    have i2 : (∮ w in C(0, r2), (w - u)⁻¹) = 2 * π * I :=
      circleIntegral.integral_sub_inv_of_mem_ball (by rw [mem_ball_zero_iff, hu]; linarith)
    have i1 : (∮ w in C(0, r1), (w - u)⁻¹) = 0 := by
      have hne : ∀ w ∈ closedBall (0 : ℂ) r1, w - u ≠ 0 := by
        intro w hw
        rw [sub_ne_zero]
        rintro rfl
        rw [mem_closedBall_zero_iff, hu] at hw
        linarith
      refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable h1.le
        countable_empty ((continuousOn_id.sub continuousOn_const).inv₀ hne) fun w hw => ?_
      exact (differentiableAt_id.sub_const u).inv (hne w (ball_subset_closedBall hw.1))
    rw [i1, i2] at key
    linear_combination -key
  have bound : ∀ r, r1 ≤ r → r ≤ r2 → r ≠ ρ → ∀ d : ℝ, 0 < d → (∀ w u : ℂ, ‖w‖ = r →
      ‖u‖ = ρ → d ≤ ‖w - u‖) →
      ‖(∮ w in C(0, r), (w - z)⁻¹ * g w) - ∮ w in C(0, r), (w - z')⁻¹ * g w‖ ≤
        2 * π * r * (2 * ρ / d ^ 2) := by
    intro r hr1 hr2 hne d hd0 hd
    have hr0 : 0 ≤ r := h1.le.trans hr1
    rw [← circleIntegral.integral_sub ((hsph r hr1 hr2 z hz hne).circleIntegrable hr0)
      ((hsph r hr1 hr2 z' hz' hne).circleIntegrable hr0)]
    refine circleIntegral.norm_integral_le_of_norm_le_const hr0 fun w hw => ?_
    rw [mem_sphere_zero_iff_norm] at hw
    have d1 := hd w z hw hz
    have d2 := hd w z' hw hz'
    have a1 : w - z ≠ 0 := norm_pos_iff.1 (hd0.trans_le d1)
    have a2 : w - z' ≠ 0 := norm_pos_iff.1 (hd0.trans_le d2)
    have e : (w - z)⁻¹ * g w - (w - z')⁻¹ * g w = (z - z') / ((w - z) * (w - z')) * g w := by
      field_simp
      ring
    rw [e, norm_mul, norm_div, norm_mul]
    have hzz : ‖z - z'‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by rw [hz, hz']; linarith)
    have hden : d ^ 2 ≤ ‖w - z‖ * ‖w - z'‖ := by
      rw [sq]
      exact mul_le_mul d1 d2 hd0.le (hd0.le.trans d1)
    calc ‖z - z'‖ / (‖w - z‖ * ‖w - z'‖) * ‖g w‖
        ≤ 2 * ρ / d ^ 2 * 1 := by
          exact mul_le_mul (div_le_div₀ (by linarith) hzz (pow_pos hd0 2) hden)
            (hb w (hw ▸ hr1) (hw ▸ hr2)) (norm_nonneg _) (by positivity)
      _ = 2 * ρ / d ^ 2 := mul_one _
  have b2 := bound r2 hr12 le_rfl (by intro h; linarith) (r2 / 2) (by linarith) fun w u hw hu => by
    have := norm_sub_norm_le w u
    rw [hw, hu] at this
    linarith
  have b1 := bound r1 le_rfl hr12 (by intro h; linarith) (ρ / 2) (by linarith) fun w u hw hu => by
    have := norm_sub_norm_le u w
    rw [hw, hu, norm_sub_rev] at this
    linarith
  have e2 : 2 * π * r2 * (2 * ρ / (r2 / 2) ^ 2) = 2 * π * (8 * (ρ / r2)) := by
    field_simp
    ring
  have e1 : 2 * π * r1 * (2 * ρ / (ρ / 2) ^ 2) = 2 * π * (8 * (r1 / ρ)) := by
    field_simp
    ring
  have q2 : ρ / r2 = √(r1 / r2) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, hρ,
      Real.sq_sqrt (mul_pos h1 h2).le]
    field_simp
  have q1 : r1 / ρ = √(r1 / r2) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, hρ,
      Real.sq_sqrt (mul_pos h1 h2).le]
    field_simp
  rw [e2, q2] at b2
  rw [e1, q1] at b1
  have total : ‖2 * π * I * (g z - g z')‖ ≤ 2 * π * (16 * √(r1 / r2)) := by
    have e : 2 * π * I * (g z - g z') =
        ((∮ w in C(0, r2), (w - z)⁻¹ * g w) - ∮ w in C(0, r2), (w - z')⁻¹ * g w) -
        ((∮ w in C(0, r1), (w - z)⁻¹ * g w) - ∮ w in C(0, r1), (w - z')⁻¹ * g w) := by
      rw [mul_sub, formula z hz, formula z' hz']
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add b2 b1).trans_eq ?_)
    ring
  have hn : ‖(2 : ℂ) * π * I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hn] at total
  exact le_of_mul_le_mul_left total (by positivity)

def ann (m : ℝ) : Set ℂ := {z | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1}

/-- If a ring of modulus `m` is mapped onto a set which misses zero and contains a long round
    annulus, `m` is large. -/
theorem depth {F : ℂ → ℂ} {Ω : Set ℂ} {m D r1 r2 : ℝ} (hm : 0 < m)
    (hd : DifferentiableOn ℂ F (ann m))
    (hb : BijOn F (ann m) Ω) (h0 : (0 : ℂ) ∉ Ω) (h1 : 0 < r1) (h4 : 4 * r1 ≤ r2)
    (hA : ∀ z : ℂ, r1 ≤ ‖z‖ → ‖z‖ ≤ r2 → z ∈ Ω) (hs : 16 * √(r1 / r2) < Real.exp (-D)) :
    D < m := by
  by_contra hmD
  rw [not_lt] at hmD
  have h2 : 0 < r2 := by linarith
  set S : Set ℂ := {w | w.re ∈ Ioo (-m) 0} with hS
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_re
  have hSc : Convex ℝ S := (convex_halfSpace_re_gt (-m)).inter (convex_halfSpace_re_lt 0)
  have hSne : S.Nonempty := ⟨((-m / 2 : ℝ) : ℂ), by
    constructor <;> rw [Complex.ofReal_re] <;> linarith⟩
  have hexp : exp '' S = ann m := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 hw.1
      · rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hw.2
    · intro hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
      refine ⟨log z, ?_, exp_log hz0⟩
      refine ⟨?_, ?_⟩ <;> rw [log_re]
      · exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz0)).2 hz.1
      · exact Real.log_neg (norm_pos_iff.2 hz0) hz.2
  have hUo : IsOpen (ann m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUp : IsPreconnected (ann m) := hexp ▸ hSc.isPreconnected.image _ continuous_exp.continuousOn
  obtain ⟨hΩ, hg⟩ := inverse_diff hUo hUp hd hb
  set g := Function.invFunOn F (ann m) with hgdef
  have hgU : ∀ y ∈ Ω, g y ∈ ann m := fun y hy => hb.surjOn.mapsTo_invFunOn hy
  have hFg : ∀ y ∈ Ω, F (g y) = y := fun y hy => hb.invOn_invFunOn.2 hy
  set ρ := √(r1 * r2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (mul_pos h1 h2)
  have hρ1 : r1 ≤ ρ := by
    rw [hρ]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hρ2 : ρ ≤ r2 := by
    rw [hρ, Real.sqrt_le_left h2.le]
    nlinarith
  set c : ℝ → ℂ := fun t => ρ * exp (t * I) with hc
  have hcn : ∀ t, ‖c t‖ = ρ := fun t => by
    simp only [hc]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hρ0.le]
  have hcΩ : ∀ t, c t ∈ Ω := fun t => hA _ (by rw [hcn]; exact hρ1) (by rw [hcn]; exact hρ2)
  set a0 := g (c 0) with ha0
  have ha0n : Real.exp (-m) < ‖a0‖ := (hgU _ (hcΩ 0)).1
  have ha00 : a0 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans ha0n)
  have hclose : ∀ t, ‖g (c t) / a0 - 1‖ < 1 := by
    intro t
    have ho : ‖g (c t) - a0‖ ≤ 16 * √(r1 / r2) :=
      osc h1 h4 (fun w w1 w2 => hg.differentiableAt (hΩ.mem_nhds (hA w w1 w2)))
        (fun w w1 w2 => (hgU _ (hA w w1 w2)).2.le) (hcn t) (hcn 0)
    have hlt : ‖g (c t) - a0‖ < ‖a0‖ :=
      ho.trans_lt (hs.trans_le ((Real.exp_le_exp.2 (by linarith)).trans ha0n.le))
    rw [div_sub_one ha00, norm_div, div_lt_one (norm_pos_iff.2 ha00)]
    exact hlt
  set w : ℝ → ℂ := fun t => log a0 + log (g (c t) / a0) with hw
  have hgc : Continuous fun t => g (c t) := by
    have : Continuous c := by simp only [hc]; fun_prop
    exact hg.continuousOn.comp_continuous this hcΩ
  have hwc : Continuous w := by
    refine continuous_const.add ((hgc.div_const a0).clog fun t => ?_)
    have := mem_slitPlane_of_norm_lt_one (hclose t)
    rwa [add_sub_cancel] at this
  have hew : ∀ t, exp (w t) = g (c t) := fun t => by
    have hg0 : g (c t) ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans (hgU _ (hcΩ t)).1)
    simp only [hw]
    rw [exp_add, exp_log ha00, exp_log (div_ne_zero hg0 ha00), mul_div_cancel₀ _ ha00]
  have hwS : ∀ t, w t ∈ S := fun t => by
    have h := hgU _ (hcΩ t)
    rw [← hew t] at h
    refine ⟨?_, ?_⟩
    · have := h.1; rw [Complex.norm_exp] at this; exact Real.exp_lt_exp.1 this
    · have := h.2; rw [Complex.norm_exp] at this; exact Real.exp_lt_one_iff.1 this
  have : ContractibleSpace S := hSc.contractibleSpace hSne
  have : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  have hmaps : ∀ v ∈ S, exp v ∈ ann m := fun v hv => hexp ▸ mem_image_of_mem _ hv
  have hΦ0 : ∀ v : S, F (exp v.1) ≠ 0 := fun v h => h0 (h ▸ hb.mapsTo (hmaps _ v.2))
  have hΦc : Continuous fun v : S => F (exp v.1) :=
    hd.continuousOn.comp_continuous (continuous_exp.comp continuous_subtype_val)
      fun v => hmaps _ v.2
  let Φ : C(S, {z : ℂ // z ≠ 0}) := ⟨fun v => ⟨F (exp v.1), hΦ0 v⟩, hΦc.subtype_mk _⟩
  obtain ⟨v0, hv0⟩ := hSne
  obtain ⟨Λ, ⟨-, hΛ⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts Φ ⟨v0, hv0⟩
    (log (F (exp v0))) (Subtype.ext (exp_log (hΦ0 ⟨v0, hv0⟩)))
  set f1 : ℝ → ℂ := fun t => Λ ⟨w t, hwS t⟩ with hf1
  have hf1c : Continuous f1 := Λ.continuous.comp (hwc.subtype_mk _)
  have hef : ∀ t, exp (f1 t) = exp ((Real.log ρ : ℂ) + t * I) := fun t => by
    have h := congrArg Subtype.val (congrFun hΛ ⟨w t, hwS t⟩)
    change exp (f1 t) = F (exp (w t)) at h
    rw [h, hew, hFg _ (hcΩ t), exp_add, ← Complex.ofReal_exp, Real.exp_log hρ0]
  set k0 := f1 0 - ((Real.log ρ : ℂ) + (0 : ℝ) * I) with hk0
  have hk : exp k0 = 1 := by rw [hk0, exp_sub, hef 0, div_self (exp_ne_zero _)]
  set f2 : ℝ → ℂ := fun t => (Real.log ρ : ℂ) + t * I + k0 with hf2
  have hf2c : Continuous f2 := by simp only [hf2]; fun_prop
  have heq : f1 = f2 := by
    refine isCoveringMap_exp.eq_of_comp_eq hf1c hf2c ?_ 0 ?_
    · funext t
      refine Subtype.ext ?_
      show exp (f1 t) = exp (f2 t)
      simp only [hf2]
      rw [hef t, exp_add _ k0, hk, mul_one]
    · simp only [hf2, hk0]
      ring
  have hper : f1 (2 * π) = f1 0 := by
    have hcp : c (2 * π) = c 0 := by
      simp only [hc]
      congr 1
      rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I]
      simp
    have : w (2 * π) = w 0 := by simp only [hw, hcp]
    simp only [hf1]
    congr 1
    exact Subtype.ext this
  have h := hper
  rw [heq] at h
  simp only [hf2] at h
  have : ((2 * π : ℝ) : ℂ) * I = 0 := by
    have h' := h
    push_cast at h' ⊢
    linear_combination h'
  have := mul_eq_zero.1 this
  rcases this with h3 | h3
  · exact (mul_pos two_pos Real.pi_pos).ne' (Complex.ofReal_eq_zero.1 h3)
  · exact I_ne_zero h3

end IGBlueprint.Lib.N78_RingDepth
