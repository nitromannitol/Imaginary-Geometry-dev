import IGBlueprint.Lib.N72_4FinHrdDefs
import IGBlueprint.Lib.N64_7FinBdy
import IGBlueprint.Lib.N63_6FinDefs
import IGBlueprint.Lib.N62_8FinRigCmp
import IGBlueprint.Lib.N10_8FinSep
import InteractingSLE.Foundations.Loewner.HullExists

/-!
# Node 72.4, `ProbeStep`: the chart onto a half disc

`jh u = u / (1 + u²)` maps the half disc onto the half-plane, `0` to `0` and `I` to the pole; `iv` is its inverse. `psi z R = z + R * iv` is a chart from the half-plane
onto the half disc of radius `R` at the real point `z`. The graphs of 72.4 need a chart of the whole half-plane onto a small set; this is the chart for the probes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N72_4Fin.Prb

open IGBlueprint IGBlueprint.Lib

/-- The closed half disc. -/
def K1 : Set ℂ := {u | 0 ≤ u.im ∧ ‖u‖ ≤ 1}
def jh (u : ℂ) : ℂ := u / (1 + u ^ 2)
def js (u : ℂ) : Sph := if 1 + u ^ 2 = 0 then pole else pt (jh u)

theorem K1_compact : IsCompact K1 := by
  have h : K1 = closedBall (0:ℂ) 1 ∩ {u | 0 ≤ u.im} := by
    ext u; simp [K1, and_comm]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)

theorem sq_ne {u : ℂ} (h : ‖u‖ < 1) : 1 + u ^ 2 ≠ 0 := fun e => by
  have h1 : ‖u ^ 2‖ = 1 := by rw [show u ^ 2 = -1 by linear_combination e, norm_neg, norm_one]
  rw [norm_pow] at h1
  nlinarith [norm_nonneg u]

theorem js_of {u : ℂ} (h : 1 + u ^ 2 ≠ 0) : js u = pt (jh u) := ite_eq_right h

theorem jh_im {u : ℂ} : (jh u).im = u.im * (1 - ‖u‖ ^ 2) / normSq (1 + u ^ 2) := by
  have h2 : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by rw [← normSq_eq_norm_sq, normSq_apply]
  unfold jh
  rw [div_im, h2]
  have h3 : (1 + u ^ 2).re = 1 + (u.re * u.re - u.im * u.im) := by simp [pow_two]
  have h4 : (1 + u ^ 2).im = u.re * u.im + u.im * u.re := by simp [pow_two]
  rw [h3, h4, ← sub_div]
  congr 1; ring

theorem js_inj : InjOn js K1 := by
  intro u hu v hv e
  by_cases h1 : 1 + u ^ 2 = 0
  · by_cases h2 : 1 + v ^ 2 = 0
    · have h3 : (u - v) * (u + v) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.1 h3 with h | h
      · exact sub_eq_zero.1 h
      · have h4 : v = -u := by linear_combination h
        have h5 := hv.1
        rw [h4, neg_im] at h5
        have h6 : u.im = 0 := le_antisymm (by linarith) hu.1
        have h7 := congrArg re h1
        simp [pow_two, h6] at h7
        nlinarith [mul_self_nonneg u.re]
    · rw [js_of h2, js, ite_eq_left h1] at e
      exact absurd e.symm (OnePoint.coe_ne_infty _)
  · by_cases h2 : 1 + v ^ 2 = 0
    · rw [js_of h1, js, ite_eq_left h2] at e
      exact absurd e (OnePoint.coe_ne_infty _)
    · rw [js_of h1, js_of h2] at e
      have e1 : jh u = jh v := OnePoint.coe_injective e
      unfold jh at e1
      rw [div_eq_div_iff h1 h2] at e1
      have h3 : (u - v) * (1 - u * v) = 0 := by linear_combination e1
      rcases mul_eq_zero.1 h3 with h | h
      · exact sub_eq_zero.1 h
      · have h4 : u * v = 1 := by linear_combination -h
        have h5 : ‖u‖ * ‖v‖ = 1 := by rw [← norm_mul, h4, norm_one]
        have h6 : ‖u‖ = 1 := le_antisymm hu.2 (by nlinarith [hv.2, norm_nonneg u, norm_nonneg v, hu.2])
        have h7 : v = conj u := by
          have h8 : u * conj u = 1 := by rw [mul_conj, normSq_eq_norm_sq, h6]; norm_num
          have h9 : u ≠ 0 := fun h => by rw [h] at h6; simp at h6
          exact mul_left_cancel₀ h9 (h4.trans h8.symm)
        have h8 := hv.1
        rw [h7, conj_im] at h8
        have h9 : u.im = 0 := le_antisymm (by linarith) hu.1
        rw [h7]
        exact (conj_eq_iff_im.2 h9).symm

theorem js_cont : Continuous js := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases h : u = 0
  · subst h
    have h1 : ∀ᶠ v in 𝓝 (0:ℂ), 1 + v ^ 2 ≠ 0 :=
      (show Continuous fun v : ℂ => 1 + v ^ 2 by fun_prop).continuousAt.eventually_ne (by simp)
    have h2 : ContinuousAt (fun v => pt (jh v)) 0 :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.div (by fun_prop) (by simp))
    exact h2.congr (h1.mono fun v hv => (js_of hv).symm)
  · have h1 : ∀ᶠ v in 𝓝 u, v ≠ 0 := continuousAt_id.eventually_ne h
    have h2 : ContinuousAt (fun v : ℂ => invert (pt ((1 + v ^ 2) / v))) u :=
      SphereTopology.continuous_invert.continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp ((by fun_prop : ContinuousAt (fun v : ℂ => 1 + v ^ 2) u).div continuousAt_id h))
    refine h2.congr (h1.mono fun v hv => ?_)
    show (if (1 + v ^ 2) / v = 0 then pole else pt ((1 + v ^ 2) / v)⁻¹) = _
    by_cases h3 : 1 + v ^ 2 = 0
    · rw [ite_eq_left (by rw [h3, zero_div]), js, ite_eq_left h3]
    · rw [ite_eq_right (div_ne_zero h3 hv), js_of h3, inv_div]; rfl

/-- The half-plane is covered. -/
theorem js_onto {y : ℂ} (hy : 0 < y.im) : ∃ u, 0 < u.im ∧ ‖u‖ < 1 ∧ jh u = y := by
  have hy0 : y ≠ 0 := fun h => by rw [h] at hy; simp at hy
  have h1 : -(1 / (2 * y)) ∈ QuantumZipper.H := by
    show 0 < (-(1 / (2 * y))).im
    rw [neg_im, one_div, inv_im]
    have h2 : 0 < normSq (2 * y) := normSq_pos.2 (by simp [hy0])
    have h3 : (2 * y).im = 2 * y.im := by simp
    rw [h3, neg_div, neg_neg]
    positivity
  obtain ⟨u, hu, e⟩ := InteractingSLE.bijOn_joukowski.surjOn h1
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu.1
  have hu2 : 0 < u.im := hu.2
  have hu0 : u ≠ 0 := fun h => by rw [h] at hu2; simp at hu2
  refine ⟨u, hu2, hu1, ?_⟩
  have h3 := sq_ne hu1
  unfold InteractingSLE.joukowski at e
  unfold jh
  rw [div_eq_iff h3]
  field_simp at e
  linear_combination e

theorem js_image : js '' K1 = closure half := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    by_cases h : 1 + u ^ 2 = 0
    · rw [js, ite_eq_left h]; exact N1_1.pole_mem_closure_half
    · rw [js_of h]
      refine N10_8Fin.mem_closed.2 ?_
      rw [jh_im]
      have := hu.2
      exact div_nonneg (mul_nonneg hu.1 (by nlinarith [norm_nonneg u])) (normSq_nonneg _)
  · refine closure_minimal ?_ (K1_compact.image js_cont).isClosed
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, h1, h2, h3⟩ := js_onto hy
    exact ⟨u, ⟨h1.le, h2.le⟩, by rw [js_of (sq_ne h2), h3]⟩

/-! ### The inverse -/

/-- The inverse map. -/
def ivs (p : Sph) : ℂ := Function.invFunOn js K1 p
def iv (y : ℂ) : ℂ := ivs (pt y)

theorem ivs_mem {p : Sph} (hp : p ∈ closure half) : ivs p ∈ K1 ∧ js (ivs p) = p := by
  have h : p ∈ js '' K1 := js_image ▸ hp
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem ivs_js {u : ℂ} (hu : u ∈ K1) : ivs (js u) = u :=
  js_inj (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)

theorem ivs_cont : ContinuousOn ivs (closure half) := by
  refine continuousOn_iff_isClosed.2 fun F hF => ⟨js '' (K1 ∩ F), ((K1_compact.inter_right hF).image js_cont).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨ivs p, ⟨(ivs_mem h2).1, h1⟩, (ivs_mem h2).2⟩, h2⟩
  · rintro ⟨⟨u, ⟨hu, hF'⟩, rfl⟩, h2⟩
    exact ⟨by rw [mem_preimage, ivs_js hu]; exact hF', h2⟩

theorem iv_jh {u : ℂ} (hu : u ∈ K1) (h : 1 + u ^ 2 ≠ 0) : iv (jh u) = u := by
  unfold iv; rw [← js_of h, ivs_js hu]

/-- The values in the open half-plane. -/
theorem iv_mem {y : ℂ} (hy : 0 < y.im) : 0 < (iv y).im ∧ ‖iv y‖ < 1 ∧ jh (iv y) = y := by
  obtain ⟨u, h1, h2, h3⟩ := js_onto hy
  have h4 : iv y = u := by rw [← h3]; exact iv_jh ⟨h1.le, h2.le⟩ (sq_ne h2)
  rw [h4]; exact ⟨h1, h2, h3⟩

theorem ivs_le {y : ℂ} (hy : pt y ∈ closure half) : ‖ivs (pt y)‖ ≤ 2 * ‖y‖ := by
  obtain ⟨h1, h2⟩ := ivs_mem hy
  set u := ivs (pt y)
  have h3 : 1 + u ^ 2 ≠ 0 := fun h => by
    rw [js, ite_eq_left h] at h2; exact OnePoint.coe_ne_infty _ h2.symm
  rw [js_of h3] at h2
  have h4 : u = y * (1 + u ^ 2) := by
    rw [← (OnePoint.coe_injective h2 : jh u = y)]; unfold jh; field_simp
  have h5 : ‖1 + u ^ 2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]; nlinarith [h1.2, norm_nonneg u]
  calc ‖u‖ = ‖y‖ * ‖1 + u ^ 2‖ := by rw [← norm_mul, ← h4]
    _ ≤ 2 * ‖y‖ := by nlinarith [norm_nonneg y]

theorem jh_le {u : ℂ} (hu : ‖u‖ ≤ 1/2) : ‖jh u‖ ≤ 2 * ‖u‖ := by
  have h1 : 1/2 ≤ ‖1 + u ^ 2‖ := by
    have := norm_sub_norm_le (1:ℂ) (-(u ^ 2))
    rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at this
    nlinarith [norm_nonneg u]
  unfold jh
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg u]

/-- The derivative of `jh` and its logarithm. -/
def th (u : ℂ) : ℂ := log (1 - u ^ 2) - 2 * log (1 + u ^ 2)

theorem re_pos {u : ℂ} (h : ‖u‖ < 1) : 0 < (1 - u ^ 2).re ∧ 0 < (1 + u ^ 2).re := by
  have h1 := abs_re_le_norm (u ^ 2)
  rw [norm_pow] at h1
  have h2 := abs_le.1 h1
  have h3 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  constructor
  · rw [sub_re, one_re]; linarith [h2.2]
  · rw [add_re, one_re]; linarith [h2.1]

theorem jh_deriv {u : ℂ} (h : ‖u‖ < 1) : HasDerivAt jh (exp (th u)) u := by
  obtain ⟨h1, h2⟩ := re_pos h
  have h3 : 1 - u ^ 2 ≠ 0 := fun e => by rw [e] at h1; simp at h1
  have h4 := sq_ne h
  have h5 : HasDerivAt (fun v : ℂ => 1 + v ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_add 1
  have h6 := (hasDerivAt_id u).div h5 h4
  have e : exp (th u) = (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by
    unfold th
    rw [exp_sub, exp_log h3, two_mul, exp_add, exp_log h4, ← pow_two]
  rw [e]
  refine h6.congr_deriv ?_
  simp only [id_eq]; congr 1; ring

theorem th_diff : DifferentiableOn ℂ th (ball 0 1) := fun u hu => by
  obtain ⟨h1, h2⟩ := re_pos (mem_ball_zero_iff.1 hu)
  have a1 : DifferentiableAt ℂ (fun v : ℂ => log (1 - v ^ 2)) u := DifferentiableAt.clog (by fun_prop) (Or.inl h1)
  have a2 : DifferentiableAt ℂ (fun v : ℂ => log (1 + v ^ 2)) u := DifferentiableAt.clog (by fun_prop) (Or.inl h2)
  exact (a1.sub (a2.const_mul 2)).differentiableWithinAt

theorem th_real {x : ℝ} (h : |x| < 1) : (th x).im = 0 := by
  have h1 : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have e : th x = ((Real.log (1 - x ^ 2) - 2 * Real.log (1 + x ^ 2) : ℝ) : ℂ) := by
    unfold th
    push_cast
    rw [ofReal_log (by linarith), ofReal_log (by positivity)]
    push_cast; rfl
  rw [e, ofReal_im]

theorem iv_deriv {y : ℂ} (hy : 0 < y.im) : HasDerivAt iv (exp (-th (iv y))) y := by
  obtain ⟨h1, h2, h3⟩ := iv_mem hy
  have hn : ∀ᶠ v in 𝓝 y, 0 < v.im := continuous_im.continuousAt.eventually_const_lt hy
  have hc : ContinuousAt iv y := by
    have h4 : ContinuousOn iv QuantumZipper.H := ivs_cont.comp OnePoint.continuous_coe.continuousOn fun v hv => subset_closure ⟨v, hv, rfl⟩
    exact h4.continuousAt (QuantumZipper.isOpen_H.mem_nhds hy)
  rw [exp_neg]
  exact HasDerivAt.of_local_left_inverse hc (jh_deriv h2) (exp_ne_zero _) (hn.mono fun v hv => (iv_mem hv).2.2)

/-! ### The chart onto the half disc at `z` -/

/-- The chart. -/
def psi (z R : ℝ) : SphereMap := fun p => pt ((z:ℂ) + R * ivs p)
/-- Its argument. -/
def psa (y : ℂ) : ℝ := -(th (iv y)).im

variable {z R : ℝ}

theorem psi_cont : ContinuousOn (psi z R) (closure half) :=
  OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.add (continuousOn_const.mul ivs_cont))

theorem psi_inj (hR : 0 < R) : InjOn (psi z R) (closure half) := fun p hp q hq e => by
  have h1 : (z:ℂ) + R * ivs p = z + R * ivs q := OnePoint.coe_injective e
  have h2 : ivs p = ivs q := mul_left_cancel₀ (ofReal_ne_zero.2 hR.ne') (add_left_cancel h1)
  rw [← (ivs_mem hp).2, ← (ivs_mem hq).2, h2]

theorem psi_image (hR : 0 < R) : psi z R '' half = pt '' (QuantumZipper.H ∩ ball (z:ℂ) R) := by
  have hc : (R:ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  ext p
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨h1, h2, -⟩ := iv_mem hy
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · show 0 < ((z:ℂ) + R * iv y).im
      rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; positivity
    · rw [mem_ball, dist_eq_norm, show (z:ℂ) + R * ivs (pt y) - z = R * iv y by unfold iv; ring, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
      nlinarith
  · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
    set u : ℂ := (v - z) / R with hu
    have h1 : 0 < u.im := by
      rw [hu, div_ofReal_im, sub_im, ofReal_im, sub_zero]; exact div_pos hv1 hR
    have h2 : ‖u‖ < 1 := by
      rw [hu, norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; rwa [mem_ball, dist_eq_norm] at hv2
    refine ⟨pt (jh u), ⟨_, ?_, rfl⟩, ?_⟩
    · show 0 < (jh u).im
      rw [jh_im]
      exact div_pos (mul_pos h1 (by nlinarith [norm_nonneg u])) (normSq_pos.2 (sq_ne h2))
    · show pt ((z:ℂ) + R * iv (jh u)) = _
      rw [iv_jh ⟨h1.le, h2.le⟩ (sq_ne h2), hu]; congr 1; field_simp; ring

theorem psi_deriv {y : ℂ} (hy : 0 < y.im) : HasDerivAt (localCoord (psi z R)) (R * exp (-th (iv y))) y :=
  ((iv_deriv hy).const_mul (R:ℂ)).const_add (z:ℂ)

theorem psi_chart (hR : 0 < R) : ChordChart (psi z R) (pt '' (QuantumZipper.H ∩ ball (z:ℂ) R)) (psi z R (pt 0)) (psi z R pole) := by
  refine ⟨⟨⟨N1_2.isRegion_half, ⟨?_, ?_⟩, ?_, psi_cont.mono subset_closure, fun y hy _ => ?_⟩, psi_cont⟩, rfl, rfl⟩
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.isOpen_H.inter isOpen_ball)
  · rw [← psi_image hR]; exact N1_2.isRegion_half.2.image _ (psi_cont.mono subset_closure)
  · rw [← psi_image hR]; exact ((psi_inj hR).mono subset_closure).bijOn_image
  · obtain ⟨v, hv, e⟩ := hy
    rw [← (OnePoint.coe_injective e : v = y)]; exact (psi_deriv hv).differentiableAt

theorem psi_lift (hR : 0 < R) : Lift H (localCoord (psi z R)) psa := by
  refine ⟨?_, fun y hy => ?_⟩
  · refine (continuous_im.comp_continuousOn (th_diff.continuousOn.comp (fun y hy => (iv_deriv hy).continuousAt.continuousWithinAt) fun y hy => ?_)).neg
    exact mem_ball_zero_iff.2 (iv_mem hy).2.1
  · rw [(psi_deriv hy).deriv]
    refine ⟨mul_ne_zero (ofReal_ne_zero.2 hR.ne') (exp_ne_zero _), ?_⟩
    rw [norm_mul, norm_real, Real.norm_of_nonneg hR.le, norm_exp]
    unfold psa cis
    rw [ofReal_mul, mul_assoc, ofReal_exp, ← exp_add]
    congr 2
    apply Complex.ext <;> simp

/-! ### The symmetric charts -/

/-- The scaled chart of the half-plane side. -/
theorem sym_jh : N63_6Fin.Sym (fun u => jh (((1/2:ℝ):ℂ) * u)) (fun u => th (((1/2:ℝ):ℂ) * u) + (Real.log (1/2) : ℝ)) := by
  have hm : ∀ {u : ℂ}, u ∈ ball (0:ℂ) 1 → ‖((1/2:ℝ):ℂ) * u‖ < 1 := fun {u} hu => by
    rw [norm_mul, norm_real]; rw [mem_ball_zero_iff] at hu; norm_num; linarith
  have hd : ∀ {u : ℂ}, u ∈ ball (0:ℂ) 1 → HasDerivAt (fun u => jh (((1/2:ℝ):ℂ) * u)) (exp (th (((1/2:ℝ):ℂ) * u)) * ((1/2:ℝ):ℂ)) u := fun {u} hu => by
    have := (jh_deriv (hm hu)).comp u ((hasDerivAt_id u).const_mul ((1/2:ℝ):ℂ))
    rw [mul_one] at this; exact this
  have ht : DifferentiableOn ℂ (fun u => th (((1/2:ℝ):ℂ) * u) + ((Real.log (1/2) : ℝ) : ℂ)) (ball 0 1) :=
    (th_diff.comp (by fun_prop) fun u hu => mem_ball_zero_iff.2 (hm hu)).add_const _
  refine ⟨fun u hu => (hd hu).differentiableAt.differentiableWithinAt, fun u hu v hv e => ?_, by simp [jh], fun u hu => ?_, ht, fun u hu => ?_, ?_⟩
  · have a := sq_ne (hm hu)
    have b := sq_ne (hm hv)
    dsimp only [jh] at e
    rw [div_eq_div_iff a b] at e
    have h3 : (((1/2:ℝ):ℂ) * u - ((1/2:ℝ):ℂ) * v) * (1 - (((1/2:ℝ):ℂ) * u) * (((1/2:ℝ):ℂ) * v)) = 0 := by linear_combination e
    rcases mul_eq_zero.1 h3 with h | h
    · exact mul_left_cancel₀ (by norm_num) (sub_eq_zero.1 h)
    · exfalso
      have h4 : ‖(((1/2:ℝ):ℂ) * u) * (((1/2:ℝ):ℂ) * v)‖ = 1 := by
        rw [show (((1/2:ℝ):ℂ) * u) * (((1/2:ℝ):ℂ) * v) = 1 by linear_combination -h, norm_one]
      rw [norm_mul] at h4
      nlinarith [hm hu, hm hv, norm_nonneg (((1/2:ℝ):ℂ) * u), norm_nonneg (((1/2:ℝ):ℂ) * v)]
  · show 0 < (jh _).im
    have h1 := hm hu.2
    rw [jh_im, im_ofReal_mul]
    exact div_pos (mul_pos (mul_pos (by norm_num) hu.1) (by nlinarith [norm_nonneg (((1/2:ℝ):ℂ) * u)])) (normSq_pos.2 (sq_ne h1))
  · rw [(hd hu).deriv, exp_add, ← ofReal_exp, Real.exp_log (by norm_num)]
  · refine N62_8Fin.real_jets ht fun x hx => ?_
    show (th (((1/2:ℝ):ℂ) * (x:ℂ)) + ((Real.log (1/2) : ℝ) : ℂ)).im = 0
    rw [add_im, ofReal_im, add_zero, ← ofReal_mul]
    exact th_real (by rw [abs_mul]; norm_num; linarith [abs_nonneg x])

/-- The scaling on the side of the half disc. -/
theorem sym_scale (hR : 0 < R) : N63_6Fin.Sym (fun u => (R:ℂ) * u) (fun _ => ((Real.log R : ℝ) : ℂ)) := by
  refine ⟨by fun_prop, fun u _ v _ e => mul_left_cancel₀ (ofReal_ne_zero.2 hR.ne') e, by simp, fun u hu => ?_, by fun_prop, fun u _ => ?_, ?_⟩
  · show 0 < ((R:ℂ) * u).im
    rw [im_ofReal_mul]; exact mul_pos hR hu.1
  · rw [← ofReal_exp, Real.exp_log hR]
    have := ((hasDerivAt_id u).const_mul (R:ℂ)).deriv
    rw [mul_one] at this; exact this.symm
  · exact N62_8Fin.real_jets (by fun_prop) fun x _ => ofReal_im _

end IGBlueprint.Lib.N72_4Fin.Prb
