import InteractingSLE.Spec.Ito.ACChain
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Three lemmas of real analysis for the end limit

No unit of clock time can be spent along a steep tube; a path pushed away from `π` converges;
the argument of an absolutely continuous path in the upper half plane.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.PrintedIV.EndReal

theorem neg_cot_le {x ε : ℝ} (hx : 0 < x) (hxε : x ≤ π + 4 * ε) (hε : 0 ≤ ε) (hε8 : 8 * ε < π) :
    -(Real.cos (x / 2) / Real.sin (x / 2)) ≤ Real.tan (2 * ε) := by
  have h1 : -(Real.cos (x / 2) / Real.sin (x / 2)) = Real.tan (x / 2 - π / 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, neg_div]
  rw [h1]
  have hπ := Real.pi_pos
  refine Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith)

/-- A unit of clock time along a steep tube is impossible. -/
theorem no_tube {ψ k : ℝ → ℝ} {a b c ε : ℝ} (hab : a ≤ b) (hψ : ContinuousOn ψ (Icc a b))
    (hk : ContinuousOn k (Icc a b)) (hk0 : ∀ t ∈ Icc a b, 0 ≤ k t) (hk1 : ∫ t in a..b, k t = 1)
    (hr : ∀ t ∈ Icc a b, 0 < ψ t ∧ ψ t < 2 * π) (hc : 0 < c) (hε : 0 < ε) (hε8 : 8 * ε < π)
    (hεc : 3 * ε + c * Real.tan (2 * ε) ≤ π) (ha : ψ a ≤ π)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ψ y - ψ x ≤ 3 * ε - 4 * π * (∫ t in x..y, k t)
      + c * ∫ t in x..y, -(Real.cos (ψ t / 2) / Real.sin (ψ t / 2)) * k t) : False := by
  have hπ := Real.pi_pos
  have htan : 0 ≤ Real.tan (2 * ε) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  have hcot : ContinuousOn (fun t => -(Real.cos (ψ t / 2) / Real.sin (ψ t / 2)) * k t)
      (Icc a b) := by
    refine ((ContinuousOn.div (Real.continuous_cos.comp_continuousOn (hψ.div_const 2))
      (Real.continuous_sin.comp_continuousOn (hψ.div_const 2)) fun t ht => ?_).neg).mul hk
    have := hr t ht
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [this.1]) (by linarith [this.2])).ne'
  have hbound : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ t ∈ Icc x y, ψ t ≤ π + 4 * ε) →
      (∫ t in x..y, -(Real.cos (ψ t / 2) / Real.sin (ψ t / 2)) * k t)
        ≤ Real.tan (2 * ε) * ∫ t in x..y, k t := by
    intro x y hax hxy hyb hle
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hax hyb
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxy ?_ ?_ fun t ht => ?_
    · exact (hcot.mono hsub).intervalIntegrable_of_Icc hxy
    · exact ((hk.mono hsub).intervalIntegrable_of_Icc hxy).const_mul _
    · exact mul_le_mul_of_nonneg_right
        (neg_cot_le (hr t (hsub ht)).1 (hle t ht) hε.le hε8) (hk0 t (hsub ht))
  have hI0 : ∀ x y, a ≤ x → x ≤ y → y ≤ b → 0 ≤ ∫ t in x..y, k t := fun x y hax hxy hyb =>
    intervalIntegral.integral_nonneg hxy fun t ht => hk0 t (Icc_subset_Icc hax hyb ht)
  have hlow : ∀ t ∈ Icc a b, ψ t < π + 4 * ε := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t₁, ht₁, ht₁'⟩ := hcon
    set A := Icc a b ∩ ψ ⁻¹' Ici (π + 4 * ε) with hA
    have hAc : IsClosed A := hψ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hAb : BddBelow A := ⟨a, fun t ht => ht.1.1⟩
    have hv : sInf A ∈ A := hAc.csInf_mem ⟨t₁, ht₁, ht₁'⟩ hAb
    set v := sInf A with hvd
    have hav : a ≤ v := hv.1.1
    have hψv : ψ v = π + 4 * ε := by
      obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hav
        (hψ.mono (Icc_subset_Icc le_rfl hv.1.2)) (show π + 4 * ε ∈ Icc (ψ a) (ψ v) from
          ⟨by linarith, hv.2⟩)
      have hwA : w ∈ A := ⟨⟨hw.1, hw.2.trans hv.1.2⟩, hwe.ge⟩
      have hwv : w = v := le_antisymm hw.2 (csInf_le hAb hwA)
      rw [← hwv]
      exact hwe
    set C := Icc a v ∩ ψ ⁻¹' Iic π with hC
    have hCc : IsClosed C :=
      (hψ.mono (Icc_subset_Icc le_rfl hv.1.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic
    have hCb : BddAbove C := ⟨v, fun t ht => ht.1.2⟩
    have hu : sSup C ∈ C := hCc.csSup_mem ⟨a, ⟨le_rfl, hav⟩, ha⟩ hCb
    set u := sSup C with hud
    have huv : u ≤ v := hu.1.2
    have hψu : ψ u = π := by
      obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc huv
        (hψ.mono (Icc_subset_Icc hu.1.1 hv.1.2)) (show π ∈ Icc (ψ u) (ψ v) from
          ⟨hu.2, by linarith⟩)
      have hwC : w ∈ C := ⟨⟨hu.1.1.trans hw.1, hw.2⟩, hwe.le⟩
      have hwu : w = u := le_antisymm (le_csSup hCb hwC) hw.1
      rw [← hwu]
      exact hwe
    have hle : ∀ t ∈ Icc u v, ψ t ≤ π + 4 * ε := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with he | hlt
      · rw [he, hψv]
      refine le_of_lt (not_le.1 fun hge => ?_)
      have htA : t ∈ A := ⟨⟨hu.1.1.trans ht.1, ht.2.trans hv.1.2⟩, hge⟩
      exact absurd (csInf_le hAb htA) (not_le.2 hlt)
    have h1 := h u v hu.1.1 huv hv.1.2
    have h2 := mul_le_mul_of_nonneg_left (hbound u v hu.1.1 huv hv.1.2 hle) hc.le
    have h3 := hI0 u v hu.1.1 huv hv.1.2
    have h4 : c * Real.tan (2 * ε) * (∫ t in u..v, k t) ≤ 4 * π * ∫ t in u..v, k t :=
      mul_le_mul_of_nonneg_right (by linarith) h3
    rw [hψv, hψu] at h1
    rw [← mul_assoc] at h2
    linarith
  have h1 := h a b le_rfl hab le_rfl
  have h2 := mul_le_mul_of_nonneg_left (hbound a b le_rfl hab le_rfl fun t ht => (hlow t ht).le) hc.le
  rw [hk1] at h1 h2
  have h3 := (hr b ⟨hab, le_rfl⟩).1
  linarith

/-- A path which can only go down below `π`, up to `δ`, and stays below `π - 2 δ` once. -/
theorem osc_of_below {θ : ℝ≥0 → ℝ} {S : Set ℝ≥0} {t₀ y : ℝ≥0} {δ : ℝ}
    (hS : ∀ t ∈ S, ∀ r ≤ t, r ∈ S) (hc : ContinuousOn θ S) (h0 : ∀ t ∈ S, 0 < θ t)
    (hδ : 0 < δ) (hq : ∀ x z, t₀ ≤ x → x ≤ z → z ∈ S → (∀ t ∈ Icc x z, θ t ≤ π) →
      θ z ≤ θ x + δ) (hyS : y ∈ S) (hty : t₀ ≤ y) (hy : θ y < π - 2 * δ) :
    ∃ x₀ ∈ S, ∀ x ∈ S, ∀ z ∈ S, x₀ ≤ x → x₀ ≤ z → |θ x - θ z| ≤ 2 * δ := by
  have hπ := Real.pi_pos
  have hbelow : ∀ t ∈ S, y ≤ t → θ t < π := by
    intro t ht hyt
    by_contra hcon
    rw [not_lt] at hcon
    have hsub : Icc y t ⊆ S := fun r hr => hS t ht r hr.2
    set A := Icc y t ∩ θ ⁻¹' Ici π with hA
    have hAc : IsClosed A := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hAb : BddBelow A := OrderBot.bddBelow _
    have hw : sInf A ∈ A := hAc.csInf_mem ⟨t, ⟨hyt, le_rfl⟩, hcon⟩ hAb
    set w := sInf A with hwd
    have hθw : θ w = π := by
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hw.1.1
        (hc.mono fun r hr => hsub ⟨hr.1, hr.2.trans hw.1.2⟩)
        (show π ∈ Icc (θ y) (θ w) from ⟨by linarith, hw.2⟩)
      have huA : u ∈ A := ⟨⟨hu.1, hu.2.trans hw.1.2⟩, hue.ge⟩
      have huw : u = w := le_antisymm hu.2 (csInf_le hAb huA)
      rw [← huw]
      exact hue
    have hle : ∀ r ∈ Icc y w, θ r ≤ π := by
      intro r hr
      rcases eq_or_lt_of_le hr.2 with he | hlt
      · rw [he, hθw]
      refine le_of_lt (not_le.1 fun hge => ?_)
      exact absurd (csInf_le hAb (show r ∈ A from ⟨⟨hr.1, hr.2.trans hw.1.2⟩, hge⟩))
        (not_le.2 hlt)
    have := hq y w hty hw.1.1 (hsub hw.1) hle
    rw [hθw] at this
    linarith
  set R := θ '' (S ∩ Ici y) with hR
  have hRne : R.Nonempty := ⟨θ y, y, ⟨hyS, self_mem_Ici⟩, rfl⟩
  have hRb : BddBelow R := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    exact (h0 t ht.1).le⟩
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hRne (lt_add_of_pos_right (sInf R) hδ)
  refine ⟨x₀, hx₀.1, fun x hx z hz hxx hzz => ?_⟩
  have key : ∀ t ∈ S, x₀ ≤ t → sInf R ≤ θ t ∧ θ t ≤ sInf R + 2 * δ := by
    intro t ht hxt
    refine ⟨csInf_le hRb ⟨t, ⟨ht, le_trans hx₀.2 hxt⟩, rfl⟩, ?_⟩
    have := hq x₀ t (hty.trans hx₀.2) hxt ht fun r hr =>
      (hbelow r (hS t ht r hr.2) (le_trans hx₀.2 hr.1)).le
    linarith
  have h1 := key x hx hxx
  have h2 := key z hz hzz
  rw [abs_sub_le_iff]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A path pushed away from `π` up to small errors converges. -/
theorem cauchy_of_push {θ : ℝ≥0 → ℝ} {S : Set ℝ≥0} (hS : ∀ t ∈ S, ∀ r ≤ t, r ∈ S)
    (hc : ContinuousOn θ S) (h0 : ∀ t ∈ S, 0 < θ t ∧ θ t < 2 * π)
    (hq : ∀ δ > 0, ∃ t₀ ∈ S, ∀ x y, t₀ ≤ x → x ≤ y → y ∈ S →
      ((∀ t ∈ Icc x y, θ t ≤ π) → θ y ≤ θ x + δ) ∧ ((∀ t ∈ Icc x y, π ≤ θ t) → θ x - δ ≤ θ y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ ∈ S, ∀ x ∈ S, ∀ y ∈ S, t₀ ≤ x → t₀ ≤ y → |θ x - θ y| ≤ ε := by
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨t₀, ht₀, H⟩ := hq _ hδ
  by_cases hfar : ∃ y ∈ S, t₀ ≤ y ∧ 2 * (ε / 4) < |θ y - π|
  swap
  · push Not at hfar
    refine ⟨t₀, ht₀, fun x hx y hy htx hty => ?_⟩
    have h1 := abs_le.1 (hfar x hx htx)
    have h2 := abs_le.1 (hfar y hy hty)
    rw [abs_sub_le_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨y, hy, hty, hf⟩ := hfar
  rcases lt_abs.1 hf with hf | hf
  swap
  · obtain ⟨x₀, hx₀, K⟩ := osc_of_below (θ := θ) (t₀ := t₀) (y := y) hS hc (fun t ht => (h0 t ht).1)
      hδ (fun x z h1 h2 h3 h4 => (H x z h1 h2 h3).1 h4) hy hty (by linarith)
    exact ⟨x₀, hx₀, fun x hx z hz h1 h2 => (K x hx z hz h1 h2).trans (by linarith)⟩
  · obtain ⟨x₀, hx₀, K⟩ := osc_of_below (θ := fun t => 2 * π - θ t) (t₀ := t₀) (y := y) hS
      (continuousOn_const.sub hc) (fun t ht => sub_pos.2 (h0 t ht).2) hδ
      (fun x z h1 h2 h3 h4 => by
        have := (H x z h1 h2 h3).2 fun t ht => by linarith [h4 t ht]
        linarith) hy hty (by linarith)
    refine ⟨x₀, hx₀, fun x hx z hz h1 h2 => ?_⟩
    have := K z hz x hx h2 h1
    rw [show 2 * π - θ z - (2 * π - θ x) = θ x - θ z by ring] at this
    exact this.trans (by linarith)

/-- The argument of an absolutely continuous path which stays high in the upper half plane. -/
theorem arg_sub {z dz : ℝ → ℂ} {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hdz : IntervalIntegrable dz volume a b)
    (hz : ∀ t ∈ Icc a b, z t = z a + ∫ s in a..t, dz s) (him : ∀ t ∈ Icc a b, η ≤ (z t).im) :
    (z b).arg - (z a).arg = ∫ s in a..b, (dz s / z s).im := by
  have hslit : ∀ w : ℂ, η ≤ w.im → w ∈ Complex.slitPlane := fun w hw =>
    Complex.mem_slitPlane_iff.2 (Or.inr (hη.trans_le hw).ne')
  have hlip : ∀ x y : ℂ, η ≤ x.im → η ≤ y.im → |x.arg - y.arg| ≤ η⁻¹ * ‖x - y‖ := by
    intro x y hx hy
    have hconv : Convex ℝ {w : ℂ | η ≤ w.im} :=
      (convex_Ici η).linear_preimage Complex.imCLM.toLinearMap
    have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.log)
      (f' := fun w => w⁻¹) (C := η⁻¹)
      (fun w hw => (Complex.hasStrictDerivAt_log (hslit w hw)).hasDerivAt.hasDerivWithinAt)
      (fun w hw => by
        rw [norm_inv]
        exact inv_anti₀ hη (le_trans hw ((le_abs_self _).trans (Complex.abs_im_le_norm w)))) hy hx
    refine le_trans ?_ h
    have e : x.arg - y.arg = (Complex.log x - Complex.log y).im := by
      rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    rw [e]
    exact Complex.abs_im_le_norm _
  have hab' : uIcc a b = Icc a b := uIcc_of_le hab
  set f : ℝ → ℝ := fun t => (z t).arg with hf
  have hAC : AbsolutelyContinuousOnInterval f a b := by
    have hg := (hdz.norm.const_mul η⁻¹).absolutelyContinuousOnInterval_intervalIntegral
      (c := a) left_mem_uIcc
    refine InteractingSLE.Ito.absolutelyContinuousOnInterval_of_dist_le hg fun x hx y hy => ?_
    have hi : ∀ u ∈ uIcc a b, IntervalIntegrable dz volume a u := fun u hu =>
      hdz.mono_set (uIcc_subset_uIcc left_mem_uIcc hu)
    have hni : ∀ u ∈ uIcc a b, IntervalIntegrable (fun s => η⁻¹ * ‖dz s‖) volume a u :=
      fun u hu => (hi u hu).norm.const_mul _
    have hxy : z x - z y = ∫ s in y..x, dz s := by
      rw [hz x (hab' ▸ hx), hz y (hab' ▸ hy), add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hi x hx) (hi y hy)]
    rw [Real.dist_eq, Real.dist_eq,
      intervalIntegral.integral_interval_sub_left (hni x hx) (hni y hy),
      intervalIntegral.integral_const_mul, abs_mul, abs_of_pos (inv_pos.2 hη)]
    refine (hlip _ _ (him x (hab' ▸ hx)) (him y (hab' ▸ hy))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hη.le)
    rw [hxy, intervalIntegral.abs_integral_eq_abs_integral_uIoc]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (le_abs_self _)
  rw [show (z b).arg - (z a).arg = f b - f a from rfl, ← hAC.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have hb : ∀ᵐ t : ℝ ∂volume, t ≠ b := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hdz.ae_hasDerivAt_integral, hb] with t ht htb hmem
  rw [uIoc_of_le hab] at hmem
  have htI : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
  have htu : t ∈ uIcc a b := hab' ▸ Ioo_subset_Icc_self htI
  have hd : HasDerivAt z (dz t) t := by
    refine ((ht htu a left_mem_uIcc).const_add (z a)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with r hr
    exact hz r (Ioo_subset_Icc_self hr)
  have hl := hd.clog_real (hslit _ (him t (Ioo_subset_Icc_self htI)))
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hl
  have e : f = fun r => Complex.imCLM (Complex.log (z r)) := by
    funext r
    simp only [hf, Complex.imCLM_apply, Complex.log_im]
  rw [e]
  exact hi.deriv

end IGBlueprint.PrintedIV.EndReal
