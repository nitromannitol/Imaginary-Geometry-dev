import QuantumZipper.Proofs.Complex.JSLayerDecay
import QuantumZipper.Proofs.Complex.JSLayerShadowFinal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Charts of a conformal image of a Hölder arc

Let `f` be a conformal map of the upper half plane which is Hölder on every box, `A` a compact set
on the boundary of its image (`A ⊆ f '' [-M, M]`, disjoint from `f '' H`) and `G` a conformal map
of an open neighbourhood of `A`. Then `G '' A` is covered by finitely many charts with finite
shadow sums. The charts are `z ↦ G (f (x + δ J z))`, where `J` maps the upper half plane onto the
upper half of the unit disc.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex
open scoped ENNReal

namespace IGBlueprint

open QuantumZipper QuantumZipper.JS

namespace SeamCharts

/-- The conformal map of the upper half plane onto the upper half of the unit disc, the inverse of
`w ↦ w / (1 + w ^ 2)`. -/
def J (z : ℂ) : ℂ := 2 * z / (1 + (1 - 4 * z ^ 2) ^ (1 / 2 : ℂ))

lemma sq_sqrt (a : ℂ) : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by
  have h := Complex.cpow_nat_inv_pow a (n := 2) two_ne_zero
  simpa [one_div] using h

lemma sqrt_re_nonneg (a : ℂ) : 0 ≤ (a ^ (1 / 2 : ℂ)).re := by
  by_cases ha : a = 0
  · simp [ha]
  rw [Complex.cpow_def_of_ne_zero ha, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  have h1 := Complex.neg_pi_lt_arg a
  have h2 := Complex.arg_le_pi a
  have : (Complex.log a * (1 / 2 : ℂ)).im = a.arg / 2 := by
    rw [one_div, ← div_eq_mul_inv, Complex.div_ofNat_im, Complex.log_im]
  rw [this]
  constructor <;> linarith

lemma den_ne (a : ℂ) : (1 : ℂ) + a ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith [sqrt_re_nonneg a]

lemma J_quad (z : ℂ) : z * (1 + J z ^ 2) = J z := by
  have h1 := den_ne (1 - 4 * z ^ 2)
  have h2 := sq_sqrt (1 - 4 * z ^ 2)
  unfold J
  set s := (1 - 4 * z ^ 2) ^ (1 / 2 : ℂ) with hs
  field_simp
  linear_combination z * h2

lemma norm_J_le_one (z : ℂ) : ‖J z‖ ≤ 1 := by
  set s := (1 - 4 * z ^ 2) ^ (1 / 2 : ℂ) with hs
  have h1 : (1 : ℂ) + s ≠ 0 := den_ne _
  have h2 : s ^ 2 = 1 - 4 * z ^ 2 := sq_sqrt _
  have hre : 0 ≤ s.re := sqrt_re_nonneg _
  have hle : ‖1 - s‖ ≤ ‖1 + s‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [normSq_apply, sub_re, one_re, sub_im, one_im, add_re, add_im]
    nlinarith
  have h4 : ‖2 * z‖ ^ 2 ≤ ‖1 + s‖ ^ 2 := by
    have : (2 * z) ^ 2 = (1 - s) * (1 + s) := by linear_combination h2
    rw [← norm_pow, this, norm_mul, sq]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h5 : ‖2 * z‖ ≤ ‖1 + s‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4
  unfold J
  rw [← hs, norm_div]
  exact div_le_one_of_le₀ h5 (norm_nonneg _)

lemma J_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (J z).im := by
  have hq := J_quad z
  set w := J z with hw
  have hne : 1 + w ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    rw [← hq] at h
    norm_num at h
  have hz' : z = w / (1 + w ^ 2) := by rw [eq_div_iff hne]; exact hq
  have him : z.im = w.im * (1 - normSq w) / normSq (1 + w ^ 2) := by
    rw [hz', Complex.div_im, ← sub_div]
    congr 1
    simp only [normSq_apply, add_re, one_re, add_im, one_im, sq, mul_re, mul_im]
    ring
  have h1 : normSq w ≤ 1 := by
    rw [← Complex.sq_norm]
    have := norm_J_le_one z
    rw [← hw] at this
    nlinarith [norm_nonneg w]
  have h2 : 0 < w.im * (1 - normSq w) := by
    rw [him] at hz
    have := normSq_pos.2 hne
    exact (div_pos_iff_of_pos_right this).1 hz
  exact pos_of_mul_pos_left h2 (by linarith)

lemma differentiableOn_J : DifferentiableOn ℂ J H := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hz' : 0 < z.im := hz
  have hsl : 1 - 4 * z ^ 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    by_contra h
    rw [not_or, not_not] at h
    obtain ⟨hre, him⟩ := h
    simp only [sq, sub_re, one_re, mul_re, sub_im, one_im, mul_im, re_ofNat, im_ofNat, zero_mul,
      sub_zero, zero_sub, add_zero, neg_eq_zero] at hre him
    have h0 : z.re * z.im = 0 := by linarith
    have hr : z.re = 0 := (mul_eq_zero.1 h0).resolve_right hz'.ne'
    rw [hr] at hre
    exact hre (by nlinarith)
  unfold J
  refine DifferentiableAt.div (by fun_prop) ?_ (den_ne _)
  refine (differentiableAt_const _).add ?_
  exact DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) hsl

lemma injOn_J : InjOn J H := by
  intro a _ b _ h
  have ha := J_quad a
  have hb := J_quad b
  rw [h] at ha
  have hne : 1 + J b ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hb
    rw [← hb] at h0
    norm_num at h0
  exact mul_right_cancel₀ hne (ha.trans hb.symm)

/-- The box on which the charts live. -/
def box : Set ℂ := Icc (-2 * (1 / 16 : ℝ)) (2 * (1 / 16)) ×ℂ Icc 0 (4 * (1 / 16))

lemma norm_of_mem_box {z : ℂ} (hz : z ∈ box) : ‖z‖ ≤ 3 / 8 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have := Complex.norm_le_abs_re_add_abs_im z
  have h5 : |z.re| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  have h6 : |z.im| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

lemma norm_J_le {z : ℂ} (hz : z ∈ box) : ‖J z‖ ≤ 3 / 4 := by
  have hre := sqrt_re_nonneg (1 - 4 * z ^ 2)
  have h1 : 1 ≤ ‖(1 : ℂ) + (1 - 4 * z ^ 2) ^ (1 / 2 : ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [add_re, one_re]
    linarith
  unfold J
  rw [norm_div, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2, div_le_iff₀ (by linarith)]
  nlinarith [norm_of_mem_box hz, norm_nonneg z]

lemma lip_J {z w : ℂ} (hz : z ∈ box) (hw : w ∈ box) : ‖J z - J w‖ ≤ 6 * ‖z - w‖ := by
  set a := J z with ha
  set b := J w with hb
  have hz' := J_quad z
  have hw' := J_quad w
  rw [← ha] at hz'
  rw [← hb] at hw'
  have e : (z - w) * ((1 + a ^ 2) * (1 + b ^ 2)) = (a - b) * (1 - a * b) := by
    linear_combination (1 + b ^ 2) * hz' - (1 + a ^ 2) * hw'
  have na : ‖a‖ ≤ 3 / 4 := norm_J_le hz
  have nb : ‖b‖ ≤ 3 / 4 := norm_J_le hw
  have hsq : ∀ c : ℂ, ‖c‖ ≤ 3 / 4 → ‖1 + c ^ 2‖ ≤ 25 / 16 := by
    intro c hc
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    nlinarith [norm_nonneg c]
  have hlow : 7 / 16 ≤ ‖1 - a * b‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (a * b)
    rw [norm_one, norm_mul] at h1
    nlinarith [norm_nonneg a, norm_nonneg b]
  have h2 := congrArg norm e
  rw [norm_mul, norm_mul, norm_mul] at h2
  have h3 : ‖1 + a ^ 2‖ * ‖1 + b ^ 2‖ ≤ 625 / 256 := by
    have := mul_le_mul (hsq a na) (hsq b nb) (norm_nonneg _) (by norm_num)
    linarith
  have h4 : ‖a - b‖ * (7 / 16) ≤ ‖z - w‖ * (625 / 256) :=
    calc ‖a - b‖ * (7 / 16) ≤ ‖a - b‖ * ‖1 - a * b‖ :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      _ = ‖z - w‖ * (‖1 + a ^ 2‖ * ‖1 + b ^ 2‖) := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  linarith [norm_nonneg (z - w)]

lemma im_J_nonneg {z : ℂ} (hz : z ∈ box) : 0 ≤ (J z).im := by
  rcases hz.2.1.lt_or_eq with h | h
  · exact (J_im_pos h).le
  · have hz0 : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h])
    have habs : |z.re| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hpos : 0 ≤ 1 - 4 * z.re ^ 2 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
    have hJ : J z = ((2 * z.re / (1 + (1 - 4 * z.re ^ 2) ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by
      have e : (1 - 4 * z ^ 2 : ℂ) = ((1 - 4 * z.re ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hz0]
        push_cast
        ring
      unfold J
      rw [e, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_cpow hpos]
      push_cast
      rw [← hz0]
    rw [hJ, Complex.ofReal_im]

/-- `J` undoes `w ↦ w / (1 + w ^ 2)` on the real segment `(-1, 1)`. -/
lemma J_real {u : ℝ} (hu : |u| < 1) : J ((u / (1 + u ^ 2) : ℝ) : ℂ) = (u : ℂ) := by
  have h1 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have h2 : u ^ 2 < 1 := by
    nlinarith [sq_abs u, abs_nonneg u]
  have hs : ((1 : ℂ) - 4 * ((u / (1 + u ^ 2) : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ)
      = (((1 - u ^ 2) / (1 + u ^ 2) : ℝ) : ℂ) := by
    have hnn : (0 : ℝ) ≤ (1 - u ^ 2) / (1 + u ^ 2) := div_nonneg (by linarith) h1.le
    have e : (1 : ℂ) - 4 * ((u / (1 + u ^ 2) : ℝ) : ℂ) ^ 2
        = ((((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 : ℝ) : ℂ) := by
      have : (1 : ℝ) - 4 * (u / (1 + u ^ 2)) ^ 2 = ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 := by
        field_simp
        ring
      exact_mod_cast congrArg Complex.ofReal this
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [e, e2, ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hnn]
  unfold J
  rw [hs]
  have : (2 : ℝ) * (u / (1 + u ^ 2)) / (1 + (1 - u ^ 2) / (1 + u ^ 2)) = u := by
    field_simp
    ring
  exact_mod_cast congrArg Complex.ofReal this

end SeamCharts

open SeamCharts in
/-- A conformal image of a compact boundary arc of a Hölder conformal map of the upper half plane
is covered by finitely many charts with finite shadow sums. -/
theorem charts_of_holder_arc {f G : ℂ → ℂ} {W A : Set ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H)
    (hH : ∀ N : ℝ, 0 < N → IsHolderOn f (Icc (-N) N ×ℂ Icc 0 N))
    (hW : IsOpen W) (hG : DifferentiableOn ℂ G W) (hGi : InjOn G W)
    (hA : IsCompact A) (hAW : A ⊆ W) (hcov : A ⊆ f '' (((↑) : ℝ → ℂ) '' Icc (-M) M))
    (hdis : Disjoint A (f '' H)) :
    IsCompact (G '' A) ∧ ∃ (N : ℕ) (R : ℝ) (F : Fin N → ℂ → ℂ), (∀ i, IsChart (G '' A) R (F i)) ∧
      (∀ i, shadowSum R (F i) < ⊤) ∧ G '' A ⊆ ⋃ i, F i '' (((↑) : ℝ → ℂ) '' Icc (-R) R) := by
  have hKc : IsCompact (G '' A) := hA.image_of_continuousOn (hG.continuousOn.mono hAW)
  refine ⟨hKc, ?_⟩
  -- the box of `f`
  set N₀ : ℝ := |M| + 2 with hN₀
  have hN₀0 : 0 < N₀ := by positivity
  set B : Set ℂ := Icc (-N₀) N₀ ×ℂ Icc 0 N₀ with hB
  obtain ⟨α, C, hα, hC⟩ := hH N₀ hN₀0
  have hfc : ContinuousOn f B := by
    intro z hz
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun w => C * ‖w - z‖ ^ α)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact hC w hw z hz
    · have : Tendsto (fun w : ℂ => C * ‖w - z‖ ^ α) (𝓝 z) (𝓝 (C * ‖z - z‖ ^ α)) :=
        (tendsto_const_nhds.mul (((continuous_id.sub continuous_const).norm.tendsto z).rpow_const
          (Or.inr hα.le)))
      rw [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  -- the preimages of `A`
  have hreal : ∀ t : ℝ, |t| ≤ |M| + 1 → (t : ℂ) ∈ B := by
    intro t ht
    have := abs_le.1 ht
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hN₀] <;> linarith [abs_nonneg M]
  have hIM : ∀ t ∈ Icc (-M) M, |t| ≤ |M| := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1, le_abs_self M], ht.2.trans (le_abs_self M)⟩
  set X : Set ℝ := Icc (-M) M ∩ (fun t : ℝ => f (t : ℂ)) ⁻¹' A with hX
  have hfr : ContinuousOn (fun t : ℝ => f (t : ℂ)) (Icc (-M) M) :=
    hfc.comp Complex.continuous_ofReal.continuousOn fun t ht =>
      hreal t ((hIM t ht).trans (by linarith))
  have hXc : IsCompact X :=
    isCompact_Icc.of_isClosed_subset (hfr.preimage_isClosed_of_isClosed isClosed_Icc hA.isClosed)
      inter_subset_left
  -- one radius for each point
  have hloc : ∀ x : X, ∃ δ ρ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ρ ∧ closedBall (f ((x : ℝ) : ℂ)) ρ ⊆ W ∧
      ∀ y ∈ B, ‖y - ((x : ℝ) : ℂ)‖ ≤ δ → f y ∈ closedBall (f ((x : ℝ) : ℂ)) ρ := by
    intro x
    have hxA : f ((x : ℝ) : ℂ) ∈ A := x.2.2
    have hxB : ((x : ℝ) : ℂ) ∈ B := hreal _ ((hIM _ x.2.1).trans (by linarith))
    obtain ⟨ρ, hρ, hρW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds (hAW hxA))
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1 (hfc _ hxB) ρ hρ
    refine ⟨min (δ / 2) 1, ρ, lt_min (by linarith) one_pos, min_le_right _ _, hρ, hρW,
      fun y hy hyx => ?_⟩
    have : dist y ((x : ℝ) : ℂ) < δ := by
      rw [dist_eq_norm]
      exact hyx.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    exact mem_closedBall.2 (hδf hy this).le
  choose δ ρ hδ hδ1 hρ hρW hδf using hloc
  obtain ⟨s, hs⟩ := hXc.elim_finite_subcover (fun x : X => ball (x : ℝ) (δ x / 16))
    (fun _ => isOpen_ball) fun t ht =>
      mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (by have := hδ ⟨t, ht⟩; positivity)⟩
  -- the charts
  set F₀ : X → ℂ → ℂ := fun x z => G (f (((x : ℝ) : ℂ) + (δ x : ℂ) * J z)) with hF₀
  have harg : ∀ x : X, ∀ z ∈ box, ((x : ℝ) : ℂ) + (δ x : ℂ) * J z ∈ B ∧
      ‖((x : ℝ) : ℂ) + (δ x : ℂ) * J z - ((x : ℝ) : ℂ)‖ ≤ δ x := by
    intro x z hz
    have h1 : ‖(δ x : ℂ) * J z‖ ≤ δ x := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hδ x).le]
      exact mul_le_of_le_one_right (hδ x).le (norm_J_le_one z)
    refine ⟨?_, by rwa [add_sub_cancel_left]⟩
    have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans (h1.trans (hδ1 x)))
    have h3 := abs_le.1 ((Complex.abs_im_le_norm _).trans (h1.trans (hδ1 x)))
    have h4 := abs_le.1 (hIM _ x.2.1)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [add_re, ofReal_re]; linarith [h2.1]
    · rw [add_re, ofReal_re]; linarith [h2.2]
    · rw [add_im, ofReal_im, zero_add, im_ofReal_mul]
      exact mul_nonneg (hδ x).le (im_J_nonneg hz)
    · rw [add_im, ofReal_im, zero_add]; linarith [h3.2, abs_nonneg M]
  have hHm : ∀ x : X, MapsTo (fun z => ((x : ℝ) : ℂ) + (δ x : ℂ) * J z) H H := by
    intro x z hz
    have : 0 < (((x : ℝ) : ℂ) + (δ x : ℂ) * J z).im := by
      rw [add_im, ofReal_im, zero_add, im_ofReal_mul]
      exact mul_pos (hδ x) (J_im_pos hz)
    exact this
  have hHW : ∀ x : X, ∀ z ∈ H, f (((x : ℝ) : ℂ) + (δ x : ℂ) * J z) ∈ W := by
    intro x z hz
    have hz' : (0 : ℝ) < z.im := hz
    have h1 : ‖(δ x : ℂ) * J z‖ ≤ δ x := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hδ x).le]
      exact mul_le_of_le_one_right (hδ x).le (norm_J_le_one z)
    have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans (h1.trans (hδ1 x)))
    have h3 := abs_le.1 ((Complex.abs_im_le_norm _).trans (h1.trans (hδ1 x)))
    have h4 := abs_le.1 (hIM _ x.2.1)
    have hmem : ((x : ℝ) : ℂ) + (δ x : ℂ) * J z ∈ B := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [add_re, ofReal_re]; linarith [h2.1]
      · rw [add_re, ofReal_re]; linarith [h2.2]
      · exact le_of_lt (hHm x hz)
      · rw [add_im, ofReal_im, zero_add]; linarith [h3.2, abs_nonneg M]
    exact hρW x (hδf x _ hmem (by rwa [add_sub_cancel_left]))
  have hchart : ∀ x : X, IsChart (G '' A) (1 / 16) (F₀ x) ∧ shadowSum (1 / 16) (F₀ x) < ⊤ := by
    intro x
    set c : ℂ := f ((x : ℝ) : ℂ) with hc
    -- `G` is Lipschitz on the closed disc
    have hGd : ∀ w ∈ closedBall c (ρ x), DifferentiableAt ℂ G w := fun w hw =>
      hG.differentiableAt (hW.mem_nhds (hρW x hw))
    have hGc : ContinuousOn (deriv G) W := (hG.analyticOnNhd hW).deriv.continuousOn
    obtain ⟨L, hL⟩ := (isCompact_closedBall c (ρ x)).exists_bound_of_continuousOn
      (hGc.mono (hρW x))
    have hGl : ∀ a ∈ closedBall c (ρ x), ∀ b ∈ closedBall c (ρ x), ‖G a - G b‖ ≤ L * ‖a - b‖ :=
      fun a ha b hb => (convex_closedBall c (ρ x)).norm_image_sub_le_of_norm_deriv_le hGd hL hb ha
    have hL0 : 0 ≤ L :=
      le_trans (norm_nonneg _) (hL c (mem_closedBall_self (hρ x).le))
    have hbox : box = Icc (-2 * (1 / 16 : ℝ)) (2 * (1 / 16)) ×ℂ Icc 0 (4 * (1 / 16)) := rfl
    have hC' : ∀ a ∈ B, ∀ b ∈ B, ‖f a - f b‖ ≤ max C 0 * ‖a - b‖ ^ α := fun a ha b hb =>
      (hC a ha b hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
    have hhol : IsHolderOn (F₀ x) box := by
      refine ⟨α, L * (max C 0 * (δ x * 6) ^ α), hα, fun z hz w hw => ?_⟩
      have hz1 := harg x z hz
      have hw1 := harg x w hw
      have hz2 := hρ x
      refine (hGl _ (hδf x _ hz1.1 hz1.2) _ (hδf x _ hw1.1 hw1.2)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hC' _ hz1.1 _ hw1.1).trans ?_) hL0
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
      have h6 : (0 : ℝ) ≤ δ x * 6 := by have := hδ x; positivity
      rw [← Real.mul_rpow h6 (norm_nonneg _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα.le
      rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hδ x).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lip_J hz hw) (hδ x).le
    have hJc : ContinuousOn J box := by
      refine LipschitzOnWith.continuousOn (K := 6) ?_
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact_mod_cast lip_J ha hb
    have hcont : ContinuousOn (F₀ x) box := by
      have h1 : ContinuousOn (fun z => ((x : ℝ) : ℂ) + (δ x : ℂ) * J z) box :=
        continuousOn_const.add (continuousOn_const.mul hJc)
      have h2 : ContinuousOn (fun z => f (((x : ℝ) : ℂ) + (δ x : ℂ) * J z)) box :=
        hfc.comp h1 fun z hz => (harg x z hz).1
      refine (hG.continuousOn.comp h2 fun z hz => ?_)
      exact hρW x (hδf x _ (harg x z hz).1 (harg x z hz).2)
    have hinner : DifferentiableOn ℂ (fun z => f (((x : ℝ) : ℂ) + (δ x : ℂ) * J z)) H :=
      hf.comp ((differentiableOn_const _).add (differentiableOn_J.const_mul _)) (hHm x)
    have hch : IsChart (G '' A) (1 / 16) (F₀ x) := by
      refine ⟨by norm_num, hcont, hG.comp hinner (hHW x), ?_, ?_⟩
      · intro a ha b hb hab
        have h1 := hGi (hHW x a ha) (hHW x b hb) hab
        have h2 := hfi (hHm x ha) (hHm x hb) h1
        have h3 : (δ x : ℂ) ≠ 0 := by exact_mod_cast (hδ x).ne'
        exact injOn_J ha hb (mul_left_cancel₀ h3 (add_left_cancel h2))
      · rintro z hz ⟨a, ha, hab⟩
        have h1 := hGi (hAW ha) (hHW x z hz) hab
        exact Set.disjoint_left.1 hdis ha (h1 ▸ mem_image_of_mem f (hHm x hz))
    exact ⟨hch, shadowSum_lt_top_of_layerDecay hch (layerDecay_of_holder hch hhol)⟩
  -- assembly
  let e := s.equivFin
  refine ⟨s.card, 1 / 16, fun i => F₀ (e.symm i).1, fun i => (hchart _).1,
    fun i => (hchart _).2, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hta⟩ := hcov ha
  have htX : t ∈ X := ⟨ht, show f (t : ℂ) ∈ A by rw [hta]; exact ha⟩
  obtain ⟨x, hxs, hx⟩ := mem_iUnion₂.1 (hs htX)
  refine mem_iUnion.2 ⟨e ⟨x, hxs⟩, ?_⟩
  set u : ℝ := (t - (x : ℝ)) / δ x with hu
  have hu1 : |u| < 1 / 16 := by
    rw [hu, abs_div, abs_of_pos (hδ x), div_lt_iff₀ (hδ x)]
    rw [mem_ball, Real.dist_eq] at hx
    linarith
  refine ⟨((u / (1 + u ^ 2) : ℝ) : ℂ), ⟨u / (1 + u ^ 2), ?_, rfl⟩, ?_⟩
  · have h1 : |u / (1 + u ^ 2)| ≤ |u| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2)]
      exact div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg u])
    exact abs_le.1 (h1.trans hu1.le)
  · have h2 : ((x : ℝ) : ℂ) + (δ x : ℂ) * (u : ℂ) = (t : ℂ) := by
      have h3 : (δ x : ℝ) * u = t - (x : ℝ) := by
        rw [hu, mul_div_cancel₀ _ (hδ x).ne']
      have h4 : (x : ℝ) + δ x * u = t := by linarith
      exact_mod_cast h4
    simp only [Equiv.symm_apply_apply, hF₀]
    rw [J_real (hu1.trans (by norm_num)), h2, hta]

end IGBlueprint
