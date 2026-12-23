import IGBlueprint.Lib.N79_1PosLanGeo
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Step 1a of 79.1, `LandStep`: the direction of the chart along the real line

The argument of the derivative tends to `-π/2` at 0, so near 0 the real line runs down the inner edge (`im_anti`). The height over the
middle line vanishes at 0 and at the pole only, so its sign does not change: `Cht.right`, `Cht.left`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem)
open IGBlueprint.Lib.N79_1Cross (continuous_pt pt_injective value_pt pt_ne)
open IGBlueprint.Lib.N7_3Fin (realPt_not_half realPt_mem realPt_inj)

local notation "band" => N79_1Pos.band

/-- A derivative with argument near `-π/2` points down. -/
theorem im_neg {g : ℂ → ℂ} {a : ℝ} {z : ℂ} (h : ArgOf a (deriv g z)) (ha : a ∈ Ioo (-π) 0) : (deriv g z).im < 0 := by
  obtain ⟨h0, h1⟩ := h
  have h2 : (deriv g z).im = ‖deriv g z‖ * Real.sin a := by
    conv_lhs => rw [h1]
    unfold cis
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [h2]
  exact mul_neg_of_pos_of_neg (norm_pos_iff.2 h0) (Real.sin_neg_of_neg_of_neg_pi_lt ha.2 ha.1)

/-- Horizontal steps in the half-plane near 0 lower the imaginary part. -/
theorem im_anti {g : ℂ → ℂ} {a : ℂ → ℝ} {r : ℝ} (hg : DifferentiableOn ℂ g H) (ha : ∀ z ∈ H ∩ ball 0 r, ArgOf (a z) (deriv g z))
    (hr : ∀ z ∈ H ∩ ball 0 r, a z ∈ Ioo (-π) 0) {s t u : ℝ} (hs : 0 < s) (htu : t ≤ u) (ht : -(r / 2) < t) (hu : u < r / 2) (hsr : s < r / 2) :
    (g (u + s * Complex.I)).im ≤ (g (t + s * Complex.I)).im := by
  have hmem : ∀ x ∈ Icc t u, (x : ℂ) + s * Complex.I ∈ H ∩ ball 0 r := fun x hx => by
    refine ⟨show 0 < ((x : ℂ) + s * Complex.I).im by simpa using hs, ?_⟩
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |x| < r / 2 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : |s| < r / 2 := by rw [abs_of_pos hs]; exact hsr
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
      add_zero, Complex.add_im, Complex.mul_im, zero_add]
    linarith
  have hd : ∀ x ∈ Icc t u, HasDerivAt (fun x : ℝ => (g (x + s * Complex.I)).im) (deriv g (x + s * Complex.I)).im x := fun x hx => by
    have h1 := (hg.differentiableAt (isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds (hmem x hx).1)).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) + s * Complex.I) 1 x := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
    have h3 := h1.comp_of_eq x h2 rfl
    rw [mul_one] at h3
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h3
  have hanti : AntitoneOn (fun x : ℝ => (g (x + s * Complex.I)).im) (Icc t u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact (im_neg (ha _ (hmem x hx')) (hr _ (hmem x hx'))).le
  exact hanti ⟨le_rfl, htu⟩ ⟨htu, le_rfl⟩ htu

namespace Cht

variable {I : AnnularCut} {m : Bool → ℝ} {j : Bool} {δ : ℝ} {f : SphereMap} (h : Cht I m j δ f)
include h

theorem diff : DifferentiableOn ℂ (localCoord f) H := fun z hz => by
  refine (h.chart.1.1.2.2.2.2 z (mem_half.2 hz) ?_).differentiableWithinAt
  obtain ⟨w, -, e⟩ := h.maps (subset_closure (mem_half.2 hz))
  rw [e]; exact pt_ne w

/-- Vertical limits at the real line. -/
theorem lim (x : ℝ) : Tendsto (fun s : ℝ => (localCoord f (x + s * Complex.I)).im) (𝓝[>] 0) (𝓝 (value (f (realPt x))).im) := by
  obtain ⟨w, -, e⟩ := h.maps (realPt_mem x)
  have h1 : Tendsto (fun s : ℝ => pt ((x : ℂ) + s * Complex.I)) (𝓝[>] 0) (𝓝[closure half] (realPt x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun s : ℝ => pt ((x : ℂ) + s * Complex.I) := continuous_pt.comp (by fun_prop)
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have e : pt ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = realPt x := by simp [realPt]
      rwa [e] at h3
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact subset_closure (mem_half.2 (by simpa using hs))
  have h4 := (h.chart.1.2 _ (realPt_mem x)).tendsto.comp h1
  exact (Complex.continuous_im.continuousAt.tendsto.comp ((N4_5.continuousAt_value (by rw [e]; exact pt_ne w)).tendsto.comp h4))

/-- Points near 0 go to the inner edge near the mark. -/
theorem near_zero : ∀ᶠ x : ℝ in 𝓝 0, (value (f (realPt x))).re = 0 := by
  have hI := h.mod
  have h2 : Continuous realPt := continuous_pt.comp Complex.continuous_ofReal
  have h1 : Tendsto (fun x : ℝ => f (realPt x)) (𝓝 0) (𝓝 (pt (mark I j * Complex.I))) := by
    have h3 := (h.chart.1.2 _ (realPt_mem 0)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h2.tendsto 0, .of_forall fun y => realPt_mem y⟩)
    rw [N7_3Fin.realPt_zero, h.chart.2.1] at h3
    exact h3
  set O : Set ℂ := {w | w.re < I.modulus} ∩ {w | |hg I m j w| < δ * I.modulus} with hO
  have hOo : IsOpen O := (isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt hg_cont.abs continuous_const)
  have hmO : pt (mark I j * Complex.I) ∈ pt '' O := ⟨_, ⟨by simpa using hI, by simpa [hg] using h.width⟩, rfl⟩
  filter_upwards [h1.eventually ((OnePoint.isOpenMap_coe _ hOo).mem_nhds hmO)] with x hx
  obtain ⟨w, hw, e, hn⟩ := h.edge x
  obtain ⟨w', hw', e'⟩ := hx
  have := pt_injective (e'.trans e)
  subst this
  rw [e, value_pt]
  by_contra hc
  exact hn ⟨⟨lt_of_le_of_ne hw.1.1 (Ne.symm hc), hw'.1⟩, hw'.2⟩

/-- Near 0 the real line runs down. -/
theorem start_down {a : ℂ → ℝ} (ha : Lift H (localCoord f) a) (h0 : Tendsto a (𝓝[H] 0) (𝓝 (-(π / 2)))) :
    ∃ r > 0, ∀ t u : ℝ, t ≤ u → |t| < r → |u| < r → (value (f (realPt u))).im ≤ (value (f (realPt t))).im := by
  have h1 : ∀ᶠ z in 𝓝[H] 0, a z ∈ Ioo (-π) 0 :=
    h0.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨r / 2, by positivity, fun t u htu ht hu => ?_⟩
  refine le_of_tendsto_of_tendsto (h.lim u) (h.lim t) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 2 by positivity)] with s hs
  exact im_anti h.diff (fun z hz => ha.2 z hz.1) (fun z hz => h2 ⟨hz.2, hz.1⟩) hs.1 htu (abs_lt.1 ht).1 (abs_lt.1 hu).2 hs.2

theorem mark_val : (value (f (realPt 0))).im = mark I j := by
  rw [N7_3Fin.realPt_zero, h.chart.2.1, value_pt]; simp

/-- **To the right of 0 the boundary is below the middle line.** -/
theorem right {a : ℂ → ℝ} (ha : Lift H (localCoord f) a) (h0 : Tendsto a (𝓝[H] 0) (𝓝 (-(π / 2)))) {x : ℝ} (hx : 0 < x) :
    hg I m j (value (f (realPt x))) < 0 := by
  obtain ⟨r, hr, h1⟩ := h.start_down ha h0
  obtain ⟨u, hu, hu0, hur⟩ := ((h.near_zero.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioo_mem_nhdsGT hr)).exists
  have h2 : hg I m j (value (f (realPt u))) < 0 := by
    refine lt_of_le_of_ne ?_ (h.ht_ne hu0.ne')
    have := h1 0 u hu0.le (by simpa using hr) (by rw [abs_of_pos hu0]; exact hur)
    rw [h.mark_val] at this
    unfold hg; rw [hu]; linarith
  by_contra hc
  rcases (not_lt.1 hc).eq_or_lt with h3 | h3
  · exact h.ht_ne hx.ne' h3.symm
  · obtain ⟨y, hy, e⟩ := intermediate_value_uIcc (a := u) (b := x) h.ht_cont.continuousOn
      (show (0 : ℝ) ∈ uIcc _ _ from Icc_subset_uIcc ⟨h2.le, h3.le⟩)
    exact h.ht_ne (lt_of_lt_of_le (lt_min hu0 hx) hy.1).ne' e

/-- **To the left of 0 the boundary is above the middle line.** -/
theorem left {a : ℂ → ℝ} (ha : Lift H (localCoord f) a) (h0 : Tendsto a (𝓝[H] 0) (𝓝 (-(π / 2)))) {x : ℝ} (hx : x < 0) :
    0 < hg I m j (value (f (realPt x))) := by
  obtain ⟨r, hr, h1⟩ := h.start_down ha h0
  obtain ⟨u, hu, hur, hu0⟩ := ((h.near_zero.filter_mono (nhdsWithin_le_nhds (s := Iio 0))).and
    (Ioo_mem_nhdsLT (neg_lt_zero.2 hr))).exists
  have h2 : 0 < hg I m j (value (f (realPt u))) := by
    refine lt_of_le_of_ne ?_ (h.ht_ne hu0.ne).symm
    have := h1 u 0 hu0.le (by rw [abs_of_neg hu0]; linarith) (by simpa using hr)
    rw [h.mark_val] at this
    unfold hg; rw [hu]; linarith
  by_contra hc
  rcases (not_lt.1 hc).eq_or_lt with h3 | h3
  · exact h.ht_ne hx.ne h3
  · obtain ⟨y, hy, e⟩ := intermediate_value_uIcc (a := x) (b := u) h.ht_cont.continuousOn
      (show (0 : ℝ) ∈ uIcc _ _ from Icc_subset_uIcc ⟨h3.le, h2.le⟩)
    exact h.ht_ne (lt_of_le_of_lt hy.2 (max_lt hx hu0)).ne e

end Cht

end IGBlueprint.Lib.N79_1PosLan
