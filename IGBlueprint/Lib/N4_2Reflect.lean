import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Helpers for node 4.2: boundary regularity at a real end.

* `reflection`: Schwarz reflection across a real segment (continuity, then Morera's theorem
  `isConservativeOn_and_continuousOn_iff_isDifferentiableOn` on rectangles split at the axis);
* `deriv_pos_of_upper`: a holomorphic map on a disk centered on `ℝ`, real and strictly increasing
  on the real diameter and sending the upper half disk into the upper half plane, has a positive
  real derivative at the center;
* `dd`, `continuousOn_dd`: the divided difference, with the derivative on the diagonal, of a
  holomorphic function on an open set is jointly continuous. -/

set_option autoImplicit false
noncomputable section

open Set Complex Metric Filter Topology
open scoped ComplexConjugate Interval Real

namespace IGBlueprint.Lib.N4_2

/-- Oriented boundary integral of a rectangle (as in the Cauchy rectangle theorem). -/
def bdry (g : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, g (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, g (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, g (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, g (z.re + y * I))

lemma bdry_split (g : ℂ → ℂ) (z w : ℂ) (hc : ContinuousOn g (Rectangle z w))
    (h0 : (0 : ℝ) ∈ [[z.im, w.im]]) :
    bdry g z w = bdry g z (w.re : ℂ) + bdry g (z.re : ℂ) w := by
  have hv : ∀ a : ℝ, a ∈ [[z.re, w.re]] → ∀ b c : ℝ, b ∈ [[z.im, w.im]] → c ∈ [[z.im, w.im]] →
      IntervalIntegrable (fun y : ℝ => g (a + y * I)) MeasureTheory.volume b c := by
    intro a ha b c hb hc'
    apply ContinuousOn.intervalIntegrable
    refine hc.comp (Continuous.continuousOn (by fun_prop)) ?_
    intro y hy
    have hy' : y ∈ [[z.im, w.im]] := uIcc_subset_uIcc hb hc' hy
    show _ ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    exact ⟨ha, hy'⟩
  simp only [bdry, ofReal_re, ofReal_im]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hv w.re right_mem_uIcc z.im 0 left_mem_uIcc h0) (hv w.re right_mem_uIcc 0 w.im h0 right_mem_uIcc),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hv z.re left_mem_uIcc z.im 0 left_mem_uIcc h0) (hv z.re left_mem_uIcc 0 w.im h0 right_mem_uIcc)]
  simp only [smul_add]
  ring

/-- Schwarz reflection across the real diameter of a disk centered on `ℝ`. -/
lemma reflection (f : ℂ → ℂ) (x δ : ℝ)
    (hc : ContinuousOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball (x : ℂ) δ ∩ {z | 0 < z.im}))
    (hr : ∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (f z).im = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (x : ℂ) δ) ∧
      ∀ z ∈ ball (x : ℂ) δ, 0 ≤ z.im → g z = f z := by
  let g : ℂ → ℂ := fun z => if 0 ≤ z.im then f z else conj (f (conj z))
  have hconjB : ∀ z ∈ ball (x : ℂ) δ, conj z ∈ ball (x : ℂ) δ := by
    intro z hz
    rw [mem_ball, ← conj_ofReal x, dist_conj_conj]
    exact hz
  have hg_up : ∀ z, 0 ≤ z.im → g z = f z := fun z h => if_pos h
  have hg_low : ∀ z ∈ ball (x : ℂ) δ, z.im ≤ 0 → g z = conj (f (conj z)) := by
    intro z hz h
    by_cases h0 : 0 ≤ z.im
    · have hz0 : z.im = 0 := le_antisymm h h0
      have hzc : conj z = z := conj_eq_iff_im.2 hz0
      rw [hg_up z h0, hzc]
      exact (conj_eq_iff_im.2 (hr z hz hz0)).symm
    · exact if_neg h0
  have closedU : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im
  have closedL : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le continuous_im continuous_const
  have hcU : ContinuousOn g (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) :=
    hc.congr fun z hz => hg_up z hz.2
  have hcL : ContinuousOn g (ball (x : ℂ) δ ∩ {z | z.im ≤ 0}) := by
    have h1 : ContinuousOn (fun z => conj (f (conj z))) (ball (x : ℂ) δ ∩ {z | z.im ≤ 0}) := by
      refine continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn ?_)
      intro z hz
      refine ⟨hconjB z hz.1, ?_⟩
      show 0 ≤ (conj z).im
      rw [conj_im]
      exact neg_nonneg.2 hz.2
    exact h1.congr fun z hz => hg_low z hz.1 hz.2
  have hcont : ContinuousOn g (ball (x : ℂ) δ) := by
    intro z hz
    have hsplit : ball (x : ℂ) δ =
        (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) ∪ (ball (x : ℂ) δ ∩ {z | z.im ≤ 0}) := by
      ext u
      constructor
      · intro hu
        by_cases h : 0 ≤ u.im
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, (not_le.1 h).le⟩
      · rintro (h | h) <;> exact h.1
    rw [hsplit]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : 0 ≤ z.im
      · exact hcU z ⟨hz, h⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          h (closedU.closure_subset ((closure_mono inter_subset_right) hcl))
    · by_cases h : z.im ≤ 0
      · exact hcL z ⟨hz, h⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          h (closedL.closure_subset ((closure_mono inter_subset_right) hcl))
  have hopenU : IsOpen (ball (x : ℂ) δ ∩ {z : ℂ | 0 < z.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hopenL : IsOpen (ball (x : ℂ) δ ∩ {z : ℂ | z.im < 0}) :=
    isOpen_ball.inter (isOpen_lt continuous_im continuous_const)
  have hdU : DifferentiableOn ℂ g (ball (x : ℂ) δ ∩ {z | 0 < z.im}) :=
    hd.congr fun z hz => hg_up z hz.2.le
  have hdL : DifferentiableOn ℂ g (ball (x : ℂ) δ ∩ {z | z.im < 0}) := by
    intro z hz
    have hfz : DifferentiableAt ℂ f (conj z) := by
      refine hd.differentiableAt (hopenU.mem_nhds ⟨hconjB z hz.1, ?_⟩)
      show 0 < (conj z).im
      rw [conj_im]
      exact neg_pos.2 hz.2
    have h1 : DifferentiableAt ℂ (conj ∘ f ∘ conj) z := differentiableAt_conj_conj_iff.2 hfz
    have h2 : g =ᶠ[𝓝 z] (conj ∘ f ∘ conj) := by
      filter_upwards [hopenL.mem_nhds hz] with u hu using hg_low u hu.1 hu.2.le
    exact (h1.congr_of_eventuallyEq h2).differentiableWithinAt
  have hsub : ∀ z w : ℂ, Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)
      ⊆ Rectangle z w := fun z w u hu => ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
  have hU : ∀ z w : ℂ, Rectangle z w ⊆ ball (x : ℂ) δ → 0 ≤ z.im → 0 ≤ w.im → bdry g z w = 0 := by
    intro z w hR hz hw
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g z w
      (hcont.mono hR) (hdU.mono fun u hu => ⟨hR (hsub z w hu), ?_⟩)
    exact lt_of_le_of_lt (le_min hz hw) hu.2.1
  have hL : ∀ z w : ℂ, Rectangle z w ⊆ ball (x : ℂ) δ → z.im ≤ 0 → w.im ≤ 0 → bdry g z w = 0 := by
    intro z w hR hz hw
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g z w
      (hcont.mono hR) (hdL.mono fun u hu => ⟨hR (hsub z w hu), ?_⟩)
    exact lt_of_lt_of_le hu.2.2 (max_le hz hw)
  have hR1 : ∀ z w : ℂ, (0 : ℝ) ∈ [[z.im, w.im]] → Rectangle z (w.re : ℂ) ⊆ Rectangle z w := by
    intro z w h0 u hu
    rw [Rectangle, mem_reProdIm] at hu ⊢
    rw [ofReal_re, ofReal_im] at hu
    exact ⟨hu.1, uIcc_subset_uIcc left_mem_uIcc h0 hu.2⟩
  have hR2 : ∀ z w : ℂ, (0 : ℝ) ∈ [[z.im, w.im]] → Rectangle (z.re : ℂ) w ⊆ Rectangle z w := by
    intro z w h0 u hu
    rw [Rectangle, mem_reProdIm] at hu ⊢
    rw [ofReal_re, ofReal_im] at hu
    exact ⟨hu.1, uIcc_subset_uIcc h0 right_mem_uIcc hu.2⟩
  have hcons : IsConservativeOn g (ball (x : ℂ) δ) := by
    intro z w hzw
    rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
    change bdry g z w = 0
    have h00 : (0 : ℝ) ≤ ((w.re : ℂ)).im := by simp
    have h00' : ((w.re : ℂ)).im ≤ 0 := by simp
    have h01 : (0 : ℝ) ≤ ((z.re : ℂ)).im := by simp
    have h01' : ((z.re : ℂ)).im ≤ 0 := by simp
    rcases le_total 0 z.im with hz | hz <;> rcases le_total 0 w.im with hw | hw
    · exact hU z w hzw hz hw
    · have h0 : (0 : ℝ) ∈ [[z.im, w.im]] := mem_uIcc.2 (Or.inr ⟨hw, hz⟩)
      rw [bdry_split g z w (hcont.mono hzw) h0, hU z _ ((hR1 z w h0).trans hzw) hz h00,
        hL _ w ((hR2 z w h0).trans hzw) h01' hw, add_zero]
    · have h0 : (0 : ℝ) ∈ [[z.im, w.im]] := mem_uIcc.2 (Or.inl ⟨hz, hw⟩)
      rw [bdry_split g z w (hcont.mono hzw) h0, hL z _ ((hR1 z w h0).trans hzw) hz h00',
        hU _ w ((hR2 z w h0).trans hzw) h01 hw, add_zero]
    · exact hL z w hzw hz hw
  exact ⟨g, (isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).1
    ⟨hcons, hcont⟩, fun z _ hz => hg_up z hz⟩

/-- Divided difference, with the derivative on the diagonal. -/
def dd (g : ℂ → ℂ) (z w : ℂ) : ℂ := if z = w then deriv g w else (g z - g w) / (z - w)

lemma continuousOn_dd {g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hg : DifferentiableOn ℂ g V) :
    ContinuousOn (fun p : ℂ × ℂ => dd g p.1 p.2) (V ×ˢ V) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  apply ContinuousAt.continuousWithinAt
  by_cases hzw : z = w
  · subst hzw
    have ha : AnalyticAt ℂ g z := hg.analyticAt (hV.mem_nhds hz)
    have hs : HasStrictDerivAt g (deriv g z) z :=
      (ha.contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero
    have h1 := hasDerivAtFilter_iff_tendsto.1 hs
    have h2 : Tendsto (fun p : ℂ × ℂ => ‖deriv g p.2 - deriv g z‖) (𝓝 (z, z)) (𝓝 0) := by
      have hc : ContinuousAt (deriv g) z := ha.deriv.continuousAt
      have h3 : Tendsto (fun p : ℂ × ℂ => deriv g p.2) (𝓝 (z, z)) (𝓝 (deriv g z)) :=
        hc.tendsto.comp continuousAt_snd
      exact tendsto_iff_norm_sub_tendsto_zero.1 h3
    show Tendsto (fun p : ℂ × ℂ => dd g p.1 p.2) (𝓝 (z, z)) (𝓝 (dd g z z))
    have hzz : dd g z z = deriv g z := if_pos rfl
    rw [hzz, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) (by simpa using h2.add h1)
    show ‖dd g p.1 p.2 - deriv g z‖ ≤ ‖deriv g p.2 - deriv g z‖ +
      ‖p.1 - p.2‖⁻¹ * ‖g p.1 - g p.2 - (p.1 - p.2) • deriv g z‖
    by_cases hp : p.1 = p.2
    · have : dd g p.1 p.2 = deriv g p.2 := if_pos hp
      rw [this]
      exact le_add_of_nonneg_right (by positivity)
    · have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
      have : dd g p.1 p.2 - deriv g z = (g p.1 - g p.2 - (p.1 - p.2) • deriv g z) / (p.1 - p.2) := by
        rw [dd, if_neg hp, smul_eq_mul]
        field_simp
      rw [this, norm_div, div_eq_inv_mul]
      exact le_add_of_nonneg_left (norm_nonneg _)
  · have hev : (fun p : ℂ × ℂ => dd g p.1 p.2) =ᶠ[𝓝 (z, w)]
        fun p => (g p.1 - g p.2) / (p.1 - p.2) := by
      have : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
      filter_upwards [this.mem_nhds hzw] with p hp using if_neg hp
    refine ContinuousAt.congr ?_ hev.symm
    have hgz : ContinuousAt g z := (hg.differentiableAt (hV.mem_nhds hz)).continuousAt
    have hgw : ContinuousAt g w := (hg.differentiableAt (hV.mem_nhds hw)).continuousAt
    exact ((hgz.comp continuousAt_fst).sub (hgw.comp continuousAt_snd)).div
      (continuousAt_fst.sub continuousAt_snd) (sub_ne_zero.2 hzw)

/-- At the center of a disk on `ℝ`, a holomorphic map that is real and strictly increasing on the
real diameter and maps the upper half disk into the upper half plane has positive real derivative. -/
lemma deriv_pos_of_upper (g : ℂ → ℂ) (x δ : ℝ) (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ g (ball (x : ℂ) δ))
    (hup : ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → 0 < (g z).im)
    (hre : ∀ t : ℝ, t ∈ Ioo (x - δ) (x + δ) → (g t).im = 0)
    (hmono : StrictMonoOn (fun t : ℝ => (g t).re) (Ioo (x - δ) (x + δ))) :
    (deriv g x).im = 0 ∧ 0 < (deriv g x).re := by
  have hxB : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have ha : AnalyticAt ℂ g x := hg.analyticAt (isOpen_ball.mem_nhds hxB)
  set φ : ℂ → ℂ := fun z => g z - g x with hφdef
  have hφ : AnalyticAt ℂ φ x := ha.sub analyticAt_const
  have hdφ : deriv φ x = deriv g x := deriv_sub_const _
  have hxI : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have hIoo : Ioo (x - δ) (x + δ) ∈ 𝓝 x := Ioo_mem_nhds hxI.1 hxI.2
  have hofReal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 x) (𝓝 (x : ℂ)) :=
    continuous_ofReal.tendsto x
  have hright : ∀ᶠ t : ℝ in 𝓝[>] x, t ∈ Ioo (x - δ) (x + δ) ∧ x < t :=
    Filter.Eventually.and (nhdsWithin_le_nhds hIoo) self_mem_nhdsWithin
  have hne : ¬ ∀ᶠ z in 𝓝 (x : ℂ), φ z = 0 := by
    intro h
    have h' : ∀ᶠ t : ℝ in 𝓝[>] x, φ (t : ℂ) = 0 := nhdsWithin_le_nhds (hofReal.eventually h)
    obtain ⟨t, ht0, ht1, ht2⟩ := (h'.and hright).exists
    have hm : (g x).re < (g t).re := hmono hxI ht1 ht2
    simp only [hφdef, sub_eq_zero] at ht0
    rw [ht0] at hm
    exact lt_irrefl _ hm
  obtain ⟨n, h, hh, hh0, heq⟩ := hφ.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  have heqR : ∀ᶠ t : ℝ in 𝓝 x, φ (t : ℂ) = ((t : ℂ) - x) ^ n • h t := hofReal.eventually heq
  have hφreal : ∀ᶠ t : ℝ in 𝓝 x, (φ (t : ℂ)).im = 0 := by
    filter_upwards [hIoo] with t ht
    simp [hφdef, hre t ht, hre x hxI]
  have hhreal : ∀ᶠ t : ℝ in 𝓝[≠] x, (h t).im = 0 := by
    filter_upwards [nhdsWithin_le_nhds heqR, nhdsWithin_le_nhds hφreal, self_mem_nhdsWithin]
      with t h1 h2 h3
    rw [h1, smul_eq_mul, ← ofReal_sub, ← ofReal_pow, im_ofReal_mul] at h2
    have : (t - x) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h3)
    exact (mul_eq_zero.1 h2).resolve_left this
  have hcont_h : Tendsto (fun t : ℝ => h t) (𝓝 x) (𝓝 (h x)) :=
    hh.continuousAt.tendsto.comp hofReal
  have hhx_im : (h x).im = 0 := by
    have t1 : Tendsto (fun t : ℝ => (h t).im) (𝓝[≠] x) (𝓝 (h x).im) :=
      ((continuous_im.tendsto _).comp hcont_h).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique t1 (tendsto_const_nhds.congr' (hhreal.mono fun t ht => ht.symm))
  have hc0 : (h x).re ≠ 0 := fun h0 => hh0 (Complex.ext (by simpa using h0) (by simpa using hhx_im))
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h1 : φ x = ((x : ℂ) - x) ^ 0 • h x := heq.self_of_nhds
    rw [pow_zero, one_smul] at h1
    exact hh0 (h1.symm.trans (by simp [hφdef]))
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hn1 : n = 1 := by omega
    subst hn1
    have hc1 : HasDerivAt (fun z : ℂ => z - (x : ℂ)) 1 x := (hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)
    have hD := (hc1.mul hh.differentiableAt.hasDerivAt).congr_of_eventuallyEq (f₁ := φ)
      (heq.mono fun z hz => by rw [hz, pow_one, smul_eq_mul]; rfl)
    have hgx : deriv g x = h x := by rw [← hdφ, hD.deriv]; simp
    rw [hgx]
    refine ⟨hhx_im, ?_⟩
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] x, 0 < (h t).re := by
      filter_upwards [nhdsWithin_le_nhds heqR, hright] with t h1 h2
      have hm : (g x).re < (g t).re := hmono hxI h2.1 h2.2
      rw [pow_one, smul_eq_mul, ← ofReal_sub] at h1
      have e : (φ t).re = (t - x) * (h t).re := by rw [h1, re_ofReal_mul]
      have e2 : (φ t).re = (g t).re - (g x).re := by simp [hφdef]
      have : 0 < (t - x) * (h t).re := by rw [← e, e2]; linarith
      exact pos_of_mul_pos_right this (by linarith [h2.2])
    have hge : 0 ≤ (h x).re :=
      ge_of_tendsto (((continuous_re.tendsto _).comp hcont_h).mono_left nhdsWithin_le_nhds)
        (hpos.mono fun t ht => ht.le)
    exact lt_of_le_of_ne hge (Ne.symm hc0)
  · exfalso
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    set θ : ℝ := π / (2 * n) with hθ
    have hθ0 : 0 < θ := div_pos Real.pi_pos (by linarith)
    have hθ3 : 3 * θ < π := by
      rw [hθ, mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    set e : ℂ := exp (θ * I) with he_def
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have he : e ^ n = I := by
      rw [he_def, ← Complex.exp_nat_mul]
      have : (n : ℂ) * ((θ : ℂ) * I) = (π : ℂ) / 2 * I := by
        rw [hθ]
        push_cast
        field_simp
      rw [this]
      exact exp_pi_div_two_mul_I
    have he3 : (e ^ 3) ^ n = -I := by
      rw [← pow_mul, mul_comm, pow_mul, he, pow_succ, pow_two, I_mul_I]
      ring
    have he_im : 0 < e.im := by
      rw [he_def, exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    have he3_im : 0 < (e ^ 3).im := by
      rw [he_def, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (θ * I) = ((3 * θ : ℝ) : ℂ) * I by
        push_cast; ring, exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ3
    obtain ⟨d, hdim, s, hs, hdn⟩ : ∃ d : ℂ, 0 < d.im ∧ ∃ s : ℝ, s * (h x).re < 0 ∧
        ∀ w : ℂ, (d ^ n * w).im = s * w.re := by
      rcases lt_or_gt_of_ne hc0 with hneg | hpos
      · exact ⟨e, he_im, 1, by linarith, fun w => by rw [he]; simp⟩
      · exact ⟨e ^ 3, he3_im, -1, by linarith, fun w => by rw [he3]; simp⟩
    have hw : Tendsto (fun r : ℝ => (x : ℂ) + r * d) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have hc : Continuous (fun r : ℝ => (x : ℂ) + r * d) := by fun_prop
      have h0 := hc.tendsto 0
      simp only [ofReal_zero, zero_mul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hhw : Tendsto (fun r : ℝ => s * (h ((x : ℂ) + r * d)).re) (𝓝[>] 0) (𝓝 (s * (h x).re)) :=
      ((continuous_re.tendsto _).comp (hh.continuousAt.tendsto.comp hw)).const_mul s
    have hsign : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), s * (h ((x : ℂ) + r * d)).re < 0 :=
      hhw.eventually (gt_mem_nhds hs)
    have hball : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (x : ℂ) + r * d ∈ ball (x : ℂ) δ :=
      hw.eventually (isOpen_ball.mem_nhds hxB)
    have heqw : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), φ ((x : ℂ) + r * d) =
        ((x : ℂ) + r * d - x) ^ n • h ((x : ℂ) + r * d) := hw.eventually heq
    obtain ⟨r, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hsign.and hball).and heqw).and self_mem_nhdsWithin).exists
    have hr : 0 < r := h4
    have him : 0 < ((x : ℂ) + r * d).im := by simpa using mul_pos hr hdim
    have hgpos := hup _ h2 him
    have e1 : (φ ((x : ℂ) + r * d)).im = (g ((x : ℂ) + r * d)).im := by
      simp [hφdef, hre x hxI]
    have e2 : (φ ((x : ℂ) + r * d)).im = r ^ n * (s * (h ((x : ℂ) + r * d)).re) := by
      rw [h3, add_sub_cancel_left, smul_eq_mul, mul_pow, mul_assoc, ← ofReal_pow, im_ofReal_mul,
        hdn]
    have : r ^ n * (s * (h ((x : ℂ) + r * d)).re) < 0 := mul_neg_of_pos_of_neg (pow_pos hr n) h1
    linarith

end IGBlueprint.Lib.N4_2
