import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S06O4Def
import MoT.S03F1E
import MoT.S03F5E

/-!
# 6.O4, part B: the chart in the coordinate `e^{-z}`, extended by reflection to the unit disk
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

variable {f : ℂ → ℂ} {V p : ℂ}

/-- The upper half of the unit disk. -/
def upB : Set ℂ := {z | 0 < z.im} ∩ Metric.ball 0 1

theorem open_upB : IsOpen upB := (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball

/-- The strip coordinate of a point of the upper half-disk: `-conj log ζ`, so that `ζ̄ = e^{-z}`. -/
def zc (ζ : ℂ) : ℂ := -star (Complex.log ζ)

theorem zc_re (ζ : ℂ) : (zc ζ).re = -Real.log ‖ζ‖ := by simp [zc, Complex.log_re]
theorem zc_im (ζ : ℂ) : (zc ζ).im = Complex.arg ζ := by simp [zc, Complex.log_im]

theorem zc_exp {ζ : ℂ} (h : ζ ≠ 0) : Complex.exp (-zc ζ) = star ζ := by
  have : -zc ζ = (starRingEnd ℂ) (Complex.log ζ) := by simp [zc]
  rw [this, Complex.exp_conj, Complex.exp_log h]; rfl

theorem upB_ne {ζ : ℂ} (h : ζ ∈ upB) : ζ ≠ 0 := by
  rintro rfl; exact lt_irrefl (0 : ℝ) (by simpa using h.1)

theorem zc_mem {ζ : ℂ} (h : ζ ∈ upB) : zc ζ ∈ points Anc6.rightStrip := by
  have h0 := norm_pos_iff.2 (upB_ne h)
  have h1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 h.2
  have h2 : 0 < ζ.im := h.1
  rw [S03F5.points_right]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [zc_im]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h2.le) fun h3 => h2.ne' ((Complex.arg_eq_zero_iff.1 h3.symm).2)
  · rw [zc_im]
    exact lt_of_le_of_ne (Complex.arg_le_pi _) fun h3 => h2.ne' ((Complex.arg_eq_pi_iff.1 h3).2)
  · rw [zc_re]; have := Real.log_neg h0 h1; linarith

theorem right_sub : points Anc6.rightStrip ⊆ points quantumStrip := S03F5.right_le

/-- `-conj f` in the coordinate `ζ`, with values in the upper half-plane. -/
def up (f : ℂ → ℂ) (ζ : ℂ) : ℂ := -star (f (zc ζ))

theorem up_diff (h : HalfEnd f V p) : DifferentiableOn ℂ (up f) upB := by
  intro ζ hζ
  have h1 : DifferentiableAt ℂ f (zc ζ) :=
    h.conf.diff.differentiableAt (quantumStrip.isOpen.mem_nhds (right_sub (zc_mem hζ)))
  have h2 : DifferentiableAt ℂ (fun z => f (-z)) (star (Complex.log ζ)) := by
    refine DifferentiableAt.comp _ (f := fun z : ℂ => -z) (g := f) ?_ differentiableAt_id.neg
    exact h1
  have h3 := h2.star_star
  have h4 : DifferentiableAt ℂ (star ∘ (fun z => f (-z)) ∘ star) (Complex.log ζ) := by
    simpa using h3
  have h5 : DifferentiableAt ℂ Complex.log ζ := Complex.differentiableAt_log (Or.inr hζ.1.ne')
  exact (h4.comp ζ h5).neg.differentiableWithinAt

theorem up_pos (h : HalfEnd f V p) {ζ : ℂ} (hζ : ζ ∈ upB) : 0 < (up f ζ).im := by
  have := S03F1.mem_half.1 (h.conf.maps (right_sub (zc_mem hζ)))
  simpa [up] using this

/-- Boundary values on the real diameter. -/
theorem up_lim (h : HalfEnd f V p) {t : ℝ} (ht : |t| < 1) : ∃ v : ℂ, v.im = 0 ∧ -v ≠ p ∧ (t ≠ 0 → -v ≠ V) ∧
    (t = 0 → v = -V) ∧ Tendsto (up f) (𝓝[upB] (t : ℂ)) (𝓝 v) := by
  by_cases h0 : t = 0
  · subst h0
    obtain ⟨ε, hε, g, hg, -, hg0, hgf⟩ := h.analytic
    refine ⟨-V, by simp [h.real], by simpa using h.ne.symm, fun h => absurd rfl h, fun _ => rfl, ?_⟩
    have hc : Tendsto (fun ζ : ℂ => -star (g (star ζ))) (𝓝 0) (𝓝 (-V)) := by
      have h1 : ContinuousAt g (star (0 : ℂ)) := by
        rw [star_zero]; exact (hg.differentiableAt (Metric.ball_mem_nhds _ hε)).continuousAt
      have h2 : ContinuousAt (fun ζ : ℂ => -star (g (star ζ))) 0 :=
        (continuous_star.continuousAt.comp (h1.comp continuous_star.continuousAt)).neg
      have h3 : star V = V := Complex.conj_eq_iff_im.2 h.real
      have h4 := h2.tendsto
      simp only [star_zero, hg0, h3] at h4
      exact h4
    rw [Complex.ofReal_zero]
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hε)] with ζ h1 h2
    unfold up
    rw [hgf _ (right_sub (zc_mem h1)) (by rw [zc_exp (upB_ne h1)]; simpa using h2), zc_exp (upB_ne h1)]
  · have hx : 0 < -Real.log |t| := by have := Real.log_neg (abs_pos.2 h0) ht; linarith
    set y : ℝ := Complex.arg t with hy
    have hy' : y = 0 ∨ y = π := by
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · exact Or.inr (Complex.arg_ofReal_of_neg h1)
      · exact Or.inl (Complex.arg_ofReal_of_nonneg h1.le)
    obtain ⟨ζ, h1, h2, h3, h4⟩ := h.sides _ hx y hy'
    have h5 : star ζ = ζ := Complex.conj_eq_iff_im.2 h1
    refine ⟨-ζ, by simp [h1], by simpa using h2, fun _ => by simpa using h3, fun h => absurd h h0, ?_⟩
    have hl : Tendsto Complex.log (𝓝[upB] (t : ℂ)) (𝓝 (Complex.log t)) := by
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · refine (Complex.continuousWithinAt_log_of_re_neg_of_im_zero (z := (t : ℂ)) (by simpa using h1)
          (by simp)).tendsto.mono_left (nhdsWithin_mono _ fun z hz => (le_of_lt hz.1 : (0 : ℝ) ≤ z.im))
      · exact (Complex.differentiableAt_log (Or.inl (by simpa using h1))).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    have hz : Tendsto zc (𝓝[upB] (t : ℂ)) (𝓝[points quantumStrip] (((-Real.log |t| : ℝ) : ℂ) + y * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have e : ((-Real.log |t| : ℝ) : ℂ) + y * Complex.I = zc t := by
          apply Complex.ext
          · rw [zc_re]; simp
          · rw [zc_im]; simp [hy]
        rw [e]
        exact ((continuous_star.tendsto _).comp hl).neg
      · filter_upwards [self_mem_nhdsWithin] with w hw using right_sub (zc_mem hw)
    have := ((continuous_star.tendsto _).comp (h4.comp hz)).neg
    rw [h5] at this
    exact this

theorem closure_upB {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z ∈ Metric.ball (0 : ℂ) 1) : z ∈ closure upB := by
  have h2 : Tendsto (fun s : ℝ => z + s * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun s : ℝ => z + s * Complex.I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin, h2 (Metric.isOpen_ball.mem_nhds h1)] with s hs h3
  refine ⟨?_, h3⟩
  have : 0 < s := hs
  show 0 < (z + s * Complex.I).im
  simp; linarith

/-- **Reflection.** The chart in the coordinate `e^{-z}` extends to the unit disk. -/
theorem exists_ext (h : HalfEnd f V p) : ∃ G, Ext f V p G := by
  set g := extendFrom upB (up f) with hg
  have hval : ∀ ζ ∈ upB, g ζ = up f ζ := fun ζ hζ => by
    refine extendFrom_eq (subset_closure hζ) ?_
    exact ((up_diff h).continuousOn ζ hζ).tendsto
  have hreal : ∀ t : ℝ, |t| < 1 → ∃ v : ℂ, v.im = 0 ∧ -v ≠ p ∧ (t ≠ 0 → -v ≠ V) ∧ (t = 0 → v = -V) ∧ g t = v := by
    intro t ht
    obtain ⟨v, h1, h2, h3, h4, h5⟩ := up_lim h ht
    exact ⟨v, h1, h2, h3, h4, extendFrom_eq (closure_upB (by simp) (by simpa using ht)) h5⟩
  have hof : ∀ z ∈ Metric.ball (0 : ℂ) 1, z.im = 0 → ∃ t : ℝ, |t| < 1 ∧ z = t := fun z hz hi => by
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    refine ⟨z.re, ?_, e⟩
    rw [e] at hz; simpa using hz
  have hH : QuantumZipper.H ∩ Metric.ball ((0 : ℝ) : ℂ) 1 = upB := by rw [Complex.ofReal_zero]; rfl
  obtain ⟨G₀, hG, hGg, hsym⟩ := QuantumZipper.CA.exists_reflection_extension (g := g) (x := 0) (r := 1)
    (by rw [hH]; exact (up_diff h).congr hval)
    (by
      refine continuousOn_extendFrom (fun z hz => closure_upB hz.1 (by simpa using hz.2)) fun z hz => ?_
      have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz.2
      have h0 : 0 ≤ z.im := hz.1
      rcases h0.eq_or_lt with h1 | h1
      · obtain ⟨t, ht, rfl⟩ := hof z hzb h1.symm
        obtain ⟨v, -, -, -, -, h5⟩ := up_lim h ht
        exact ⟨v, h5⟩
      · exact ⟨_, ((up_diff h).continuousOn z ⟨h1, hzb⟩).tendsto⟩)
    (fun z hz hi => by
      obtain ⟨t, ht, rfl⟩ := hof z (by simpa using hz) hi
      obtain ⟨v, h1, -, -, -, h5⟩ := hreal t ht
      rw [h5, h1])
  rw [Complex.ofReal_zero] at hG hGg hsym
  have hGu : ∀ ζ ∈ upB, G₀ ζ = up f ζ := fun ζ hζ => (hGg ⟨(le_of_lt hζ.1 : (0 : ℝ) ≤ ζ.im), hζ.2⟩).trans (hval ζ hζ)
  have hGr : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ.im = 0 →
      (G₀ ζ).im = 0 ∧ -G₀ ζ ≠ p ∧ (ζ ≠ 0 → -G₀ ζ ≠ V) ∧ (ζ = 0 → G₀ ζ = -V) := fun ζ hζ hi => by
    have e := hGg ⟨(hi.symm.le : (0 : ℝ) ≤ ζ.im), hζ⟩
    obtain ⟨t, ht, rfl⟩ := hof ζ hζ hi
    obtain ⟨v, h1, h2, h3, h4, h5⟩ := hreal t ht
    rw [e, h5]
    exact ⟨h1, h2, fun h => h3 (by simpa using h), fun h => h4 (by simpa using h)⟩
  have hsym' : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G₀ (star ζ) = star (G₀ ζ) := hsym
  have hstar : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, star ζ ∈ Metric.ball (0 : ℂ) 1 := fun ζ hζ => by simpa using hζ
  have hd1 : ∀ ζ ∈ upB, deriv G₀ ζ ≠ 0 := fun ζ hζ => by
    have hinj : InjOn G₀ upB := fun a ha b hb hab => by
      rw [hGu a ha, hGu b hb] at hab
      have h1 : f (zc a) = f (zc b) := star_injective (neg_injective hab)
      have h2 := h.conf.inj (right_sub (zc_mem ha)) (right_sub (zc_mem hb)) h1
      have h3 := congrArg (fun z => Complex.exp (-z)) h2
      simp only [zc_exp (upB_ne ha), zc_exp (upB_ne hb)] at h3
      exact star_injective h3
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn open_upB (hG.mono inter_subset_right) hinj hζ
  refine ⟨fun ζ => -G₀ ζ, hG.neg, fun ζ hζ => ?_, fun z hz => ?_, ?_, fun ζ hζ hi => ?_, fun ζ hζ hi => (hGr ζ hζ hi).2.1,
    fun ζ hζ hi h0 => (hGr ζ hζ hi).2.2.1 h0, fun ζ hζ => ?_⟩
  · rw [hsym' ζ hζ, star_neg]
  · have hz' := hz
    rw [S03F5.points_right] at hz'
    have h1 : Complex.exp (-z) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith [hz'.2]
    have h2 : star (Complex.exp (-z)) ∈ upB := by
      refine ⟨?_, hstar _ h1⟩
      show 0 < (star (Complex.exp (-z))).im
      have h3 : (star (Complex.exp (-z))).im = Real.exp (-z.re) * Real.sin z.im := by
        simp [Complex.exp_im]
      rw [h3]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz'.1.1 hz'.1.2)
    have h3 := hsym' _ (hstar _ h1)
    rw [star_star, hGu _ h2] at h3
    have h4 : zc (star (Complex.exp (-z))) = z := by
      have e : star (Complex.exp (-z)) = Complex.exp (-star z) := S03F5.star_exp z
      have h5 : Complex.log (Complex.exp (-star z)) = -star z := by
        refine Complex.log_exp ?_ ?_
        · simp; linarith [hz'.1.1, Real.pi_pos]
        · simp; exact hz'.1.2.le
      rw [zc, e, h5]; simp
    show -G₀ (Complex.exp (-z)) = f z
    rw [h3, up, h4]; simp
  · show -G₀ 0 = V
    rw [(hGr 0 (Metric.mem_ball_self one_pos) (by simp)).2.2.2 rfl, neg_neg]
  · show (-G₀ ζ).im = 0
    rw [Complex.neg_im, (hGr ζ hζ hi).1, neg_zero]
  · have e : deriv (fun ζ => -G₀ ζ) ζ = -deriv G₀ ζ := deriv.fun_neg
    rw [e, neg_ne_zero]
    rcases lt_trichotomy ζ.im 0 with h1 | h1 | h1
    · have h2 : star ζ ∈ upB := ⟨by show 0 < (star ζ).im; simpa using h1, hstar _ hζ⟩
      have h3 := hd1 _ h2
      have h4 : HasDerivAt G₀ (deriv G₀ (star ζ)) (star ζ) :=
        (hG.differentiableAt (Metric.isOpen_ball.mem_nhds h2.2)).hasDerivAt
      have h5 : HasDerivAt (star ∘ G₀ ∘ star) (star (deriv G₀ (star ζ))) (star (star ζ)) := h4.conj_conj
      rw [star_star] at h5
      have h6 : (star ∘ G₀ ∘ star) =ᶠ[𝓝 ζ] G₀ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with w hw
        show star (G₀ (star w)) = G₀ w
        rw [hsym' w hw, star_star]
      rw [(h5.congr_of_eventuallyEq h6.symm).deriv]
      exact star_ne_zero.2 h3
    · obtain ⟨t, ht, rfl⟩ := hof ζ hζ h1
      have hr : 0 < 1 - |t| := by linarith
      have hsub : Metric.ball (t : ℂ) (1 - |t|) ⊆ Metric.ball 0 1 :=
        Metric.ball_subset_ball' (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith)
      refine QuantumZipper.FieldLawler.fl3Refl_deriv_ne_zero hr (hG.mono hsub) (hGr _ hζ h1).1 fun z hz => ?_
      have : z ∈ upB := ⟨hz.1, hsub hz.2⟩
      rw [hGu z this]; exact up_pos h this
    · exact hd1 ζ ⟨h1, hζ⟩

end MoT.S06O4
