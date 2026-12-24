import IGBlueprint.Lib.N11_4FrGCore
import IGBlueprint.Lib.N79_1RingUnique

/-!
# Node 11.4, the gate step: the gate is clear

For any good chord the half annulus carried over by `gmap` is a clear gate for some `δ > 0`, as soon as its
outer radius is less than `1` and there is no mark in the interval except possibly `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint
namespace Lib.N11_4FrG

open Lib.N11_4

variable {α β ρ a : ℝ}

theorem norm_gpt_mem (hρ : 0 < ρ) (ha : 0 < a) {z : ℂ} (hz : z ∈ withRails) :
    ρ * Real.exp (-(4 * Real.pi * a)) < ‖semiPt 0 ρ 1 a z‖ ∧
      ‖semiPt 0 ρ 1 a z‖ < ρ * Real.exp (4 * Real.pi * a) := by
  rw [norm_gpt hρ]
  obtain ⟨h1, h2⟩ := abs_lt.1 hz.1
  have h3 := mul_pos Real.pi_pos ha
  constructor <;> refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hρ <;> nlinarith

theorem im_gpt_pos (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ rect) : 0 < (semiPt 0 ρ 1 a z).im := by
  rw [im_gpt]
  have hpi := Real.pi_pos
  exact mul_pos (mul_pos hρ (Real.exp_pos _)) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hz.2.1)
    (by nlinarith [hz.2.2]))

theorem im_gpt_nonneg (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ withRails) : 0 ≤ (semiPt 0 ρ 1 a z).im := by
  rw [im_gpt]
  have hpi := Real.pi_pos
  exact mul_nonneg (mul_pos hρ (Real.exp_pos _)).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg hpi.le hz.2.1) (by nlinarith [hz.2.2]))

theorem im_gpt_rail {z : ℂ} (hz : z ∈ withRails \ rect) : (semiPt 0 ρ 1 a z).im = 0 := by
  obtain ⟨hz, hzr⟩ := hz
  have him : z.im = 0 ∨ z.im = 1 := by
    by_contra h
    rw [not_or] at h
    exact hzr ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm h.1), lt_of_le_of_ne hz.2.2 h.2⟩
  have hsin : Real.sin (Real.pi * z.im) = 0 := by
    rcases him with h | h <;> simp [h]
  rw [im_gpt, hsin, mul_zero]

/-- The chart of a good chord in the coordinate of the plane. -/
theorem good_conf {d : ChordData} (hd : d.good) :
    DifferentiableOn ℂ (localCoord d.f) QuantumZipper.H ∧ InjOn (localCoord d.f) QuantumZipper.H ∧
      ∀ z ∈ QuantumZipper.H, localCoord d.f z ≠ 0 := by
  have hbij := hd.2.1.1.2.2.1
  have hne : ∀ z ∈ QuantumZipper.H, d.f (pt z) ≠ pole := fun z hz h =>
    N17_2Comp.pole_not_mem_half (h ▸ hd.2.2 (hbij.mapsTo (mem_image_of_mem pt hz)))
  have hpv : ∀ q : Sph, q ≠ pole → pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq
    | coe z => rfl
  refine ⟨fun z hz => (hd.2.1.1.2.2.2.2 z (mem_image_of_mem pt hz)
    (hne z hz)).differentiableWithinAt, ?_, ?_⟩
  · intro z hz w hw h
    have h' : d.f (pt z) = d.f (pt w) := by
      rw [← hpv _ (hne z hz), ← hpv _ (hne w hw)]
      exact congrArg pt h
    exact OnePoint.coe_injective
      (hbij.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) h')
  · intro z hz h
    obtain ⟨u, hu, e⟩ := hd.2.2 (hbij.mapsTo (mem_image_of_mem pt hz))
    have h1 : localCoord d.f z = u := by
      show value (d.f (pt z)) = u
      rw [← e]
      rfl
    have hu' : 0 < u.im := hu
    rw [← h1, h] at hu'
    simp at hu'

theorem semiPt_stretch (ha : 0 < a) (z : ℂ) : semiPt 0 ρ 1 a (stretch a z) =
    ((0 : ℝ) : ℂ) + ((1 * ρ : ℝ) : ℂ) * Complex.exp (((1 * Real.pi : ℝ) : ℂ) * z) := by
  have e : (((a * (stretch a z).re : ℝ)) : ℂ) + ((stretch a z).im : ℂ) * I = z := by
    show (((a * (z.re / a) : ℝ)) : ℂ) + (z.im : ℂ) * I = z
    rw [mul_div_cancel₀ _ ha.ne']
    exact re_add_im z
  rw [semiPt, e]

theorem exists_clear (hα : 0 < α) (hβ : |β| < 2) (hρ : 0 < ρ) (ha : 0 < a) (ha1 : a ≤ 1)
    (h1 : ρ * Real.exp (4 * Real.pi * a) < 1) {d : ChordData} (hd : d.good)
    (hm : ∀ x ∈ Ioo (-(α / (2 + β))) (α / (2 - β)), x ≠ 0 → x ∉ d.w.marks) :
    ∃ δ : ℝ, 0 < δ ∧ clearW (ggate α β ρ a) d δ := by
  have hn : ∀ z ∈ withRails, ‖semiPt 0 ρ 1 a z‖ < 1 := fun z hz => (norm_gpt_mem hρ ha hz).2.trans h1
  have hcs : Continuous (semiPt 0 ρ 1 a) := by
    unfold semiPt
    fun_prop
  have hinj : InjOn (ggate α β ρ a) withRails := fun z hz w hw h =>
    injOn_semiGate (p := 0) (Or.inl rfl) hρ ha hz hw
      (congrArg pt (gsph_inj hα hβ (hn z hz) (hn w hw) h))
  have hrw : rect ⊆ withRails := fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  set U : Set ℂ := {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1} with hU
  have hUo : IsOpen U := by
    have : U = {z : ℂ | |z.re| < 4 * a} ∩ ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < 1}) := rfl
    rw [this]
    exact (isOpen_lt continuous_re.abs continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hUr : ∀ z ∈ U, stretch a z ∈ rect := by
    intro z hz
    refine ⟨?_, hz.2⟩
    show |z.re / a| < 4
    rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    exact hz.1
  have hsinj : InjOn (stretch a) U := by
    intro z _ w _ h
    have h1' : (⟨z.re / a, z.im⟩ : ℂ) = ⟨w.re / a, w.im⟩ := h
    have h2 : z.re / a = w.re / a := (Complex.ext_iff.1 h1').1
    have h3 : z.im = w.im := (Complex.ext_iff.1 h1').2
    exact Complex.ext ((div_left_inj' ha.ne').1 h2) h3
  have hdg : DifferentiableOn ℂ (value ∘ ggate α β ρ a ∘ stretch a) U := by
    intro z hz
    have e : (value ∘ ggate α β ρ a ∘ stretch a) = gmap α β ∘ fun z =>
        ((0 : ℝ) : ℂ) + ((1 * ρ : ℝ) : ℂ) * Complex.exp (((1 * Real.pi : ℝ) : ℂ) * z) :=
      funext fun z => congrArg (gmap α β) (semiPt_stretch ha z)
    rw [e]
    have h2 := hn _ (hrw (hUr z hz))
    rw [semiPt_stretch ha] at h2
    exact ((hasDerivAt_gmap hβ h2).differentiableAt.comp z (by fun_prop)).differentiableWithinAt
  obtain ⟨hf1, hf2, hf3⟩ := good_conf hd
  have hgH : ∀ z ∈ U, (value ∘ ggate α β ρ a ∘ stretch a) z ∈ QuantumZipper.H := fun z hz =>
    (gmap_im_pos hα hβ (hn _ (hrw (hUr z hz)))).2 (im_gpt_pos hρ (hUr z hz))
  set F : ℂ → ℂ := value ∘ d.f ∘ ggate α β ρ a ∘ stretch a with hF
  have eF : F = localCoord d.f ∘ (value ∘ ggate α β ρ a ∘ stretch a) := rfl
  have hc : rCenter ∈ U := by
    have e1 : rCenter.re = 0 := by simp [rCenter]
    have e2 : rCenter.im = 1 / 2 := by simp [rCenter]
    refine ⟨?_, ?_⟩
    · rw [e1, abs_zero]
      linarith
    · rw [e2]
      norm_num
  have hFd : DifferentiableOn ℂ F U := eF ▸ hf1.comp hdg hgH
  have hFi : InjOn F U := by
    intro z hz w hw h
    have h2 := hf2 (hgH z hz) (hgH w hw) h
    exact hsinj hz hw (hinj (hrw (hUr z hz)) (hrw (hUr w hw)) (congrArg pt h2))
  have hF1 := Lib.N79_1Ring.deriv_ne_zero_of_injOn hUo hFd hFi hc
  have hF0 : F rCenter ≠ 0 := hf3 _ (hgH _ hc)
  have hq : 0 < ‖deriv F rCenter‖ / ‖F rCenter‖ := div_pos (norm_pos_iff.2 hF1) (norm_pos_iff.2 hF0)
  refine ⟨min a (‖deriv F rCenter‖ / ‖F rCenter‖), lt_min ha hq, ?_, hinj, ?_, ?_, a,
    ⟨(min_le_left _ _).trans (min_le_left _ _), ha1⟩, hdg, min_le_right _ _⟩
  · exact (continuousOn_gsph hβ).comp hcs.continuousOn fun z hz => mem_ball_zero_iff.2 (hn z hz)
  · exact fun z hz => (gsph_mem_half hα hβ (hn z (hrw hz))).2 (im_gpt_pos hρ hz)
  · intro z hz
    obtain ⟨h2, h3⟩ := gmap_real hα hβ (hn z hz.1) (im_gpt_rail hz)
    set x := (gmap α β (semiPt 0 ρ 1 a z)).re with hx
    have e : gmap α β (semiPt 0 ρ 1 a z) = (x : ℂ) := Complex.ext rfl (by rw [h2, ofReal_im])
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, ofReal_zero, ← gmap_zero (α := α) (β := β)] at e
      have h4 := gmap_injOn hα hβ (mem_ball_zero_iff.2 (hn z hz.1)) (mem_ball_self one_pos) e
      have h5 := (norm_gpt_mem hρ ha hz.1).1
      rw [h4, norm_zero] at h5
      exact absurd h5 (not_lt.2 (mul_pos hρ (Real.exp_pos _)).le)
    obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · refine ⟨Side.left, ?_⟩
        show 0 < (-1 : ℝ) * x
        linarith
      · refine ⟨Side.right, ?_⟩
        show 0 < (1 : ℝ) * x
        linarith
    exact ⟨s, x, hs, congrArg pt e, hm x h3 hx0⟩

end Lib.N11_4FrG
end IGBlueprint
