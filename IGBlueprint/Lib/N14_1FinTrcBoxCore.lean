import IGBlueprint.Lib.N14_1FinTrcBoxArc
import IGBlueprint.Lib.N14_1FinTrn

/-!
# Boxes on models: the topological core

* `Arm A φ Γ`: a simple curve in the closed strip from the level `-A` to the level `A`, off the sector of the angles up
  to `φ`, which contains no interval of the left wall.
* `Arm.inner`: it has a point off the wall in every band around the level 0.
* **`Arm.box`**: around every interior point of `Γ`, in every open set `U`, there is a box which `Γ` meets only along
  the axis and passes once, upwards. The axis has the parametrization of `Γ`, up to an affine change.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcBox
open IGBlueprint IGBlueprint.Lib.N30_1Arc
open InteractingSLE.Foundations.ThetaCurve

/-- A simple curve in the closed strip across the levels from `-A` to `A`. -/
structure Arm (A φ : ℝ) (Γ : Curve) : Prop where
  simple : Γ.Simple
  pts : ∀ p ∈ Γ.trace, ∃ ζ : ℂ, 0 ≤ ζ.im ∧ ζ.im ≤ Real.pi ∧ |ζ.re| ≤ A ∧ p = logPoint ζ
  start : ∃ ζ : ℂ, 0 ≤ ζ.im ∧ ζ.im ≤ Real.pi ∧ ζ.re = -A ∧ Γ.start = logPoint ζ
  finish : ∃ ζ : ℂ, 0 ≤ ζ.im ∧ ζ.im ≤ Real.pi ∧ ζ.re = A ∧ Γ.finish = logPoint ζ
  wall : ∀ r s : ℝ, r < s → ∃ y ∈ Ioo r s, logPoint ⟨y, Real.pi⟩ ∉ Γ.trace
  clear : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ φ → logPoint ζ ∉ Γ.trace

variable {A φ : ℝ} {Γ : Curve}

/-- The plane point at the time `t`. -/
def at' (Γ : Curve) (t : ℝ) : ℂ := value (Γ.run t)

theorem at_of {t : ℝ} {ζ : ℂ} (h : Γ.run t = logPoint ζ) : at' Γ t = Complex.exp ζ := by
  unfold at'; rw [h]; rfl

theorem lvl_of {t : ℝ} {ζ : ℂ} (h : Γ.run t = logPoint ζ) : Real.log ‖at' Γ t‖ = ζ.re := by
  rw [at_of h, Complex.norm_exp, Real.log_exp]

namespace Arm
variable (h : Arm A φ Γ)
include h

theorem mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ ζ : ℂ, 0 ≤ ζ.im ∧ ζ.im ≤ Real.pi ∧ |ζ.re| ≤ A ∧ Γ.run t = logPoint ζ :=
  h.pts _ ⟨t, ht, rfl⟩

theorem ne_pole {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Γ.run t ≠ pole := by
  obtain ⟨ζ, -, -, -, e⟩ := h.mem ht
  rw [e]; exact OnePoint.coe_ne_infty _

theorem at_cont : ContinuousOn (at' Γ) (Icc 0 1) := by
  have h1 := (partArc_spec (c := Γ) zero_lt_one h.simple fun r hr => h.ne_pole hr).1.1
  refine h1.congr fun t _ => ?_
  simp [partArc, at']

theorem lvl_cont : ContinuousOn (fun t => Real.log ‖at' Γ t‖) (Icc 0 1) :=
  h.at_cont.norm.log fun t ht => by
    obtain ⟨ζ, -, -, -, e⟩ := h.mem ht
    rw [at_of e, Complex.norm_exp]; exact (Real.exp_pos _).ne'

/-- **A point off the wall** near the level 0. -/
theorem inner (hA : 0 < A) {b : ℝ} (hb : 0 < b) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ ζ : ℂ, φ < ζ.im ∧ ζ.im < Real.pi ∧ |ζ.re| < b ∧ Γ.run τ = logPoint ζ := by
  set L : ℝ → ℝ := fun t => Real.log ‖at' Γ t‖ with hL
  have hLc : ContinuousOn L (Icc 0 1) := h.lvl_cont
  obtain ⟨ζ₀, -, -, e0, e0'⟩ := h.start
  obtain ⟨ζ₁, -, -, e1, e1'⟩ := h.finish
  have hL0 : L 0 = -A := (lvl_of e0').trans e0
  have hL1 : L 1 = A := (lvl_of e1').trans e1
  obtain ⟨τ₁, h1, h1'⟩ := intermediate_value_Ioo zero_le_one hLc (show (0 : ℝ) ∈ Ioo (L 0) (L 1) by
    rw [hL0, hL1]; exact ⟨by linarith, hA⟩)
  by_contra hno
  push Not at hno
  have hwall : ∀ t ∈ Ioo (0 : ℝ) 1, |L t| < b → Γ.run t = logPoint ⟨L t, Real.pi⟩ := fun t ht htb => by
    obtain ⟨ζ, i0, i1, -, e⟩ := h.mem (Ioo_subset_Icc_self ht)
    have hre : L t = ζ.re := lvl_of e
    have i2 : φ < ζ.im := by
      by_contra hc
      exact h.clear ζ i0 (not_lt.1 hc) (e ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    have i3 : ζ.im = Real.pi := le_antisymm i1 (not_lt.1 fun hc => hno t ht ζ i2 hc (hre ▸ htb) e)
    rw [e, hre, ← i3]
  -- a short interval of times near the level 0
  have hLa : ContinuousAt L τ₁ := hLc.continuousAt (Icc_mem_nhds h1.1 h1.2)
  have hev : ∀ᶠ t in 𝓝 τ₁, t ∈ Ioo (0 : ℝ) 1 ∧ |L t| < b := by
    refine Filter.Eventually.and (isOpen_Ioo.mem_nhds h1) (hLa.abs.eventually_lt continuousAt_const ?_)
    rw [h1', abs_zero]; exact hb
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hI : ∀ t ∈ Icc τ₁ (τ₁ + ε / 2), t ∈ Ioo (0 : ℝ) 1 ∧ |L t| < b := fun t ht => hball (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  set τ₂ := τ₁ + ε / 2
  have h12 : τ₁ < τ₂ := by simp only [τ₂]; linarith
  have m1 : τ₁ ∈ Icc τ₁ τ₂ := left_mem_Icc.2 h12.le
  have m2 : τ₂ ∈ Icc τ₁ τ₂ := right_mem_Icc.2 h12.le
  have hne : L τ₁ ≠ L τ₂ := fun he => h12.ne (h.simple (Ioo_subset_Icc_self (hI _ m1).1) (Ioo_subset_Icc_self (hI _ m2).1) (by
    rw [hwall _ (hI _ m1).1 (hI _ m1).2, hwall _ (hI _ m2).1 (hI _ m2).2, he]))
  have hiv := intermediate_value_uIcc (a := τ₁) (b := τ₂) (f := L) (by
    rw [uIcc_of_le h12.le]; exact hLc.mono fun t ht => Ioo_subset_Icc_self (hI t ht).1)
  obtain ⟨y, hy, hyn⟩ := h.wall (min (L τ₁) (L τ₂)) (max (L τ₁) (L τ₂)) (min_lt_max.2 hne)
  obtain ⟨t, ht, hty⟩ := hiv ⟨hy.1.le, hy.2.le⟩
  rw [uIcc_of_le h12.le] at ht
  refine hyn ⟨t, Ioo_subset_Icc_self (hI t ht).1, ?_⟩
  rw [hwall t (hI t ht).1 (hI t ht).2, hty]

/-- The curve is flat. -/
theorem flat (hA : 0 < A) : ∃ F : ℂ ≃ₜ ℂ, ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → pt (F x) = Γ.run ((1 + x) / 2) := by
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, partArc Γ 0 1 t = at' Γ t := fun t _ => by simp [partArc, at']
  obtain ⟨ζ₀, i0, i0', e0, e0'⟩ := h.start
  obtain ⟨ζ₁, i1, i1', e1, e1'⟩ := h.finish
  have hu := (partArc_spec (c := Γ) zero_lt_one h.simple fun r hr => h.ne_pole hr).1
  rw [hv 0 (left_mem_Icc.2 zero_le_one), hv 1 (right_mem_Icc.2 zero_le_one), at_of e0', at_of e1',
    show ζ₀ = ⟨-A, ζ₀.im⟩ from Complex.ext e0 rfl, show ζ₁ = ⟨A, ζ₁.im⟩ from Complex.ext e1 rfl] at hu
  obtain ⟨F, hF⟩ := flat_of_annulus hA i0 i0' i1 i1' hu fun t ht => by
    obtain ⟨ζ, j0, j1, j2, e⟩ := h.mem ht
    rw [hv t ht, at_of e, Complex.norm_exp, Real.exp_le_exp, Real.exp_le_exp, Complex.exp_im]
    exact ⟨mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi j0 j1), abs_le.1 j2⟩
  refine ⟨F, fun x hx => ?_⟩
  have hx' : (1 + x) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hF x hx, hv _ hx']
  exact N17_2Chart.pt_value (h.ne_pole hx')

/-- **The box** around the point at the time `τ`, in the open set `U`. -/
theorem box (hA : 0 < A) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {U : Set Sph} (hU : IsOpen U) (hτU : Γ.run τ ∈ U) :
    ∃ (G : EndBox) (r : ℝ), 0 < r ∧ ContinuousOn G.F EndBox.frame ∧ InjOn G.F EndBox.frame ∧ G.area ⊆ U ∧
      Γ.trace ∩ G.area ⊆ G.F '' {z ∈ EndBox.frame | z.im = 0} ∧
      ∀ x ∈ Icc (-4 : ℝ) 5, τ + r * x ∈ Ioo (0 : ℝ) 1 ∧ G.F x = Γ.run (τ + r * x) := by
  obtain ⟨F, hF⟩ := h.flat hA
  have hpc : Continuous fun z : ℂ => pt (F z) := OnePoint.continuous_coe.comp F.continuous
  set x₀ : ℝ := 2 * τ - 1 with hx₀
  have hx1 : x₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hev : ∀ᶠ z in 𝓝 (x₀ : ℂ), pt (F z) ∈ U ∧ ‖z‖ < 1 := by
    refine (hpc.continuousAt.eventually_mem (hU.mem_nhds ?_)).and (continuous_norm.continuousAt.eventually_lt continuousAt_const ?_)
    · rw [hF x₀ (Ioo_subset_Icc_self hx1), show (1 + x₀) / 2 = τ by rw [hx₀]; ring]; exact hτU
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set r : ℝ := ε / 20 with hr
  have hr0 : 0 < r := by positivity
  have hfr : ∀ z ∈ EndBox.frame, pt (F (x₀ + 2 * r * z)) ∈ U ∧ ‖(x₀ + 2 * r * z : ℂ)‖ < 1 := fun z hz => by
    refine hball ?_
    have h1 : ‖z‖ < 10 := by
      have h2 := Complex.norm_le_abs_re_add_abs_im z
      have h3 : |z.re| ≤ 5 := abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩
      linarith [hz.2]
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, hr]
    nlinarith
  have hrr : (2 * r : ℂ) ≠ 0 := by
    simpa using hr0.ne'
  refine ⟨⟨fun z => pt (F (x₀ + 2 * r * z))⟩, r, hr0, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hpc.comp (by fun_prop)).continuousOn
  · intro z _ z' _ he
    have h1 := F.injective (OnePoint.coe_injective he)
    exact mul_left_cancel₀ hrr (add_left_cancel h1)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hfr z hz).1
  · rintro _ ⟨⟨t, ht, e⟩, ⟨z, hz, rfl⟩⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    have h1 := hF (2 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show (1 + (2 * t - 1)) / 2 = t by ring, e] at h1
    have h2 := congrArg Complex.im (F.injective (OnePoint.coe_injective h1))
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, mul_zero, sub_zero, zero_add, add_zero] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · linarith
    · exact h3
  · intro x hx
    have hxf : (x : ℂ) ∈ EndBox.frame := ⟨by simpa using hx, by simp⟩
    have h1 := (hfr _ hxf).2
    rw [show (x₀ + 2 * r * x : ℂ) = ((x₀ + 2 * r * x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
    show pt (F (x₀ + 2 * r * x)) = _
    rw [show (x₀ + 2 * r * x : ℂ) = ((x₀ + 2 * r * x : ℝ) : ℂ) by push_cast; ring, hF _ ⟨h1.1.le, h1.2.le⟩]
    congr 1; rw [hx₀]; ring

end Arm
end IGBlueprint.Lib.N14_1FinTrcBox
