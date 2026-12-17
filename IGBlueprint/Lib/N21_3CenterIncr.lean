import IGBlueprint.Lib.N21_3Mart

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Real

/-! # Node 21.3: the increments of the centre modulo `r`

IG.tex 9184-9185: "The conditional increments are Brownian modulo `r`." With the fixed unit-mass
test `ψ` of `N21_3Mart` (support in `|z| ≤ δ < c₀ e^{-T}`), for `s ≤ t ≤ T` and `rξ ∈ 2πℤ`:

* `aestronglyMeasurable_expCenter`: `exp(iξN_u)` is a.e. `𝓖_u`-measurable (it is a.e. the
  phase `Z/|Z|` of the conditional character);
* `condExp_exp_center_increment`: `E[exp(iξ(N_t − N_s)) | 𝓖_s] = e^{−ξ²(t−s)/2}`;
* `integral_mul_exp_increment`: for every bounded `𝓖_s`-measurable `g`,
  `E[g exp(iξ(N_t − N_s))] = e^{−ξ²(t−s)/2} E[g]`. Taking for `g` a product of earlier increment
  characters gives the joint characters of finitely many increments (iteration on times). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

theorem smul_norm_inv_mul_ofReal (Y : ℂ) {w : ℝ} (hY : ‖Y‖ = 1) (hw : 0 < w) :
    (‖Y * (w : ℂ)‖⁻¹ : ℝ) • (Y * (w : ℂ)) = Y := by
  rw [norm_mul, hY, one_mul, Complex.norm_real, Real.norm_of_nonneg hw.le, Complex.real_smul,
    Complex.ofReal_inv]
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  field_simp

section Incr

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  (ψ : LQGMetric.TestOn puncPlane) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ z, ψ z = 1) {δ T : ℝ}
  (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
  (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0) (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y)

include hJ hψ1 hδ hsupp hrad in
/-- **The phase of the centre is known at its time.** -/
theorem aestronglyMeasurable_expCenter {ξ : ℝ} (hξ : ∃ k : ℤ, p.r * ξ = 2 * π * k) {u : ℝ}
    (hu : u ≤ T) :
    AEStronglyMeasurable[recFilt J p.ρ u]
      (fun x : PlanePair p => Complex.exp (I * ((ξ * centerValue x.1 p u : ℝ) : ℂ))) J := by
  have hZ := condExp_char_center hJ ψ hψ1 hδ hsupp hrad hξ hu
  have hZm := stronglyMeasurable_condExp (m := recFilt J p.ρ u) (μ := J)
    (f := fun x : PlanePair p => x.2.character (ξ • planeTest ψ))
  have hmeas : Measurable fun z : ℂ => (‖z‖⁻¹ : ℝ) • z := by fun_prop
  refine ((hmeas.comp hZm.measurable).stronglyMeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [hZ] with x hx
  simp only [Function.comp_apply]
  rw [hx]
  exact smul_norm_inv_mul_ofReal _ (norm_exp_I_mul _) (Real.exp_pos _)

include hJ hψ1 hδ hsupp hrad in
theorem aestronglyMeasurable_exp_increment {ξ : ℝ} (hξ : ∃ k : ℤ, p.r * ξ = 2 * π * k) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) :
    AEStronglyMeasurable (fun x : PlanePair p =>
      Complex.exp (I * ((ξ * (centerValue x.1 p t - centerValue x.1 p s) : ℝ) : ℂ))) J := by
  have hξ' : ∃ k : ℤ, p.r * (-ξ) = 2 * π * k := by
    obtain ⟨k, hk⟩ := hξ
    exact ⟨-k, by push_cast; linarith⟩
  have h1 := (aestronglyMeasurable_expCenter hJ ψ hψ1 hδ hsupp hrad hξ' (hst.trans htT)).mono
    ((recFilt J p.ρ).le s)
  have h2 := (aestronglyMeasurable_expCenter hJ ψ hψ1 hδ hsupp hrad hξ htT).mono
    ((recFilt J p.ρ).le t)
  refine (h1.mul h2).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

include hJ hψ0 hψ1 hδ0 hδ hsupp hrad in
/-- **The increments of the centre are Brownian modulo `r`** given the record. -/
theorem condExp_exp_center_increment {ξ : ℝ} (hξ : ∃ k : ℤ, p.r * ξ = 2 * π * k) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) :
    J[fun x : PlanePair p =>
        Complex.exp (I * ((ξ * (centerValue x.1 p t - centerValue x.1 p s) : ℝ) : ℂ)) |
        recFilt J p.ρ s] =ᵐ[J] fun _ => ((Real.exp (-(ξ ^ 2 * (t - s)) / 2) : ℝ) : ℂ) := by
  haveI : IsProbabilityMeasure J := hJ.1
  have hξ' : ∃ k : ℤ, p.r * (-ξ) = 2 * π * k := by
    obtain ⟨k, hk⟩ := hξ
    exact ⟨-k, by push_cast; linarith⟩
  set f : PlanePair p → ℂ := fun x => Complex.exp (I * ((-ξ * centerValue x.1 p s : ℝ) : ℂ))
  set Y : PlanePair p → ℂ := fun x => Complex.exp (I * ((ξ * centerValue x.1 p t : ℝ) : ℂ))
  have hf : AEStronglyMeasurable[recFilt J p.ρ s] f J :=
    aestronglyMeasurable_expCenter hJ ψ hψ1 hδ hsupp hrad hξ' (hst.trans htT)
  have hYm : AEStronglyMeasurable Y J :=
    (aestronglyMeasurable_expCenter hJ ψ hψ1 hδ hsupp hrad hξ htT).mono ((recFilt J p.ρ).le t)
  have hYi : Integrable Y J :=
    Integrable.of_bound hYm 1 (Eventually.of_forall fun x => (norm_exp_I_mul _).le)
  have hfY : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (f x) (Y x)) J := by
    refine Integrable.of_bound ((hf.mono ((recFilt J p.ρ).le s)).mul hYm) 1
      (Eventually.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.mul_apply', norm_mul, f, Y, norm_exp_I_mul, mul_one, le_refl]
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := recFilt J p.ρ s)
    (ContinuousLinearMap.mul ℝ ℂ) hf hfY hYi
  have hfun : (fun x : PlanePair p =>
      Complex.exp (I * ((ξ * (centerValue x.1 p t - centerValue x.1 p s) : ℝ) : ℂ))) =
      fun x => ContinuousLinearMap.mul ℝ ℂ (f x) (Y x) := by
    funext x
    simp only [ContinuousLinearMap.mul_apply', f, Y]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun]
  filter_upwards [hpull, condExp_exp_center hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hξ hst htT]
    with x h1 h2
  rw [h1, ContinuousLinearMap.mul_apply', h2, ← mul_assoc]
  simp only [f]
  rw [← Complex.exp_add]
  rw [show I * ((-ξ * centerValue x.1 p s : ℝ) : ℂ) + I * ((ξ * centerValue x.1 p s : ℝ) : ℂ) = 0
    by push_cast; ring, Complex.exp_zero, one_mul]

include hJ hψ0 hψ1 hδ0 hδ hsupp hrad in
/-- **Independent increments modulo `r`.** -/
theorem integral_mul_exp_increment {ξ : ℝ} (hξ : ∃ k : ℤ, p.r * ξ = 2 * π * k) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) {g : PlanePair p → ℂ}
    (hg : AEStronglyMeasurable[recFilt J p.ρ s] g J) {C : ℝ} (hgC : ∀ᵐ x ∂J, ‖g x‖ ≤ C) :
    ∫ x, g x * Complex.exp (I * ((ξ * (centerValue x.1 p t - centerValue x.1 p s) : ℝ) : ℂ)) ∂J =
      ((Real.exp (-(ξ ^ 2 * (t - s)) / 2) : ℝ) : ℂ) * ∫ x, g x ∂J := by
  haveI : IsProbabilityMeasure J := hJ.1
  set D : PlanePair p → ℂ := fun x =>
    Complex.exp (I * ((ξ * (centerValue x.1 p t - centerValue x.1 p s) : ℝ) : ℂ))
  have hDm : AEStronglyMeasurable D J :=
    aestronglyMeasurable_exp_increment hJ ψ hψ1 hδ hsupp hrad hξ hst htT
  have hDn : ∀ x, ‖D x‖ = 1 := fun x => norm_exp_I_mul _
  have hDi : Integrable D J := Integrable.of_bound hDm 1 (Eventually.of_forall fun x => (hDn x).le)
  have hgm : AEStronglyMeasurable g J := hg.mono ((recFilt J p.ρ).le s)
  have hgi : Integrable g J := Integrable.of_bound hgm C hgC
  have hgD : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (g x) (D x)) J := by
    refine Integrable.of_bound (hgm.mul hDm) C ?_
    filter_upwards [hgC] with x hx
    simp only [ContinuousLinearMap.mul_apply', norm_mul, hDn, mul_one]
    exact hx
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := recFilt J p.ρ s)
    (ContinuousLinearMap.mul ℝ ℂ) hg hgD hDi
  have hinc := condExp_exp_center_increment hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hξ hst htT
  calc ∫ x, g x * D x ∂J
      = ∫ x, ContinuousLinearMap.mul ℝ ℂ (g x) (D x) ∂J := rfl
    _ = ∫ x, (J[fun x => ContinuousLinearMap.mul ℝ ℂ (g x) (D x) | recFilt J p.ρ s]) x ∂J :=
        (integral_condExp ((recFilt J p.ρ).le s)).symm
    _ = ∫ x, g x * ((Real.exp (-(ξ ^ 2 * (t - s)) / 2) : ℝ) : ℂ) ∂J := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hinc] with x h1 h2
        rw [h1, ContinuousLinearMap.mul_apply', h2]
    _ = _ := by rw [integral_mul_const, mul_comm]

include hJ hψ0 hψ1 hδ0 hδ hsupp hrad in
/-- **The character of an increment.** -/
theorem integral_exp_increment {ξ : ℝ} (hξ : ∃ k : ℤ, p.r * ξ = 2 * π * k) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) :
    ∫ x, Complex.exp (I * ((ξ * (centerValue x.1 p t - centerValue x.1 p s) : ℝ) : ℂ)) ∂J =
      ((Real.exp (-(ξ ^ 2 * (t - s)) / 2) : ℝ) : ℂ) := by
  haveI : IsProbabilityMeasure J := hJ.1
  have h := integral_mul_exp_increment hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hξ hst htT
    (g := fun _ => (1 : ℂ)) aestronglyMeasurable_const (C := 1)
    (Eventually.of_forall fun _ => by simp)
  simpa using h

end Incr

end IGBlueprint.Lib.N21_3
