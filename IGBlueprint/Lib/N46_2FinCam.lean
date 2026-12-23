import IGBlueprint.Lib.N46_2FinLocG
import IGBlueprint.Lib.N34_5FinPrjTst

/-!
# Node 46.2: observations which do not see a direction (Cameron--Martin)

`cm_cond`: let the observation `Ψ` of the field modulo the period not change, on the event `Ψ ∈ K`, when multiples of the
test function `ψ` are added. Then on this event the coordinate of the field in the direction `ψ` is Gaussian and
independent of `Ψ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5FinPrj (dz dir_cm)

/-- The coordinate of the field in the direction `ψ`. -/
def crd {r : ℝ} (ψ : PlaneTest) (g : WPField r) : ℝ := g.rep (dirTest ψ)

/-- The energy of `ψ`. -/
def enr (ψ : PlaneTest) : ℝ := LQGMetric.gradEnergy (ψ : ℂ → ℝ)

variable {r : ℝ}

theorem crd_eq (ψ : PlaneTest) (g : WPField r) : N22_1Fin.dirCoord (dz ψ) g = crd ψ g := by
  unfold N22_1Fin.dirCoord crd
  rw [dir_cm]; rfl

theorem slide_eq (ψ : PlaneTest) (s : ℝ) : N22_1Fin.slide (r := r) (N22_1Fin.dirFld ⊤ (dz ψ) s) = add (s • ψ) := by
  unfold add
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  rw [N22_1Fin.dirFld_apply, N34_5FinPrj.reg_test, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show s * (φ z * ψ z) = (s * ψ z) * φ z
  ring

theorem measurable_crd (hr : 0 < r) (ψ : PlaneTest) : Measurable (crd (r := r) ψ) :=
  (LQGMetric.measurable_distOn_apply _).comp (N21_2Fin.measurable_rep hr)

/-- The law of the field with `s ψ` added. -/
theorem add_law (hr : 0 < r) (ψ : PlaneTest) (s : ℝ) {A : Set (WPField r)} (hA : MeasurableSet A) :
    wpField r (add (s • ψ) ⁻¹' A) = ∫⁻ g in A, ENNReal.ofReal (Real.exp (s * crd ψ g - s ^ 2 * enr ψ / 2)) ∂wpField r := by
  have h := N22_1Fin.map_slide (r := r) hr (dz ψ) s
  rw [slide_eq] at h
  rw [← Measure.map_apply (measurable_add hr _) hA, h, N22_1Fin.tiltW, withDensity_apply _ hA]
  simp only [crd_eq]; rfl

theorem add_add (hr : 0 < r) (φ ψ : PlaneTest) (g : WPField r) : add ψ (add φ g) = add (φ + ψ) g := by
  unfold add
  rw [N22_1Fin.slide_slide hr]
  congr 1
  refine N25_2.fld_ext fun χ => ?_
  show regular ⊤ φ χ + regular ⊤ ψ χ = _
  rw [N34_5FinPrj.reg_test, N34_5FinPrj.reg_test, N34_5FinPrj.reg_test, ← integral_add
    (N34_5FinPrj.int_mul χ φ.continuous) (N34_5FinPrj.int_mul χ ψ.continuous)]
  exact integral_congr_ae (ae_of_all _ fun z => (add_mul _ _ _).symm)

theorem add_zero' (hr : 0 < r) (g : WPField r) : add (0 : PlaneTest) g = g := by
  have h : regular ⊤ ((0 : PlaneTest) : ℂ → ℝ) = 0 := N25_2.regular_zero ⊤
  unfold add
  rw [h]; exact N22_1Fin.slide_zero hr g

theorem add_cancel (hr : 0 < r) (ψ : PlaneTest) (s : ℝ) (g : WPField r) : add (-s • ψ) (add (s • ψ) g) = g := by
  rw [add_add hr, ← add_smul, add_neg_cancel, zero_smul, add_zero' hr]

variable {Y : Type} [MeasurableSpace Y] {Ψ : WPField r → Y} {K : Set Y} {ψ : PlaneTest}

omit [MeasurableSpace Y] in
theorem back (hr : 0 < r) (h : ∀ s : ℝ, ∀ᵐ g ∂wpField r, Ψ g ∈ K → Ψ (add (s • ψ) g) = Ψ g) {S : Set Y} (hS : S ⊆ K) (s : ℝ) :
    (add (s • ψ) ⁻¹' (Ψ ⁻¹' S) : Set (WPField r)) =ᵐ[wpField r] Ψ ⁻¹' S := by
  filter_upwards [h s, ae_add hr (s • ψ) (h (-s))] with g h1 h2
  rw [add_cancel hr] at h2
  refine propext ⟨fun hg => ?_, fun hg => ?_⟩
  · have h3 := h2 (hS hg)
    show Ψ g ∈ S; rw [h3]; exact hg
  · show Ψ _ ∈ S; rw [h1 (hS hg)]; exact hg

/-- **The coordinate given an observation which does not see the direction.** -/
theorem cm_cond (hr : 0 < r) (hΨ : Measurable Ψ) (h : ∀ s : ℝ, ∀ᵐ g ∂wpField r, Ψ g ∈ K → Ψ (add (s • ψ) g) = Ψ g)
    {S : Set Y} (hS : MeasurableSet S) (hSK : S ⊆ K) :
    ∫ g in Ψ ⁻¹' S, cis (crd ψ g) ∂wpField r = charGaussian 0 (enr ψ) * (wpField r).real (Ψ ⁻¹' S) := by
  have hW := (N22_1Fin.isWPField_wpField hr).1
  set A := Ψ ⁻¹' S with hA'
  have hA : MeasurableSet A := hΨ hS
  have hX := measurable_crd (r := r) hr ψ
  have hint : ∀ a : ℝ, Integrable (fun g => Real.exp (a * crd ψ g)) ((wpField r).restrict A) := fun a => by
    have := N22_1Fin.integrable_exp_dir (r := r) hr (dz ψ) a
    simp only [crd_eq] at this
    exact this.restrict
  have hreal : ∀ s : ℝ, ∫ g in A, Real.exp (s * crd ψ g) ∂wpField r = Real.exp (s ^ 2 * enr ψ / 2) * (wpField r).real A := by
    intro s
    have h1 := add_law hr ψ s hA
    rw [measure_congr (back hr h hSK s)] at h1
    have h2 : ∫ g in A, Real.exp (s * crd ψ g - s ^ 2 * enr ψ / 2) ∂wpField r = (wpField r).real A := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (Real.measurable_exp.comp ((hX.const_mul s).sub_const _)).aestronglyMeasurable, ← h1]; rfl
    rw [← h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    show _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]; ring_nf
  have h3 := N22_1Fin.exp_of_real (μ := (wpField r).restrict A) (X := crd ψ) (f := fun _ => 1) hX.aemeasurable hint
    aestronglyMeasurable_const (C := 1) (ae_of_all _ fun _ => by simp) (c := (wpField r).real A) (a := enr ψ / 2) (b := 0)
    (fun s => by
      have h4 := congrArg (fun x : ℝ => (x : ℂ)) (hreal s)
      simp only [← integral_complex_ofReal] at h4
      simp only [one_mul]
      push_cast at h4
      rw [h4, mul_comm]
      congr 2; ring) Complex.I
  simp only [one_mul] at h3
  have h5 : ∀ g : WPField r, cis (crd ψ g) = Complex.exp (Complex.I * crd ψ g) := fun g => by
    unfold cis; rw [mul_comm]
  simp only [h5]
  rw [h3, mul_comm]
  congr 1
  unfold charGaussian
  congr 1
  rw [Complex.I_sq]; push_cast; ring

end IGBlueprint.Lib.N46_2Fin
