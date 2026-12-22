import IGBlueprint.Lib.N7_3FinStop
import InteractingSLE.Spec.Supplement.FlowDilateCov

/-!
# Node 7.3: affine images of a field

The field read in an affine chart is again a free field, with the boundary data read in that chart
(`aff_law`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open InteractingSLE (IsBoundedHarmonicExtension IsGFFWithBoundaryData)
open InteractingSLE.FlowDilate (affField affTest affData raff)

/-- The field read in the chart `z ↦ a z + b`. -/
def affPull (a b : ℝ) (h : HField) : HField := pullAdd hWin (fun z => (a : ℂ) * z + b) (fun _ => 0) h

theorem affPull_eq {a : ℝ} (ha : 0 < a) (b : ℝ) (h : HField) :
    affPull a b h = affField (-(a⁻¹ * b)) (inv_pos.2 ha) h := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hd : ∀ z : ℂ, deriv (fun z : ℂ => (a : ℂ) * z + b) z = a := fun z => by
    have h1 : HasDerivAt (fun z : ℂ => (a : ℂ) * z + b) ((a : ℂ) * 1) z :=
      ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
    rw [h1.deriv, mul_one]
  have h5 : PullAdd (V := hWin) (fun z : ℂ => (a : ℂ) * z + b) (fun _ => 0) h
      (affField (-(a⁻¹ * b)) (inv_pos.2 ha) h) := by
    intro φ
    have hval : ∀ z : ℂ, affTest (-(a⁻¹ * b)) (inv_pos.2 ha) φ z =
        a⁻¹ ^ 2 * φ (((a⁻¹ : ℝ) : ℂ) * z + ((-(a⁻¹ * b) : ℝ) : ℂ)) := fun z => rfl
    have hinv : ∀ z : ℂ, ((a⁻¹ : ℝ) : ℂ) * ((a : ℂ) * z + b) + ((-(a⁻¹ * b) : ℝ) : ℂ) = z := by
      intro z
      push_cast
      field_simp
      ring
    refine ⟨affTest (-(a⁻¹ * b)) (inv_pos.2 ha) φ, fun y hy => ?_, fun z _ => ?_, ?_⟩
    · have hyH : 0 < y.im := (affTest (-(a⁻¹ * b)) (inv_pos.2 ha) φ).tsupport_subset hy
      refine ⟨((a⁻¹ : ℝ) : ℂ) * y + ((-(a⁻¹ * b) : ℝ) : ℂ), ?_, ?_⟩
      · show 0 < (((a⁻¹ : ℝ) : ℂ) * y + ((-(a⁻¹ * b) : ℝ) : ℂ)).im
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
        exact mul_pos (inv_pos.2 ha) hyH
      · simp only
        push_cast
        field_simp
        ring
    · rw [hd z, hval, hinv z, Complex.norm_real, Real.norm_of_nonneg ha.le]
      field_simp
    · simp only [zero_mul, integral_zero, add_zero]
      rfl
  exact N4_1.pullAdd_unique (fun z _ => by rw [hd z]; exact hac) (Classical.epsilon_spec ⟨_, h5⟩) h5

/-- **The law of a field read in an affine chart.** -/
theorem aff_law {k : ℝ} {μ : Measure HField} [IsProbabilityMeasure μ] {X : HField → HField}
    {B : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite) (h : IsGFFWithBoundaryData μ X B S)
    (hu : ∃ u, IsBoundedHarmonicExtension B S u) {a b : ℝ} (ha : 0 < a) {v : Word}
    (hv : ∃ S' : Set ℝ, S'.Finite ∧ ∀ y ∉ S', v.heights k y = B (a * y + b)) :
    μ.map (fun g => affPull a b (X g)) = v.field k := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨S', hS', hv⟩ := hv
  have hai := inv_pos.2 ha
  have h1 := h.affine (m := -(a⁻¹ * b)) hai
  have h2 : (fun g => affPull a b (X g)) = fun g => affField (-(a⁻¹ * b)) hai (X g) :=
    funext fun g => affPull_eq ha b _
  have hdat : ∀ y, affData a⁻¹ (-(a⁻¹ * b)) B y = B (a * y + b) := fun y => by
    show B ((y - -(a⁻¹ * b)) / a⁻¹) = _
    congr 1
    field_simp
    ring
  have h3 : IsBoundedHarmonicExtension (affData a⁻¹ (-(a⁻¹ * b)) B)
      (raff a⁻¹ (-(a⁻¹ * b)) '' S) fun z => u (InteractingSLE.FlowDilate.aff a b z) := by
    refine hu.comp_aff ha fun x hx => ⟨fun hm => hx ⟨_, hm, ?_⟩, hdat x⟩
    show a⁻¹ * (a * x + b) + -(a⁻¹ * b) = x
    field_simp
    ring
  rw [h2]
  exact N5_3Fin.gffLaw_of_ext (hS.image _) hS' h1 h3 fun x hx => (hv x hx).trans (hdat x).symm

end IGBlueprint.Lib.N7_3Fin
