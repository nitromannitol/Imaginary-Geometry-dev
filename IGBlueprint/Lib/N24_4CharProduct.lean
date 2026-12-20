import IGBlueprint.Lib.N24_4LateVariance
import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.Lib.N21_3Lim

/-! Conditional Gaussian products on the complement of an increasing trace. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace IGBlueprint.Lib.N24_4

theorem resonant_add {r : ℝ} {φ ψ : PlaneTest} (hf : resonant r φ) (hg : resonant r ψ) :
    resonant r (φ+ψ) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l,?_⟩
  rw [N21_2.mass_eq,map_add,← N21_2.mass_eq,← N21_2.mass_eq,mul_add,hk,hl,Int.cast_add,mul_add]

theorem gaussian_product (a b v w c : ℝ) :
    charGaussian (a+b) (v+w+2*c) =
      charGaussian a v * charGaussian b w * Complex.exp (-(c : ℂ)) := by
  unfold charGaussian
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem char_late_bound {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (M : ℕ → PlaneField)
    (φ : PlaneTest) :
    ∀ᶠ m : ℕ in atTop, ‖charGaussian (M m φ) (greenCov (e.outside m) φ φ)‖ ≤ 1 := by
  filter_upwards [grounded_late he ht φ] with m hm
  apply N21_3.norm_charGaussian_le
  unfold greenCov
  rw [signed_pair hm hm,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem char_late_product {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (M : ℕ → PlaneField)
    (φ ψ : PlaneTest) :
    ∀ᶠ m : ℕ in atTop,
      charGaussian (M m (φ+ψ)) (greenCov (e.outside m) (φ+ψ : PlaneTest) (φ+ψ : PlaneTest)) =
      charGaussian (M m φ) (greenCov (e.outside m) φ φ) *
      charGaussian (M m ψ) (greenCov (e.outside m) ψ ψ) *
      Complex.exp (-(greenCov (e.outside m) φ ψ : ℂ)) := by
  filter_upwards [variance_late he ht φ ψ] with m hm
  rw [map_add,hm,gaussian_product]

end IGBlueprint.Lib.N24_4
