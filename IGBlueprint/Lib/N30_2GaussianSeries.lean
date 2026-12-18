import IGBlueprint.Lib.N30_2FiniteTests
import Mathlib.MeasureTheory.Function.L2Space

/-! An operator with square-summable images of a deterministic
orthonormal sequence sends a Gaussian expansion to an actual
mean-square convergent Hilbert-space series. The coefficient sequence
is orthonormal in real L², which is the property needed here. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N30_2GaussianSeries

variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A scalar random coefficient times a fixed Hilbert vector, as an
actual element of the probability L² space. -/
def coefficientTerm (ξ : Lp ℝ 2 P) (v : F) : Lp F 2 P :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight v).compLp ξ

/-- The energy of products separates into the coefficient covariance
and the deterministic energy inner product. -/
theorem inner_coefficientTerm (ξ η : Lp ℝ 2 P) (u v : F) :
    ⟪coefficientTerm ξ u,coefficientTerm η v⟫ = ⟪ξ,η⟫ * ⟪u,v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  have h : ∀ᵐ x ∂P, ⟪coefficientTerm ξ u x,coefficientTerm η v x⟫ =
      ⟪ξ x,η x⟫ * ⟪u,v⟫ := by
    filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight u).coeFn_compLp ξ,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v).coeFn_compLp η] with x hx hy
    change ⟪_,_⟫ = _
    rw [show coefficientTerm ξ u x = ξ x • u from hx,
      show coefficientTerm η v x = η x • v from hy,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_eq_re_inner,RCLike.re_to_real]
    simp only [RCLike.inner_apply,conj_trivial]
    ring
  rw [integral_congr_ae h,integral_mul_const]

/-- A pairwise orthogonal square-summable sequence in a complete
Hilbert space is summable, including zero terms. -/
theorem summable_of_pairwise_inner_zero {ι : Type*} {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (a : ι → G)
    (h : ∀ i j, i ≠ j → ⟪a i,a j⟫ = 0) (hs : Summable (fun i => ‖a i‖ ^ 2)) : Summable a := by
  let W (i : ι) := Submodule.span ℝ {a i}
  let w (i : ι) : W i := ⟨a i,Submodule.mem_span_singleton_self _⟩
  have ho : OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ) := by
    intro i j hij u v
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.1 u.2
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.1 v.2
    change ⟪(u : G),(v : G)⟫ = 0
    rw [← hc,← hd,real_inner_smul_left,real_inner_smul_right,h i j hij,mul_zero,mul_zero]
  exact (ho.summable_iff_norm_sq_summable w).2 hs

/-- The actual random series converges in mean square under the
Hilbert--Schmidt bound and normalized orthogonal scalar coefficients. -/
theorem summable_coefficient_series {ι : Type*} {A : E →L[ℝ] F} {v : ι → E}
    (hv : Orthonormal ℝ v) (ξ : ι → Lp ℝ 2 P) (hξ : Orthonormal ℝ ξ)
    {M : ℝ} (hM : 0 ≤ M)
    (hHS : ∀ (m : ℕ) (w : Fin m → E), Orthonormal ℝ w → ∑ i, ‖A (w i)‖ ^ 2 ≤ M) :
    Summable (fun n => coefficientTerm (ξ n) (A (v n))) := by
  apply summable_of_pairwise_inner_zero
  · intro i j hij
    rw [inner_coefficientTerm,hξ.2 hij,zero_mul]
  · have hs := (N30_2FiniteTests.summable_sq_of_uniform hM hHS hv).1
    convert hs using 1
    funext n
    rw [← real_inner_self_eq_norm_sq,inner_coefficientTerm,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,hξ.norm_eq_one n,one_pow,one_mul]

end IGBlueprint.Lib.N30_2GaussianSeries
