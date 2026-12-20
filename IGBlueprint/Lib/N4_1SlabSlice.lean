import IGBlueprint.Lib.N4_1SlabStop

/-! Spatial derivatives of the actual real driver chart, uniformly
on the rescaled collar. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

def position (q : ℝ) (t : ℝ≥0) : ℝ := p.w (cut T t) / Real.sqrt q

def slice (q : ℝ) (t : ℝ≥0) (z : ℝ) : ℝ :=
  ((p.f (cut T t) (Real.sqrt q*z : ℝ)).re - p.W 0) / Real.sqrt q

def d1 (q : ℝ) (t : ℝ≥0) (z : ℝ) : ℝ :=
  (deriv (p.f (cut T t)) (Real.sqrt q*z : ℝ)).re

def d2 (q : ℝ) (t : ℝ≥0) (z : ℝ) : ℝ :=
  Real.sqrt q * (deriv (deriv (p.f (cut T t))) (Real.sqrt q*z : ℝ)).re / 2

def d3 (q : ℝ) (t : ℝ≥0) (z : ℝ) : ℝ :=
  Real.sqrt q ^ 2 * (deriv (deriv (deriv (p.f (cut T t)))) (Real.sqrt q*z : ℝ)).re / 2

theorem position_cancel {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    Real.sqrt q * p.position q t = p.w (cut T t) := by
  rw [position,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne']

theorem position_mem {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    p.position q t ∈ Icc (p.left / Real.sqrt q) (p.right / Real.sqrt q) :=
  ⟨div_le_div_of_nonneg_right (p.driver (cut_mem T t)).1 (Real.sqrt_nonneg _),
   div_le_div_of_nonneg_right (p.driver (cut_mem T t)).2 (Real.sqrt_nonneg _)⟩

theorem derivatives {q C : ℝ} (hq : 0 < q)
    (h3 : ∀ u ∈ Icc 0 (T : ℝ), ∀ x ∈ Icc p.left p.right,
      |q * (deriv (deriv (deriv (p.f u))) (x : ℂ)).re / 2| ≤ C)
    (t : ℝ≥0) (z : ℝ) (hz : z ∈ Icc (p.left / Real.sqrt q) (p.right / Real.sqrt q)) :
    HasDerivAt (p.slice q t) (p.d1 q t z) z ∧
      HasDerivAt (p.d1 q t) (2*p.d2 q t z) z ∧
      HasDerivAt (p.d2 q t) (p.d3 q t z) z ∧ |p.d3 q t z| ≤ C := by
  have hk := Real.sqrt_pos.mpr hq
  have hx : Real.sqrt q*z ∈ Icc p.left p.right := by
    rw [mul_comm]
    exact ⟨(div_le_iff₀ hk).mp hz.1,(le_div_iff₀ hk).mp hz.2⟩
  have he := scaled_slice_derivatives p.opened (p.hol _ (cut_mem T t)) hk (p.W 0) z (p.interior _ hx)
  refine ⟨he.1,he.2.1,he.2.2,?_⟩
  rw [d3,Real.sq_sqrt hq.le]
  exact h3 _ (cut_mem T t) _ hx

theorem slice_eq {q : ℝ} (hq : 0 < q) (t v : ℝ≥0) :
    p.slice q t (p.position q v) =
      ((p.f (cut T t) (p.w (cut T v))).re - p.W 0) / Real.sqrt q := by
  rw [slice,p.position_cancel hq]

theorem slice_diagonal {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    p.slice q t (p.position q t) = (p.W (p.s (cut T t)) - p.W 0) / Real.sqrt q := by
  rw [p.slice_eq hq,p.mapped _ (cut_mem T t),Complex.ofReal_re]

end IGBlueprint.Lib.N4_1.SharedSlab
