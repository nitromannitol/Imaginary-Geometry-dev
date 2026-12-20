import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false
noncomputable section
open Set Complex
namespace IGBlueprint.Lib.N59_2

/-- A reflected real boundary derivative has imaginary part of order
strip height, with the bound supplied by its next complex derivative. -/
theorem imaginary_vertical_bound {G : ℂ→ℂ} {x y M : ℝ}
    (hreal : (G (x:ℂ)).im=0)
    (hd : ∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℂ G ((x:ℂ)+(t*y:ℝ)*I))
    (hM : ∀ t∈Icc (0:ℝ) 1,‖deriv G ((x:ℂ)+(t*y:ℝ)*I)‖≤M) :
    |(G ((x:ℂ)+(y:ℝ)*I)).im|≤M*|y| := by
  let F (t : ℝ) := G ((x:ℂ)+(t*y:ℝ)*I)
  let D (t : ℝ) := deriv G ((x:ℂ)+(t*y:ℝ)*I)*((y:ℂ)*I)
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have hp : HasDerivAt (fun u : ℝ => (x:ℂ)+(u*y:ℝ)*I) ((y:ℂ)*I) t := by
      have hd' := (((hasDerivAt_id t).mul_const y).ofReal_comp.mul_const I).const_add (x:ℂ)
      convert hd' using 1 <;> try rfl <;> try simp only [id_eq,one_mul]
      exact congrArg (fun v : ℝ => (v:ℂ)*I) (one_mul y).symm
    exact (hd t ht).hasDerivAt.comp t hp
  have hB (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖D t‖≤M*|y| := by
    dsimp [D]
    rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM t (Ico_subset_Icc_self ht)) (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hD t ht).hasDerivWithinAt) hB 1 ⟨zero_le_one,le_rfl⟩
  have hs : |(F 1).im|≤‖F 1-F 0‖ := by
    have h := abs_im_le_norm (F 1-F 0)
    simpa [F,sub_im,hreal] using h
  simpa [F] using hs.trans (by simpa using h)

end IGBlueprint.Lib.N59_2
