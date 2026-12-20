import IGBlueprint.Lib.N59_2VerticalImaginary
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
noncomputable section
open Set Complex
namespace IGBlueprint.Lib.N59_2

/-- A bound on the complex derivative controls displacement from the real
base along a vertical segment. -/
theorem vertical_image_distance_bound {G : ℂ→ℂ} {x y M : ℝ}
    (hd : ∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℂ G ((x:ℂ)+(t*y:ℝ)*I))
    (hM : ∀ t∈Icc (0:ℝ) 1,‖deriv G ((x:ℂ)+(t*y:ℝ)*I)‖≤M) :
    ‖G ((x:ℂ)+(y:ℝ)*I)-G (x:ℂ)‖≤M*|y| := by
  let F (t : ℝ) := G ((x:ℂ)+(t*y:ℝ)*I)
  let D (t : ℝ) := deriv G ((x:ℂ)+(t*y:ℝ)*I)*((y:ℂ)*I)
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have hp : HasDerivAt (fun u : ℝ => (x:ℂ)+(u*y:ℝ)*I) ((y:ℂ)*I) t := by
      have hh := (((hasDerivAt_id t).mul_const y).ofReal_comp.mul_const I).const_add (x:ℂ)
      convert hh using 1 <;> try rfl <;> try simp only [id_eq,one_mul]
      exact congrArg (fun v : ℝ => (v:ℂ)*I) (one_mul y).symm
    exact (hd t ht).hasDerivAt.comp t hp
  have hB (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖D t‖≤M*|y| := by
    dsimp [D]
    rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM t (Ico_subset_Icc_self ht)) (abs_nonneg _)
  simpa [F] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hD t ht).hasDerivWithinAt) hB 1 ⟨zero_le_one,le_rfl⟩

/-- A real chart with positive real derivative on a short vertical
segment maps its height between the corresponding linear bounds. -/
theorem vertical_image_height_bounds {G : ℂ→ℂ} {x y m M : ℝ} (hy : 0≤y)
    (hreal : (G (x:ℂ)).im=0)
    (hd : ∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℂ G ((x:ℂ)+(t*y:ℝ)*I))
    (hb : ∀ t∈Icc (0:ℝ) 1,m≤(deriv G ((x:ℂ)+(t*y:ℝ)*I)).re ∧
      (deriv G ((x:ℂ)+(t*y:ℝ)*I)).re≤M) :
    m*y≤(G ((x:ℂ)+(y:ℝ)*I)).im ∧ (G ((x:ℂ)+(y:ℝ)*I)).im≤M*y := by
  let f (t : ℝ) := (G ((x:ℂ)+(t*y:ℝ)*I)).im
  have hder (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt f ((deriv G ((x:ℂ)+(t*y:ℝ)*I)).re*y) t := by
    have hp : HasDerivAt (fun u : ℝ => (x:ℂ)+(u*y:ℝ)*I) ((y:ℂ)*I) t := by
      have h := (((hasDerivAt_id t).mul_const y).ofReal_comp.mul_const I).const_add (x:ℂ)
      convert h using 1 <;> try rfl <;> try simp only [id_eq,one_mul]
      exact congrArg (fun v : ℝ => (v:ℂ)*I) (one_mul y).symm
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hd t ht).hasDerivAt.comp t hp)
    have h' : HasDerivAt f ((deriv G ((x:ℂ)+(t*y:ℝ)*I)*((y:ℂ)*I)).im) t := h
    simpa [mul_assoc,mul_im,mul_re] using h'
  have hfc : ContinuousOn f (Icc 0 1) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f zero_lt_one hfc
    (fun t ht => (hder t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have h := hder t (Ioo_subset_Icc_self ht)
  rw [h.deriv] at he
  have he' : (deriv G ((x:ℂ)+(t*y:ℝ)*I)).re*y = (G ((x:ℂ)+(y:ℝ)*I)).im := by
    simpa [f,hreal] using he
  rw [←he']
  exact ⟨mul_le_mul_of_nonneg_right (hb t (Ioo_subset_Icc_self ht)).1 hy,
    mul_le_mul_of_nonneg_right (hb t (Ioo_subset_Icc_self ht)).2 hy⟩

end IGBlueprint.Lib.N59_2
