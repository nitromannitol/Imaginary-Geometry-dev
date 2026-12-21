import IGBlueprint.Lib.N28_2ActualClosureSecants

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior N27_5AccessSecantLimit

/-- Extend the same analytic exterior logarithm continuously to all
imaginary-axis accesses of the actual closed reciprocal chart.
Its exponential is the physical chart itself at every access. -/
theorem closure_exterior_extended {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) :
    let G := extendFrom RightHalf (Psi a s)
    ContinuousOn G (closure RightHalf) ∧ EqOn G (Psi a s) RightHalf ∧
      (∀ t : ℝ,G (-(t:ℂ)*Complex.I)=
        (s:ℂ)+bdLog s (a.inv s) (cis t)-(t:ℂ)*Complex.I) ∧
      ∀ z∈closure RightHalf,pt (Complex.exp (G z))=a.inv s (pt (Complex.exp (-z))) := by
  let G := extendFrom RightHalf (Psi a s)
  have hf := ((hg.2.2.2 s le_rfl).2.1).1
  have hcl : closure RightHalf⊆{z : ℂ|0≤z.re} :=
    closure_minimal (fun _ hz=>hz.le) (isClosed_le continuous_const Complex.continuous_re)
  have hIm (z : ℂ) (hz : z.re=0) : -((-z.im):ℂ)*Complex.I=z := by
    apply Complex.ext <;> simp [hz,Complex.mul_re,Complex.mul_im]
  have hLim (z : ℂ) (hz : z∈closure RightHalf) : ∃ b,
      Tendsto (Psi a s) (𝓝[RightHalf] z) (𝓝 b) := by
    rcases (hcl hz).eq_or_lt with he|hp
    · have h := closure_exterior_log_limit hg hc (-z.im)
      rw [hIm z he.symm] at h
      exact ⟨_,h⟩
    · exact ⟨_,(differentiableOn_Psi hf z hp).continuousWithinAt.tendsto⟩
  have hGc : ContinuousOn G (closure RightHalf) := continuousOn_extendFrom Subset.rfl hLim
  have hG : EqOn G (Psi a s) RightHalf := extendFrom_extends (differentiableOn_Psi hf).continuousOn
  have hB (t : ℝ) : G (-(t:ℂ)*Complex.I)=
      (s:ℂ)+bdLog s (a.inv s) (cis t)-(t:ℂ)*Complex.I :=
    extendFrom_eq (right_boundary_mem_closure (by simp [Complex.mul_re])) (closure_exterior_log_limit hg hc t)
  refine ⟨hGc,hG,hB,?_⟩
  intro z hz
  rcases (hcl hz).eq_or_lt with he|hp
  · let t := -z.im
    have hz' : -((t:ℝ):ℂ)*Complex.I=z := hIm _ he.symm
    rw [←hz',hB]
    obtain ⟨_,hExp,_⟩ := closure_circle_log_spec hg hc
    rw [hExp]
    have he' : Complex.exp (-(-((t:ℝ):ℂ)*Complex.I))=cis t := by simp [cis,neg_mul]
    rw [he']
    have hqim : a.inv s (pt (cis t))∈pt '' (a.η '' Icc u s) := by
      rw [←closure_chart_circle hg hc]
      exact mem_image_of_mem _ (mem_image_of_mem _ (SectorSeparation.cis_mem_circle t))
    obtain ⟨w,_,hw⟩ := hqim
    rw [←hw,value_pt]
  · rw [hG hp,exp_Psi hf hp,chart_spec hf (exp_neg_mem hp)]

end IGBlueprint.Lib.N28_2
