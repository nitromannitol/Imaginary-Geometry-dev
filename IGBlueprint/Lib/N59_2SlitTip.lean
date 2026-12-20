import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N59_2

/-- A disk centred at the end of a straight slit remains connected after
removing the slit. This is the local connectedness needed for the tip fiber. -/
theorem slit_tip_preconnected {r : ℝ} (hr : 0<r) :
    IsPreconnected (ball (0:ℂ) r \ (Complex.ofReal '' Iic (0:ℝ))) := by
  let p : ℂ := (r/2:ℝ)
  have hp : p∈ball (0:ℂ) r \ (Complex.ofReal '' Iic (0:ℝ)) := by
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff]
      dsimp [p]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<r/2)]
      linarith
    · rintro ⟨x,hx,he⟩
      change x≤0 at hx
      have hh : x=r/2 := Complex.ofReal_injective he
      linarith
  have hstar : StarConvex ℝ p (ball (0:ℂ) r \ (Complex.ofReal '' Iic (0:ℝ))) := by
    intro z hz a b ha hb hab
    refine ⟨(convex_ball (0:ℂ) r) hp.1 hz.1 ha hb hab,?_⟩
    rintro ⟨x,hx,he⟩
    change x≤0 at hx
    have him := congrArg Complex.im he
    have hre := congrArg Complex.re he
    simp only [ofReal_im,add_im,smul_im,ofReal_re,add_re,smul_re] at him hre
    dsimp [p] at him hre
    simp only [ofReal_im,ofReal_re,mul_zero,zero_add] at him hre
    by_cases hb0 : b=0
    · subst b
      have ha1 : a=1 := by linarith
      rw [ha1] at hre
      linarith
    · have hzi : z.im=0 := (mul_eq_zero.1 him.symm).resolve_left hb0
      have hzpos : 0<z.re := by
        by_contra h
        exact hz.2 ⟨z.re,le_of_not_gt h,Complex.ext rfl (by simp [hzi])⟩
      have hbp : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hpos := mul_pos hbp hzpos
      have hnon := mul_nonneg ha (by positivity : 0≤r/2)
      linarith
  exact (hstar.isPathConnected hp).isConnected.isPreconnected

end IGBlueprint.Lib.N59_2
