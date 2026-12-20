import IGBlueprint.Lib.N28_3MobiusBank
import IGBlueprint.Lib.N59_2DeckArgument

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2
open N4_2 N4_5X N5_3LiftDivide

/-- The real derivative lift of a Möbius map, normalized on the component
of its real boundary containing the given finite regular point. -/
theorem mobius_normalized_argument {a b c d x : ℝ}
    (hdet : 0<a*d-b*c) (hx : c*x+d≠0) :
    let D (z : ℂ) := ((c:ℂ)*z+d)/((c*x+d:ℝ):ℂ)
    let α (z : ℂ) := -2*(D z).arg
    Lift H (realMobius a b c d) α ∧
      ∀ y : ℝ, 0<(c*y+d)/(c*x+d) →
        Tendsto α (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro D α
  have hxC : ((c*x+d:ℝ):ℂ)≠0 := by exact_mod_cast hx
  have hD (z : ℂ) (hz : z∈H) : D z≠0 := div_ne_zero (realMobius_denom_ne_zero hdet hz) hxC
  have hcont : Continuous D := by dsimp [D]; fun_prop
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z hz
    have harg : ContinuousAt Complex.arg (D z) := by
      by_cases hc : c=0
      · have he : D z=1 := by dsimp [D]; simp [hc,show d≠0 by simpa [hc] using hx]
        rw [he]
        exact continuousAt_arg (Or.inl (by simp))
      · apply continuousAt_arg
        right
        have him : (D z).im=(c*z.im)/(c*x+d) := by
          dsimp [D]
          rw [div_ofReal_im]
          simp [mul_im]
        rw [him]
        exact div_ne_zero (mul_ne_zero hc (ne_of_gt (show 0<z.im from hz))) hx
    exact (continuousAt_const.mul (harg.comp hcont.continuousAt)).continuousWithinAt
  · intro z hz
    rw [(N28_3.hasDerivAt_realMobius (realMobius_denom_ne_zero hdet hz)).deriv]
    have hd := argOf_arg (hD z hz)
    have hsq := argOf_mul hd hd
    rw [←pow_two] at hsq
    have hp : 0<(a*d-b*c)/(c*x+d)^2 := div_pos hdet (sq_pos_of_ne_zero hx)
    have h := argOf_quotient (argOf_pos hp) hsq
    have he : (((((a*d-b*c)/(c*x+d)^2:ℝ):ℂ))/(D z)^2) =
        ((a:ℂ)*d-b*c)/((c:ℂ)*z+d)^2 := by
      dsimp [D]
      push_cast
      have hxC' : (c:ℂ)*x+d≠0 := by exact_mod_cast hx
      field_simp [hxC,hxC',realMobius_denom_ne_zero hdet hz] <;> ring
    rw [he] at h
    convert h using 1 <;> dsimp [α] <;> ring
  · intro y hy
    have hDy : D y=(((c*y+d)/(c*x+d):ℝ):ℂ) := by dsimp [D]; push_cast; rfl
    have harg : ContinuousAt Complex.arg (D y) := continuousAt_arg (Or.inl (by change 0<(D y).re; rw [hDy,ofReal_re]; exact hy))
    have hzero : (D y).arg=0 := by rw [hDy,Complex.arg_ofReal_of_nonneg hy.le]
    have h := (harg.comp hcont.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[H] (y:ℂ)≤𝓝 (y:ℂ))
    have hh := (tendsto_const_nhds (x:=(-2:ℝ))).mul h
    simpa only [α,hzero,mul_zero,Function.comp_apply] using hh

end IGBlueprint.Lib.N59_2
