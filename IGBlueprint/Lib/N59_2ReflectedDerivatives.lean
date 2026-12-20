import IGBlueprint.Lib.N59_2VerticalBounds
import IGBlueprint.Lib.N59_2VerticalImaginary
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ContDiff
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- Every complex derivative of a reflected holomorphic function is
again reflected on the same real-centered disk. -/
theorem iteratedDeriv_reflected {F : ℂ→ℂ} {x ε : ℝ}
    (hF : ∀ z∈ball (x:ℂ) ε,F (conj z)=conj (F z)) (n : ℕ) :
    ∀ z∈ball (x:ℂ) ε,iteratedDeriv n F (conj z)=conj (iteratedDeriv n F z) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    intro z hz
    let f := iteratedDeriv n F
    have he : (conj ∘ f ∘ conj) =ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_ball.eventually_mem hz] with w hw
      simp only [Function.comp_apply]
      change conj (iteratedDeriv n F (conj w)) = iteratedDeriv n F w
      rw [ih w hw,conj_conj]
    have hh := he.deriv_eq
    rw [deriv_conj_conj] at hh
    rw [iteratedDeriv_succ]
    change deriv f (conj z)=conj (deriv f z)
    have hh' := congrArg conj hh
    simpa only [Function.comp_apply,conj_conj] using hh'

/-- Uniform derivative bounds for a reflected chart on any compact set
containing the relevant vertical segments. -/
theorem reflected_rescaled_derivative_uniform {F : ℂ→ℂ} {x ε : ℝ}
    (hF : DifferentiableOn ℂ F (ball (x:ℂ) ε))
    (href : ∀ z∈ball (x:ℂ) ε,F (conj z)=conj (F z))
    {L K : Set ℂ} (hL : IsCompact L) (hK : IsCompact K)
    (hKb : K⊆ball (x:ℂ) ε) {r₀ : ℝ} (hr₀ : r₀≤1)
    (hvert : ∀ r∈Ioc 0 r₀,∀ z∈L,∀ t∈Icc (0:ℝ) 1,
      (z.re:ℂ)+(t*(r*z.im):ℝ)*I∈K) (n : ℕ) :
    ∃ M : ℝ,0≤M ∧ ∀ (r : ℝ) (hr : r∈Ioc 0 r₀),∀ z∈L,
      ‖iteratedFDeriv ℝ n (fun w => verticalScale r⁻¹ (inv_ne_zero hr.1.ne') (F (verticalScale r hr.1.ne' w))) z‖≤M := by
  have hd (j : ℕ) : DifferentiableOn ℂ (iteratedDeriv j F) (ball (x:ℂ) ε) := by
    induction j with
    | zero => simpa using hF
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn ((hd n).continuousOn.mono hKb)).isBounded.exists_norm_le
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn ((hd (n+1)).continuousOn.mono hKb)).isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := hL.isBounded.exists_norm_le
  let A := max 0 (max B C)
  have hA : 0≤A := le_max_left _ _
  refine ⟨(2:ℝ)^n*A*(1+max D 0),by positivity,?_⟩
  intro r hr z hz
  have hh : verticalScale r hr.1.ne' z=(z.re:ℂ)+(r*z.im:ℝ)*I := by apply Complex.ext <;> simp
  have hzK : verticalScale r hr.1.ne' z∈K := by rw [hh]; simpa using hvert r hr z hz 1 unitInterval.one_mem
  have hz0 : (z.re:ℂ)∈K := by simpa using hvert r hr z hz 0 unitInterval.zero_mem
  have hreal : (iteratedDeriv n F (z.re:ℂ)).im=0 := by
    have he := iteratedDeriv_reflected href n _ (hKb hz0)
    simp only [conj_ofReal] at he
    have hi := congrArg Complex.im he
    simp only [conj_im] at hi
    linarith
  have him := imaginary_vertical_bound (G:=iteratedDeriv n F) (x:=z.re) (y:=r*z.im) (M:=A) hreal
    (fun t ht => (hd n _ (hKb (hvert r hr z hz t ht))).differentiableAt (isOpen_ball.mem_nhds (hKb (hvert r hr z hz t ht))))
    (fun t ht => by rw [←iteratedDeriv_succ]; exact (hC _ (mem_image_of_mem _ (hvert r hr z hz t ht))).trans (le_max_right B C |>.trans (le_max_right 0 _)))
  have him' : |(iteratedDeriv n F (verticalScale r hr.1.ne' z)).im|≤r*A*|z.im| := by
    rw [hh]
    rw [abs_mul,abs_of_pos hr.1] at him
    nlinarith [him]
  have hnorm : ‖iteratedDeriv n F (verticalScale r hr.1.ne' z)‖≤A :=
    (hB _ (mem_image_of_mem _ hzK)).trans ((le_max_left B C).trans (le_max_right 0 _))
  have hF' : ContDiffAt ℂ n F (verticalScale r hr.1.ne' z) :=
    ((hF.analyticOnNhd isOpen_ball) _ (hKb hzK)).contDiffAt
  have hbound := rescaled_chart_derivative_bound hr.1 (hr.2.trans hr₀) hA z n hF' hnorm him'
  exact hbound.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_im_le_norm z).trans ((hD z hz).trans (le_max_left D 0))]) (by positivity))

end IGBlueprint.Lib.N59_2
