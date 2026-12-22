import IGBlueprint.Lib.N4_1BVReflect
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N25_6AbsoluteChartLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real ComplexConjugate
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA

/-- Angular derivative of an actual reflected disk access. -/
theorem disk_angular_derivative_at_zero {G : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hG : DifferentiableOn ℂ G (ball 0 r))
    (hGreal : ∀ z∈ball 0 r,z.im=0→‖G z‖=1)
    (hm : MapsTo G (ball 0 r∩H) (ball 0 1))
    (hi : InjOn G (ball 0 r∩H)) :
    ∃ d : ℝ,0<d∧deriv G 0=(d:ℂ)*I*G 0 := by
  have hG0 := hGreal 0 (mem_ball_self hr) (by simp)
  let β := -conj (G 0)
  have hβ : ‖β‖=1 := by simp [β,hG0]
  have hβne : β≠0 := norm_ne_zero_iff.1 (by rw [hβ];norm_num)
  have hβ0 : β*G 0= -1 := by
    change -conj (G 0)*G 0= -1
    rw [neg_mul,mul_comm (conj (G 0)) (G 0),mul_conj',hG0]
    norm_num
  have hβc : ContinuousAt (fun z=>β*G z) 0 :=
    continuousAt_const.mul ((hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt)
  obtain ⟨ε,hε,hεn⟩ := Metric.eventually_nhds_iff.1
    (hβc.tendsto.eventually ((isOpen_ne (x:=(1:ℂ))).mem_nhds (by rw [Set.mem_setOf_eq,hβ0];norm_num)))
  let R := min ε r/2
  have hR : 0<R := by positivity
  have hRr : R<r := by dsimp [R];linarith [min_le_right ε r]
  have hRε : R<ε := by dsimp [R];linarith [min_le_left ε r]
  have hsub : ball (0:ℂ) R⊆ball 0 r := ball_subset_ball hRr.le
  have hN (z : ℂ) (hz : z∈ball 0 R) : β*G z≠1 := hεn (ball_subset_ball hRε.le hz)
  let P := fun z=>cayleyInv (β*G z)
  have hPd : DifferentiableOn ℂ P (ball 0 R) := fun z hz=>
    (DifferentiableAt.comp (g:=cayleyInv) (f:=fun y=>β*G y) z (differentiableAt_cayleyInv (hN z hz))
      ((hG.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).const_mul β)).differentiableWithinAt
  have hP0 : P 0=0 := by simp [P,hβ0,cayleyInv]
  have hPr (z : ℂ) (hz : z∈ball 0 R) (hzi : z.im=0) : (P z).im=0 := by
    have hN' : ‖β*G z‖=1 := by rw [norm_mul,hβ,hGreal z (hsub hz) hzi,mul_one]
    change (cayleyInv (β*G z)).im=0
    rw [im_cayleyInv,hN'];norm_num
  have hPm : MapsTo P (ball 0 R∩H) H := by
    intro z hz
    change cayleyInv (β*G z)∈H
    apply cayleyInv_mem_H
    rw [mem_ball_zero_iff,norm_mul,hβ,one_mul]
    exact mem_ball_zero_iff.1 (hm ⟨hsub hz.1,hz.2⟩)
  have hPi : InjOn P (ball 0 R∩H) := by
    intro x hx y hy he
    have he' := congrArg cayley he
    change cayley (cayleyInv (β*G x))=cayley (cayleyInv (β*G y)) at he'
    rw [cayley_cayleyInv (hN x hx.1),cayley_cayleyInv (hN y hy.1)] at he'
    exact hi ⟨hsub hx.1,hx.2⟩ ⟨hsub hy.1,hy.2⟩ (mul_left_cancel₀ hβne he')
  obtain ⟨a,ha,ha'⟩ := N4_6PositiveReal.reflected_deriv_positive (x:=0) hR
    (by simpa using hPd) (by simpa using hPr)
    (by simpa only [Complex.ofReal_zero] using
      (show MapsTo P (ball 0 R∩QuantumZipper.H) QuantumZipper.H from hPm))
    (by simpa only [Complex.ofReal_zero] using (show InjOn P (ball 0 R∩QuantumZipper.H) from hPi))
  simp only [Complex.ofReal_zero] at ha'
  have hg' := (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt.const_mul β
  have hu := ((hasDerivAt_const (0:ℂ) (1:ℂ)).add hg').const_mul I
  have hv := (hasDerivAt_const (0:ℂ) (1:ℂ)).sub hg'
  have hp := hu.div hv (by simp only [Pi.sub_apply,hβ0];norm_num)
  have hPder : deriv P 0=I*(β*deriv G 0)/2 := by
    convert hp.deriv using 1
    · rfl
    · simp [Pi.sub_apply,Pi.add_apply,hβ0] <;> ring
  have he : β*deriv G 0= -2*I*(a:ℂ) := by
    rw [hPder] at ha'
    apply (mul_left_cancel₀ I_ne_zero)
    linear_combination 2*ha' + 2*(a:ℂ)*Complex.I_sq
  refine ⟨2*a,by positivity,?_⟩
  apply mul_left_cancel₀ hβne
  rw [he]
  push_cast
  symm
  calc β*(2*(a:ℂ)*I*G 0)=(2*(a:ℂ)*I)*(β*G 0) := by ring
    _ = -2*I*(a:ℂ) := by rw [hβ0];ring

/-- A univalent map into the disk with unit-modulus boundary limits
reflects across the launch interval, with positive angular derivative.
The phase at the launch is supplied by the actual initiated tip. -/
theorem round_launch_reflection {g : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hg : DifferentiableOn ℂ g (ball 0 r∩H)) (hi : InjOn g (ball 0 r∩H))
    (hm : MapsTo g (ball 0 r∩H) (ball 0 1))
    (hne : ∀ z∈ball 0 r∩H,g z≠0)
    (hlim : ∀ t : ℝ,(t:ℂ)∈ball 0 r→Tendsto (fun z=>‖g z‖) (𝓝[H] (t:ℂ)) (𝓝 1)) :
    ∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball 0 r) ∧ EqOn G g (ball 0 r∩H) ∧
      (∀ z∈ball 0 r,z.im=0→‖G z‖=1) ∧
      ∃ d : ℝ,0<d ∧ deriv G 0=(d:ℂ)*I*G 0 := by
  obtain ⟨G,hG,hGe,hGreal⟩ := N4_1BVReflect.disk_extension_of_norm_limit (x:=0) hr
    (by simpa only [Complex.ofReal_zero] using (show DifferentiableOn ℂ g (ball 0 r∩QuantumZipper.H) from hg))
    (by simpa only [Complex.ofReal_zero] using (show ∀ z∈ball (0:ℂ) r∩QuantumZipper.H,g z≠0 from hne))
    (by simpa only [Complex.ofReal_zero] using (show ∀ t : ℝ,(t:ℂ)∈ball (0:ℂ) r→
      Tendsto (fun z=>‖g z‖) (𝓝[QuantumZipper.H] (t:ℂ)) (𝓝 1) from hlim))
  simp only [Complex.ofReal_zero] at hG hGe hGreal
  have hm' := hm.congr hGe.symm
  have hi' := hi.congr hGe.symm
  obtain ⟨d,hd,he⟩:=disk_angular_derivative_at_zero hr hG hGreal hm' hi'
  exact ⟨G,hG,hGe,hGreal,d,hd,he⟩

end IGBlueprint.Lib.N25_6
