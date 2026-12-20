import IGBlueprint.Lib.N4_1BVReflect
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H)
open InteractingSLE.Analysis.SchwarzHarmonic

/-- A holomorphic upper access with vanishing imaginary boundary limits
extends across the real diameter. The real boundary values themselves
need not be known in advance. -/
theorem reflection_of_im_limit {P : ℂ → ℂ} {x r : ℝ} (hr : 0<r)
    (hd : DifferentiableOn ℂ P (ball (x:ℂ) r ∩ H))
    (hlim : ∀ y : ℝ,(y:ℂ)∈ball (x:ℂ) r →
      Tendsto (fun z=>(P z).im) (𝓝[H] (y:ℂ)) (𝓝 0)) :
    ∃ G : ℂ → ℂ,DifferentiableOn ℂ G (ball (x:ℂ) r) ∧
      EqOn G P (ball (x:ℂ) r ∩ H) ∧
      ∀ z∈ball (x:ℂ) r,z.im=0 → (G z).im=0 := by
  let B := ball (x:ℂ) r
  let D := B∩H
  have hDo : IsOpen D := isOpen_ball.inter QuantumZipper.isOpen_H
  have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  let u := fun z=>(P z).im
  have hu : InnerProductSpace.HarmonicOnNhd u D := fun z hz=>
    (hd.analyticAt (hDo.mem_nhds hz)).harmonicAt_im
  have hconj (z : ℂ) (hz : z∈B) : conj z∈B := by
    rw [mem_ball,←conj_ofReal x,dist_conj_conj]
    exact hz
  have huL (y : ℝ) (hy : (y:ℂ)∈B) : Tendsto u (𝓝[D] (y:ℂ)) (𝓝 0) :=
    (hlim y hy).mono_left (nhdsWithin_mono _ inter_subset_right)
  have ho := harmonicOnNhd_oddExtension isOpen_ball hconj hu huL
  obtain ⟨F,hF,hRe⟩ := ho.exists_analyticOnNhd_ball_re_eq
  have hFr (z : ℂ) (hz : z∈D) : (F z).re=(P z).im :=
    (hRe hz.1).trans (oddExtension_of_pos hz.2)
  let Q (z : ℂ) := P z-I*F z
  have hQ : DifferentiableOn ℂ Q D := hd.sub ((hF.differentiableOn.mono inter_subset_left).const_mul _)
  have hQi (z : ℂ) (hz : z∈D) : (Q z).im=0 := by
    simp [Q,mul_im,hFr z hz]
  let R (z : ℂ) := exp (I*Q z)
  have hRd := (hQ.const_mul I).cexp
  have hRn (z : ℂ) (hz : z∈D) : ‖R z‖=1 := by
    simp [R,norm_exp,mul_re,hQi z hz]
  let z₀ := (x:ℂ)+((r/2:ℝ):ℂ)*I
  have hz₀ : z₀∈D := by
    refine ⟨?_,?_⟩
    · change dist z₀ (x:ℂ)<r
      rw [Complex.dist_eq,show z₀-(x:ℂ)=((r/2:ℝ):ℂ)*I by simp [z₀],norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
    · change 0<z₀.im
      simp [z₀,show 0<r/2 by positivity]
  have hmax : IsMaxOn (norm ∘ R) D z₀ := isMaxOn_iff.mpr fun z hz=>by simp [hRn z hz,hRn z₀ hz₀]
  have he := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hDc hDo hRd hz₀ hmax
  have hQ0 : EqOn (deriv Q) (deriv (fun _ : ℂ=>Q z₀)) D := by
    intro z hz
    have h := he.deriv hDo hz
    have hD := (((hQ.differentiableAt (hDo.mem_nhds hz)).hasDerivAt.const_mul I).cexp).deriv
    change deriv R z=deriv (fun _ : ℂ=>R z₀) z at h
    rw [deriv_const] at h
    change deriv (fun z=>exp (I*Q z)) z=0 at h
    rw [hD] at h
    rw [deriv_const]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (exp_ne_zero _))).resolve_left I_ne_zero
  have hconst := hDo.eqOn_of_deriv_eq hDc hQ (differentiableOn_const (Q z₀)) hQ0 hz₀ rfl
  let G (z : ℂ) := I*F z+Q z₀
  refine ⟨G,(hF.differentiableOn.const_mul I).add_const _,?_,?_⟩
  · intro z hz
    change I*F z+Q z₀=P z
    have h := hconst hz
    change P z-I*F z=Q z₀ at h
    rw [←h]; ring
  · intro z hz hzi
    change (I*F z+Q z₀).im=0
    simp [mul_im,hRe hz,oddExtension_of_im_eq_zero hzi,hQi z₀ hz₀]

end IGBlueprint.Lib.N62_4
