import IGBlueprint.Lib.N4_1Refl
import Mathlib.Analysis.Complex.Convex
import InteractingSLE.Spec.Analysis.SchwarzHarmonic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! Reflection into the round disk from boundary limits of the modulus alone. This is the
local rectification of the corridor in the Riemann coordinate of an enlarged domain. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N4_1BVReflect

open QuantumZipper (H)
open InteractingSLE.Analysis.SchwarzHarmonic

/-- A nonvanishing holomorphic map on a real half-ball whose modulus tends to one on
the diameter extends holomorphically to the full ball and maps the diameter to the circle. -/
theorem disk_extension_of_norm_limit {g : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball (x : ℂ) r ∩ H))
    (hn : ∀ z ∈ ball (x : ℂ) r ∩ H, g z ≠ 0)
    (hlim : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r →
      Tendsto (fun z => ‖g z‖) (𝓝[H] (t : ℂ)) (𝓝 1)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x : ℂ) r) ∧
      EqOn G g (ball (x : ℂ) r ∩ H) ∧
      ∀ z ∈ ball (x : ℂ) r, z.im = 0 → ‖G z‖ = 1 := by
  let B := ball (x : ℂ) r
  let D := B ∩ H
  have hDo : IsOpen D := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  let u := fun z => Real.log ‖g z‖
  have hu : InnerProductSpace.HarmonicOnNhd u D := fun z hz =>
    (hg.analyticAt (hDo.mem_nhds hz)).harmonicAt_log_norm (hn z hz)
  have hconj (z : ℂ) (hz : z ∈ B) : conj z ∈ B := by
    rw [mem_ball,← conj_ofReal x,dist_conj_conj]
    exact hz
  have huL (t : ℝ) (ht : (t : ℂ) ∈ B) : Tendsto u (𝓝[D] (t : ℂ)) (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp (hlim t ht)
    rw [Real.log_one] at h
    exact h.mono_left (nhdsWithin_mono _ inter_subset_right)
  have ho := harmonicOnNhd_oddExtension isOpen_ball hconj hu huL
  obtain ⟨F,hF,hRe⟩ := ho.exists_analyticOnNhd_ball_re_eq
  have hFr (z : ℂ) (hz : z ∈ D) : (F z).re = Real.log ‖g z‖ :=
    (hRe hz.1).trans (oddExtension_of_pos hz.2)
  let q := fun z => g z / exp (F z)
  have hq : DifferentiableOn ℂ q D := hg.div (hF.differentiableOn.mono inter_subset_left).cexp
    (fun z hz => exp_ne_zero _)
  have hqn (z : ℂ) (hz : z ∈ D) : ‖q z‖ = 1 := by
    change ‖g z / exp (F z)‖ = 1
    rw [norm_div,norm_exp,hFr z hz,Real.exp_log (norm_pos_iff.2 (hn z hz)),
      div_self (norm_ne_zero_iff.2 (hn z hz))]
  let z₀ := (x : ℂ) + ((r/2 : ℝ) : ℂ)*I
  have hz₀ : z₀ ∈ D := by
    refine ⟨?_,?_⟩
    · change dist ((x : ℂ) + ((r/2 : ℝ) : ℂ)*I) (x : ℂ) < r
      rw [Complex.dist_eq,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,norm_real,
        Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r/2)]
      linarith
    · change 0 < z₀.im
      simp [z₀,show 0 < r/2 by linarith]
  have hDc : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hmax : IsMaxOn (norm ∘ q) D z₀ := isMaxOn_iff.2 fun z hz => by
    simp only [Function.comp_apply,hqn z hz,hqn z₀ hz₀,le_rfl]
  have hqconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hDc.isPreconnected hDo hq hz₀ hmax
  let G := fun z => q z₀ * exp (F z)
  refine ⟨G,hF.differentiableOn.cexp.const_mul _,?_,?_⟩
  · intro z hz
    have h := hqconst hz
    change g z / exp (F z) = q z₀ at h
    exact ((div_eq_iff (exp_ne_zero (F z))).1 h).symm
  · intro z hz hzi
    have hzre : (F z).re = 0 := (hRe hz).trans (oddExtension_of_im_eq_zero hzi)
    change ‖q z₀ * exp (F z)‖ = 1
    rw [norm_mul,hqn z₀ hz₀,norm_exp,hzre,Real.exp_zero,one_mul]

end IGBlueprint.Lib.N4_1BVReflect
