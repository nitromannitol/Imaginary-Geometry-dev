import IGBlueprint.Lib.N28_2ChartDiagonalBank
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The imaginary part of a single-valued holomorphic correction
has the same circular mean on both boundaries of an annulus.
If its outer value is an integer number of turns and its inner
value is smaller than a half-turn, the actual outer deck is zero. -/
theorem annular_deck_zero {r : ℝ} (hr : 0<r) (hr1 : r<1) {G : ℂ→ℂ}
    (hC : ContinuousOn G (closedBall 0 1 \ ball 0 r))
    (hD : ∀ z∈ball 0 1 \ closedBall 0 r,DifferentiableAt ℂ G z)
    (hInner : ∀ z∈sphere 0 r,|(G z).im|≤π)
    (hOuter : ∀ z∈sphere 0 1,∃ n : ℤ,(G z).im=n*fullTurn) :
    ∀ z∈sphere 0 1,(G z).im=0 := by
  have hAnn (ρ : ℝ) (hρ : r≤ρ) (hρ1 : ρ≤1) : sphere (0:ℂ) ρ⊆closedBall 0 1 \ ball 0 r := by
    intro z hz
    have h := Metric.mem_sphere.1 hz
    exact ⟨Metric.mem_closedBall.2 (h.trans_le hρ1),fun h' =>
      (not_lt_of_ge hρ) (by simpa [h] using Metric.mem_ball.1 h')⟩
  have hin := hC.mono (hAnn r le_rfl hr1.le)
  have hout := hC.mono (hAnn 1 hr1.le le_rfl)
  have hAvg : Real.circleAverage G 0 1=Real.circleAverage G 0 r := by
    rw [Real.circleAverage_eq_circleIntegral one_ne_zero,Real.circleAverage_eq_circleIntegral hr.ne']
    rw [Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      hr hr1.le (Set.countable_empty) hC (fun z hz=>hD z hz.1)]
  have hInI := hin.circleIntegrable hr.le
  have hOutI := hout.circleIntegrable zero_le_one
  have hImAvg : Real.circleAverage (fun z=>(G z).im) 0 1=
      Real.circleAverage (fun z=>(G z).im) 0 r := by
    rw [show (fun z=>(G z).im)=Complex.imCLM∘G from rfl,
      Complex.imCLM.circleAverage_comp_comm hOutI,Complex.imCLM.circleAverage_comp_comm hInI,hAvg]
  have h1 : (1:ℂ)∈sphere 0 1 := by simp [Metric.mem_sphere,dist_eq_norm]
  obtain ⟨n,hn⟩ := hOuter 1 h1
  have hConn : IsPreconnected (sphere (0:ℂ) 1) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex];norm_num) 0 zero_le_one).isPreconnected
  have hConst (z : ℂ) (hz : z∈sphere 0 1) : (G z).im=n*fullTurn :=
    (connected_turn_constant hConn (Complex.continuous_im.comp_continuousOn hout) hOuter hz h1).trans hn
  have he : Real.circleAverage (fun z=>(G z).im) 0 1=(n:ℝ)*fullTurn :=
    Real.circleAverage_const_on_circle (by simpa using hConst)
  have hImI := (Complex.continuous_im.comp_continuousOn hin).circleIntegrable hr.le
  have hi : Real.circleAverage (fun z=>(G z).im) 0 r≤π :=
    Real.circleAverage_mono_on_of_le_circle hImI (fun z hz=>(le_abs_self _).trans (hInner z (by simpa [abs_of_pos hr] using hz)))
  have hlo : -π≤Real.circleAverage (fun z=>(G z).im) 0 r := by
    have h := Real.circleAverage_mono (f₁:=fun _=> -π) (f₂:=fun z=>(G z).im)
      (continuous_const.continuousOn.circleIntegrable hr.le) hImI (fun z hz=>
        (neg_le_neg (hInner z (by simpa [abs_of_pos hr] using hz))).trans (neg_abs_le _))
    rwa [Real.circleAverage_const] at h
  rw [he] at hImAvg
  have hn0 : n=0 := by
    by_contra hne
    have hN : (1:ℝ)≤|(n:ℝ)| := by rw [←Int.cast_abs];exact_mod_cast Int.one_le_abs hne
    have hAbs : |(n:ℝ)*fullTurn|≤π := abs_le.2 ⟨by linarith,by linarith⟩
    rw [abs_mul,abs_of_pos (show 0<fullTurn by unfold fullTurn;positivity)] at hAbs
    unfold fullTurn at hAbs
    nlinarith [Real.pi_pos]
  intro z hz
  simp [hConst z hz,hn0]

end IGBlueprint.Lib.N28_2
