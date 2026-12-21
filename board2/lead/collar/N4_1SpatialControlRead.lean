import IGBlueprint.Lib.N4_1ChartVelocity
import InteractingSLE.Spec.ZhanGT4.FrozenMeas

/-! The spatial controls for a compact reflected chart are measurable
from real chart reads. The velocity uses the analytic diagonal value
at a collision, and the third derivative is read along real steps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

theorem measurable_chartVelocity_real {Ω : Type} [MeasurableSpace Ω] {G : Set Ω}
    (hG : MeasurableSet G) {f : Ω → ℂ → ℂ} {w : Ω → ℝ} (x : ℝ)
    (hw : Measurable (G.indicator w))
    (hfW : Measurable (G.indicator fun ω => f ω (w ω : ℂ)))
    (hfX : Measurable (G.indicator fun ω => f ω (x : ℂ)))
    (hDW : Measurable (G.indicator fun ω => deriv (f ω) (w ω : ℂ)))
    (hDX : Measurable (G.indicator fun ω => deriv (f ω) (x : ℂ)))
    (hDD : Measurable (G.indicator fun ω => deriv (deriv (f ω)) (w ω : ℂ)))
    (hlocal : ∀ ω ∈ G, ∃ r > 0, DifferentiableOn ℂ (f ω) (ball (w ω : ℂ) r))
    (hn : ∀ ω ∈ G, deriv (f ω) (w ω : ℂ) ≠ 0)
    (hi : ∀ ω ∈ G, w ω ≠ x → f ω (w ω : ℂ) ≠ f ω (x : ℂ)) :
    Measurable (G.indicator fun ω => chartVelocity (f ω) (w ω : ℂ) (x : ℂ)) := by
  classical
  let W := G.indicator w
  let U := G.indicator fun ω => f ω (w ω : ℂ)
  let V := G.indicator fun ω => f ω (x : ℂ)
  let A := G.indicator fun ω => deriv (f ω) (w ω : ℂ)
  let C := G.indicator fun ω => deriv (f ω) (x : ℂ)
  let D := G.indicator fun ω => deriv (deriv (f ω)) (w ω : ℂ)
  have he : MeasurableSet {ω | W ω = x} := measurableSet_eq_fun hw measurable_const
  have hdiag : Measurable (fun ω => -3 * D ω) := measurable_const.mul hDD
  have hoff : Measurable (fun ω => 2 * A ω^2/(V ω-U ω) - 2*C ω/((x : ℂ)-(W ω : ℂ))) :=
    ((measurable_const.mul (hDW.pow_const 2)).div (hfX.sub hfW)).sub
      ((measurable_const.mul hDX).div (measurable_const.sub (measurable_ofReal.comp hw)))
  have h : Measurable (G.indicator fun ω => if W ω = x then -3 * D ω else 2 * A ω^2/(V ω-U ω) - 2*C ω/((x : ℂ)-(W ω : ℂ))) :=
    (Measurable.ite he hdiag hoff).indicator hG
  convert h using 1
  funext ω
  by_cases hω : ω ∈ G
  · simp only [indicator_of_mem hω,W,U,V,A,C,D]
    by_cases hx : w ω = x
    · rw [if_pos hx,← hx]
      obtain ⟨r,hr,hF⟩ := hlocal ω hω
      exact chartVelocity_driver hF hr (hn ω hω)
    · rw [if_neg hx]
      exact chartVelocity_off (fun e => hx (ofReal_injective e)) (hi ω hω hx)
  · rw [indicator_of_notMem hω,indicator_of_notMem hω]

theorem measurable_real_third_deriv {Ω : Type} [MeasurableSpace Ω] {G : Set Ω}
    (hG : MeasurableSet G) {f : Ω → ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hF : ∀ ω ∈ G, DifferentiableOn ℂ (f ω) O)
    (hread : ∀ x : ℝ, (x : ℂ) ∈ O → Measurable (G.indicator fun ω => deriv (deriv (f ω)) (x : ℂ)))
    {x : ℝ} (hx : (x : ℂ) ∈ O) :
    Measurable (G.indicator fun ω => deriv (deriv (deriv (f ω))) (x : ℂ)) := by
  classical
  let a := fun n => (x : ℂ) + ZhanGT4.stepC n
  have har (n : ℕ) : (a n).im = 0 := by simp [a,ZhanGT4.stepC]
  have haq (n : ℕ) : ((a n).re : ℂ) = a n := Complex.ext (by simp) (by simp [har])
  let k := fun n ω => if a n ∈ O then (G.indicator fun ω => deriv (deriv (f ω)) (a n)) ω else 0
  have hk (n : ℕ) : Measurable (k n) := by
    by_cases hn : a n ∈ O
    · have h := hread (a n).re (haq n ▸ hn)
      simpa only [k,if_pos hn,haq n] using h
    · simp only [k,if_neg hn]
      exact measurable_const
  let g := fun n => G.indicator fun ω => (ZhanGT4.stepC n)⁻¹ *
    (k n ω - (G.indicator fun ω' => deriv (deriv (f ω')) (x : ℂ)) ω)
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_const.mul ((hk n).sub (hread x hx))).indicator hG
  apply measurable_of_tendsto_metrizable (f := g) hg
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ G
  · have hder := (((hF ω hω).deriv hO).deriv hO).differentiableAt (hO.mem_nhds hx)
    have hlim : Tendsto a atTop (𝓝 (x : ℂ)) := by
      simpa only [a,add_zero] using tendsto_const_nhds.add ZhanGT4.tendsto_stepC
    have hev := hlim.eventually (hO.mem_nhds hx)
    simp only [indicator_of_mem hω]
    refine (hder.hasDerivAt.tendsto_slope_zero.comp ZhanGT4.tendsto_stepC_punctured).congr' ?_
    filter_upwards [hev] with n hn
    simp only [Function.comp_apply,smul_eq_mul,g,k,indicator_of_mem hω]
    rw [if_pos (show a n ∈ O from hn)]
  · simp only [g,indicator_of_notMem hω]
    exact tendsto_const_nhds

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.measurable_chartVelocity_real
#print axioms IGBlueprint.Lib.N4_1.measurable_real_third_deriv
