import IGBlueprint.Lib.N20_1R
import IGBlueprint.Lib.RMkMeas
import IGBlueprint.Lib.ArcFlow
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_0

open N20_1R OneUnique RadTransfer RMk

/-- The full reciprocal radial law is the one-force law with its raw mark moved
back by one turn. -/
theorem reciprocal_radial_eq_map (q ρ μ w v : ℝ) (hρ : -2 < ρ)
    (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    radial q μ (CircleWord.reciprocal w v ρ) =
      (OneRadial q ρ μ w (v + 2 * π - w)).map (Sh (-(2 * π))) := by
  set x := v + 2 * π - w with hxdef
  have hone : CircleWord.one w (w + x) ρ = a1 w (v + 2 * π) ρ 0 := by
    show (⟨w, [(w + x, ρ, 0)]⟩ : CircleWord) = ⟨w, [(v + 2 * π, ρ, 0)]⟩
    rw [show w + x = v + 2 * π by rw [hxdef]; ring]
  have hrec : CircleWord.reciprocal w v ρ = a1 w v ρ 1 := rfl
  have h1 : RadialLaw q μ (a1 w (v - -(2 * π)) ρ 0) (OneRadial q ρ μ w x) := by
    rw [sub_neg_eq_add, ← hone]
    exact radialLaw_radial hρ hx
  have h2 := radialLaw_shift (k := 1) (k' := 0) (by push_cast; ring) h1
  have hR : RadialLaw q μ (a1 w v ρ 1) (radial q μ (CircleWord.reciprocal w v ρ)) := by
    rw [hrec]
    exact Classical.epsilon_spec ⟨_, h2⟩
  have h3 := radialLaw_shift (c := 2 * π) (k := 0) (k' := 1) (v := v + 2 * π) (by push_cast; ring)
    (show RadialLaw q μ (a1 w (v + 2 * π - 2 * π) ρ 1) _ by rw [add_sub_cancel_right]; exact hR)
  rw [← hone] at h3
  have hu := radialLaw_unique hρ hx h3 (radialLaw_radial hρ hx)
  unfold OneRadial
  rw [← hu, Measure.map_map (measurable_Sh _) (measurable_Sh _)]
  have he : Sh (-(2 * π)) ∘ Sh (2 * π) = id := funext (Sh_Sh (2 * π))
  rw [he, Measure.map_id]

/-- Starting angle and inward sided gap read from the stationary phase and gap. -/
def marksFromPhase (ρ : ℝ) (p : ℂ × ℝ) : ℝ × ℝ :=
  (-(p.1 * cis (-(ρ * p.2 / (ρ + 2)))).arg, 2 * π - p.2)

theorem measurable_marksFromPhase (ρ : ℝ) : Measurable (marksFromPhase ρ) := by
  have hc : Continuous cis := by unfold cis; fun_prop
  have hv : Measurable (fun p : ℂ × ℝ => -(ρ * p.2 / (ρ + 2))) :=
    (((measurable_const.mul measurable_snd).div_const _)).neg
  exact (Complex.measurable_arg.comp (measurable_fst.mul (hc.measurable.comp hv))).neg.prodMk
    (measurable_const.sub measurable_snd)

theorem marksFromPhase_eq (a : PlaneRay) (ρ s : ℝ) :
    marksFromPhase ρ (a.phase ρ s, a.X s) = (a.w s, 2 * π - a.X s) := by
  simp only [marksFromPhase, PlaneRay.phase, PlaneRay.w, fracTurn, cis_mul_cis, add_neg_cancel_right]

/-- The law of the restarted inward path at each fixed cut is uniquely specified
by the phase-gap marginal and the restart kernel. -/
theorem inward_law_eq_of_planeLaw {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {P Q : Measure PlaneRay} (hP : PlaneLaw q ρ μ P) (hQ : PlaneLaw q ρ μ Q) (s : ℝ) :
    P.map (fun a => a.inward s) = Q.map (fun a => a.inward s) := by
  obtain ⟨R, hRprob, hRB, -⟩ := exists_wiener
  letI : IsProbabilityMeasure R := hRprob
  let K := kern q ρ (-μ) canonBM0 R
  have hK : Measurable K := measurable_kern measurable_canonBM0 continuous_canonBM0 hq hρ R
  let A (a : PlaneRay) := (a.phase ρ s, a.X s)
  have hstep (M : Measure PlaneRay) (hM : PlaneLaw q ρ μ M) (C : Set Radial) (hC : MeasurableSet C) :
      M.map (fun a => a.inward s) C =
        ∫⁻ p, K (marksFromPhase ρ p) ((Sh (-(2 * π))) ⁻¹' C) ∂(uniformPhase.prod (gapLaw q ρ μ)) := by
    have hcut := (hM.2.2 s).2.2
    rw [Measure.map_apply_of_aemeasurable hcut.2.1 hC]
    have he := hcut.2.2.2.2 univ C MeasurableSet.univ hC
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at he
    change M {ω | ω.inward s ∈ C} = _
    rw [he]
    have hphase := (hM.2.2 s).2.1
    have hJ : Measurable (fun p => K (marksFromPhase ρ p) ((Sh (-(2 * π))) ⁻¹' C)) :=
      (Measure.measurable_coe ((measurable_Sh _) hC)).comp (hK.comp (measurable_marksFromPhase ρ))
    rw [← hphase.2, lintegral_map' hJ.aemeasurable hphase.1]
    refine lintegral_congr_ae ?_
    filter_upwards [hM.2.1] with a ha
    have hx := ((ha.1 s).2.2.2 s le_rfl).1
    replace hx : a.X s ∈ Icc (0 : ℝ) (2 * π) := hx
    have hx' : 2 * π - a.X s ∈ Icc (0 : ℝ) (2 * π) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have heq : a.v s + 2 * π - a.w s = 2 * π - a.X s := by unfold PlaneRay.v; ring
    change radial q (-μ) (a.initial ρ s) C = K (marksFromPhase ρ (A a)) ((Sh (-(2 * π))) ⁻¹' C)
    rw [show a.initial ρ s = CircleWord.reciprocal (a.w s) (a.v s) ρ from rfl,
      reciprocal_radial_eq_map q ρ (-μ) _ _ hρ (heq.symm ▸ hx'),
      Measure.map_apply (measurable_Sh _) hC, heq]
    rw [show A a = (a.phase ρ s, a.X s) from rfl, marksFromPhase_eq]
    rw [show K (a.w s, 2 * π - a.X s) = OneRadial q ρ (-μ) (a.w s) (2 * π - a.X s) from
      kern_eq hρ hx' hRB measurable_canonBM0 continuous_canonBM0 canonBM0_zero _]
  ext C hC
  rw [hstep P hP C hC, hstep Q hQ C hC]

end IGBlueprint.Lib.N20_0
