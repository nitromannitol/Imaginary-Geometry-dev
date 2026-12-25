import IGBlueprint.Lib.N22_1StationaryGapKernel
import MoT.S07GA

/-! # S07G, file C: the equation of the force angle of the ray, `d(U + X) = cot (X/2) ds`, on the whole real clock -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0
open scoped NNReal Real ENNReal

namespace MoT.S07G

open S07F OneRad OneLaw RadTransfer QuantumZipper.RS

variable {k w : ℝ}

/-- The equation at rational times, as a measurable event. -/
def ForceEq : Set PlaneRay := {a | ∀ q r : ℚ, a.V (q + (r : ℝ).toNNReal) - a.V q = cotI (startAt q a.X) (r : ℝ).toNNReal}

theorem measurable_V_at (t : ℝ) : Measurable fun a : PlaneRay => a.V t :=
  ((measurable_pi_apply t).comp measurable_planeU).add (measurable_X_at t)

theorem measurableSet_ForceEq : MeasurableSet ForceEq := by
  simp only [ForceEq, ofPred_forall]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun r =>
    measurableSet_eq_fun ((measurable_V_at _).sub (measurable_V_at _))
      ((measurable_cotI _).comp ((measurable_startAt _).comp measurable_planeX))

/-- The equation for the ray built from the noise and the phase. -/
theorem raw_force (hk : 0 < k) (hw : 0 < w) (p : EntranceSample)
    (hG : ∀ s : ℝ, GoodGap k (w - 2) 0 (entranceGap k (w - 2) 0 bilateralNoise p.1 s)
      (fun u => entranceFuture bilateralNoise s u p.1) (fun u : ℝ≥0 => entranceGap k (w - 2) 0 bilateralNoise p.1 (s + u)))
    (s : ℝ) (u : ℝ≥0) :
    (rawEntranceRay k (w - 2) 0 p).V (s + u) - (rawEntranceRay k (w - 2) 0 p).V s =
      cotI (startAt s (rawEntranceRay k (w - 2) 0 p).X) u := by
  have hρ : -2 < w - 2 := by linarith
  have hs : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hX : (rawEntranceRay k (w - 2) 0 p).X = entranceGap k (w - 2) 0 bilateralNoise p.1 := rfl
  have h1 := readNoise_rawEntranceRay (μ := 0) hk hρ p (s + u)
  have h2 := readNoise_rawEntranceRay (μ := 0) hk hρ p s
  have h3 := (hG s).2.2.2 u
  have hc : cotI (startAt s (rawEntranceRay k (w - 2) 0 p).X) u =
      cotInt (fun u : ℝ≥0 => entranceGap k (w - 2) 0 bilateralNoise p.1 (s + u)) u := cotI_eq (hG s).1 u
  rw [hc]
  rw [readNoise, div_eq_iff hs] at h1 h2
  simp only [entranceFuture] at h3
  rw [← hX] at h3 ⊢
  simp only [PlaneRay.V]
  have h4 : w / 2 * ((rawEntranceRay k (w - 2) 0 p).U (s + u) + (rawEntranceRay k (w - 2) 0 p).X (s + u) -
      ((rawEntranceRay k (w - 2) 0 p).U s + (rawEntranceRay k (w - 2) 0 p).X s) -
      cotInt (fun u : ℝ≥0 => (rawEntranceRay k (w - 2) 0 p).X (s + u)) u) = 0 := by
    linear_combination h1 - h2 + h3
  have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
  linarith

theorem ae_ForceEq (hk : 0 < k) (hw : 0 < w) : ∀ᵐ a ∂wpLaw k (w - 2) 0, a ∈ ForceEq := by
  have hρ : -2 < w - 2 := by linarith
  have := circleAngleLaw_probability
  obtain ⟨R, hR, hc, he, -, hg⟩ := exists_entranceRay_version (μ := 0) hk hρ wien_bm wien_zero
  have hlaw : wpLaw k (w - 2) 0 = ((wien.prod wien).prod circleAngleLaw).map R :=
    planeLaw_unique hk hρ (planeLaw hk hw) (entranceRay_planeLaw hk hρ wien_bm wien_zero hR hc he hg)
  rw [hlaw]
  refine (ae_map_iff hR.aemeasurable measurableSet_ForceEq).2 ?_
  have h1 := ae_entranceGap_allCuts (P := wien.prod wien) (μ := 0) hk hρ measurable_bilateralNoise continuous_bilateralNoise
    (isBrownianReal_entranceIncrement wien_bm.toIsPreBrownianReal)
  have h2 : ∀ᵐ p ∂((wien.prod wien).prod circleAngleLaw), ∀ s : ℝ,
      GoodGap k (w - 2) 0 (entranceGap k (w - 2) 0 bilateralNoise p.1 s)
        (fun u => entranceFuture bilateralNoise s u p.1) (fun u : ℝ≥0 => entranceGap k (w - 2) 0 bilateralNoise p.1 (s + u)) :=
    ae_of_ae_map measurable_fst.aemeasurable ((measurePreserving_fst (μ := wien.prod wien) (ν := circleAngleLaw)).map_eq.symm ▸ h1)
  filter_upwards [he, h2] with p hp h
  rw [hp]
  exact fun q r => raw_force hk hw p h q _

/-- What holds for almost every ray. -/
structure Good (a : PlaneRay) : Prop where
  contU : Continuous a.U
  contX : Continuous a.X
  mem : ∀ t, a.X t ∈ Icc 0 (2 * π)
  int : ∀ s t : ℝ, IntervalIntegrable (fun u => Real.cot (a.X u / 2)) volume s t
  force : ∀ s t : ℝ, a.V t - a.V s = ∫ u in s..t, Real.cot (a.X u / 2)

/-- **The force angle solves `dV = cot (X/2) ds`**, together with the known facts. -/
theorem ae_good (hk : 0 < k) (hw : 0 < w) : ∀ᵐ a ∂wpLaw k (w - 2) 0, Good a := by
  filter_upwards [ae_gap_mem hk hw, (planeLaw hk hw).2.1, ae_cot hk hw, ae_ForceEq hk hw] with a h1 h2 h3 h4
  have hU := (continuous_of_generated h2.1).1
  have hV : Continuous a.V := hU.add h1.1
  refine ⟨hU, h1.1, h1.2, h3, ?_⟩
  -- the difference of the two sides is a function of one variable, constant on the rationals
  have hF : Continuous fun t : ℝ => a.V t - ∫ u in (0 : ℝ)..t, Real.cot (a.X u / 2) :=
    hV.sub (intervalIntegral.continuous_primitive h3 0)
  have hq (q : ℚ) : a.V q - ∫ u in (0 : ℝ)..q, Real.cot (a.X u / 2) = a.V 0 := by
    rcases le_total 0 q with h | h
    · have h' : (0 : ℝ) ≤ q := by exact_mod_cast h
      have := h4 0 q
      rw [cotI_startAt h1.1, Real.coe_toNNReal _ h'] at this
      simp only [Rat.cast_zero, zero_add] at this
      linarith
    · have h' : (0 : ℝ) ≤ ((-q : ℚ) : ℝ) := by exact_mod_cast neg_nonneg.2 h
      have := h4 q (-q)
      rw [cotI_startAt h1.1, Real.coe_toNNReal _ h'] at this
      simp only [Rat.cast_neg, add_neg_cancel] at this
      rw [intervalIntegral.integral_symm]
      linarith
  have hall : (fun t : ℝ => a.V t - ∫ u in (0 : ℝ)..t, Real.cot (a.X u / 2)) = fun _ => a.V 0 :=
    Continuous.ext_on Rat.denseRange_cast hF continuous_const (by rintro _ ⟨q, rfl⟩; exact hq q)
  intro s t
  have e1 : a.V s - ∫ u in (0 : ℝ)..s, Real.cot (a.X u / 2) = a.V 0 := congrFun hall s
  have e2 : a.V t - ∫ u in (0 : ℝ)..t, Real.cot (a.X u / 2) = a.V 0 := congrFun hall t
  have e3 := intervalIntegral.integral_add_adjacent_intervals (h3 0 s) (h3 s t)
  linarith

end MoT.S07G
