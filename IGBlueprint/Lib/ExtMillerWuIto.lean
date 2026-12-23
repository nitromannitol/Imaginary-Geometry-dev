import IGBlueprint.Lib.ExtMillerWuSys

/-!
# Miller–Wu, boundary dimension: the localized Itô formula for the power functions
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.Ito InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

/-- A localizing time: up to `τ ≤ N` the Brownian motion is at most `N` and the centred image of
`x` stays above `δ`. -/
structure Loc (𝓕 : Filtration ℝ≥0 mΩ) (B T V : ℝ≥0 → Ω → ℝ) (δ : ℝ) (N : ℝ≥0) (x : ℝ)
    (τ : Ω → ℝ≥0) : Prop where
  st : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)
  le : ∀ ω, τ ω ≤ N
  Bb : ∀ ω (t : ℝ≥0), t ≤ τ ω → |B t ω| ≤ N
  reg : ∀ ω, Reg (dr T V ω) δ x (τ ω)

namespace Sys

variable (h : Sys κ ρ P 𝓕 B T V)
include h

theorem Tc (ω : Ω) : Continuous (T · ω) := by
  have := (h.pth ω).Tc.comp NNReal.continuous_coe
  refine this.congr fun t => ?_
  simp [rd]

theorem V_eq (t : ℝ≥0) (ω : Ω) : V t ω = (T t ω + √κ * B t ω) * (2 / (ρ + 2)) := by
  have := h.rel t ω
  have h2 : ρ + 2 ≠ 0 := by have := h.hρ; intro h0; linarith
  rw [this]; field_simp; ring

theorem Ba (t : ℝ≥0) : Measurable[𝓕 t] (B t) := h.bm.2.1 t

theorem Va (t : ℝ≥0) : Measurable[𝓕 t] (V t) := by
  have : V t = fun ω => (T t ω + √κ * B t ω) * (2 / (ρ + 2)) := funext fun ω => h.V_eq t ω
  rw [this]
  exact ((h.Ta t).add ((h.Ba t).const_mul _)).mul_const _

theorem Vc (ω : Ω) : Continuous (V · ω) := by
  have : (fun t => V t ω) = fun t => (T t ω + √κ * B t ω) * (2 / (ρ + 2)) :=
    funext fun t => h.V_eq t ω
  rw [this]
  exact ((h.Tc ω).add (continuous_const.mul (h.Bc ω))).mul continuous_const

/-- The regularized flow is adapted. -/
theorem fl_adapted {δ : ℝ} (hδ : 0 < δ) (x : ℝ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => fl (dr T V ω) δ x t := by
  obtain ⟨⟨K, hK⟩, ⟨M, hM⟩, -⟩ := lipData_regDrift_two (w := fun _ => (0 : ℝ)) continuous_const hδ
  have hD : ∀ t, Measurable[𝓕 t] fun ω => -(V t ω - T t ω) := fun t => ((h.Va t).sub (h.Ta t)).neg
  have := QuantumZipper.Dynkin.measurable_of_integralEq 𝓕 hD
    (fun ω => ((h.Vc ω).sub (h.Tc ω)).neg) hK
    (fun y => by rw [Real.norm_eq_abs]; exact hM y) (u := x) (e := (1 : ℝ))
    (U := fun t ω => regFlow (dr T V ω) δ x t) (fun ω t => ?_)
    (fun ω => (continuousOn_regFlow (h.pth ω).wc hδ x).comp_continuous NNReal.continuous_coe
      fun t => t.coe_nonneg) t
  · have e : (fun ω => fl (dr T V ω) δ x t) = fun ω => max (regFlow (dr T V ω) δ x t) δ := by
      funext ω; rw [fl, max_eq_left t.coe_nonneg]
    rw [e]
    exact this.max measurable_const
  · rw [regFlow_eq (h.pth ω).wc hδ x t.coe_nonneg, smul_eq_mul, mul_one]
    have e1 : dr T V ω t = V t ω - T t ω := by simp [dr, rd]
    have e2 : ∫ s in (0 : ℝ)..t, Bessel.regDrift 2 δ (regFlow (dr T V ω) δ x s) =
        ∫ s in (0 : ℝ)..t, Bessel.regDrift 2 δ (regFlow (dr T V ω) δ x (s.toNNReal : ℝ)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      simp only [Real.coe_toNNReal s hs.1]
    rw [e1, e2]; ring

theorem fl_cont {δ : ℝ} (hδ : 0 < δ) (x : ℝ) (ω : Ω) :
    Continuous fun t : ℝ≥0 => fl (dr T V ω) δ x t :=
  (continuous_fl (h.pth ω).wc hδ x).comp NNReal.continuous_coe

theorem fl_prog {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    IsStronglyProgressive 𝓕 fun (t : ℝ≥0) ω => fl (dr T V ω) δ x t :=
  StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t => (h.fl_adapted hδ x t).stronglyMeasurable) (h.fl_cont hδ x)

theorem T_prog : IsStronglyProgressive 𝓕 T :=
  StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (h.Ta t).stronglyMeasurable) h.Tc

omit h in
theorem int_adapted {f : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ → ℝ} (hf : IsStronglyProgressive 𝓕 f)
    (hg : ∀ ω (t : ℝ≥0), g ω t = f t ω) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, g ω s := by
  have := InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive hf t
  convert this using 2 with ω
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  show g ω s = f s.toNNReal ω
  rw [← hg, Real.coe_toNNReal s hs.1]

theorem lamL_adapted {δ : ℝ} (hδ : 0 < δ) (e : Ex) (x y : ℝ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, lamL e (dr T V ω) (rd T ω) δ x y s := by
  refine int_adapted (f := fun t ω => lamL e (dr T V ω) (rd T ω) δ x y t) (fun i => ?_)
    (fun _ _ => rfl) t
  have hb := (h.fl_prog hδ x i).measurable
  have hA := (h.fl_prog hδ y i).measurable
  have hT := (h.T_prog i).measurable
  have hT' : Measurable[(inferInstance : MeasurableSpace (Set.Iic i)).prod (𝓕 i)]
      fun p : Set.Iic i × Ω => rd T p.2 ((p.1 : ℝ≥0) : ℝ) := by
    simpa [rd] using hT
  refine Measurable.stronglyMeasurable ?_
  unfold lamL
  exact ((((((measurable_const.div (hb.mul hb)).const_mul _)).sub
    ((measurable_const.div (hA.mul hA)).const_mul _)).sub
    ((measurable_const.div (hb.mul hT')).const_mul _)).sub
    ((measurable_const.div (hA.mul hT')).const_mul _)).sub
    ((measurable_const.div (hb.mul hA)).const_mul _)

theorem z_adapted {δ : ℝ} (hδ : 0 < δ) (x : ℝ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, (2 / fl (dr T V ω) δ x s + ρ / rd T ω s) := by
  refine int_adapted (f := fun t ω => 2 / fl (dr T V ω) δ x t + ρ / T t ω) (fun i => ?_)
    (fun ω t => by simp [rd]) t
  exact ((measurable_const.div (h.fl_prog hδ x i).measurable).add
    (measurable_const.div (h.T_prog i).measurable)).stronglyMeasurable

theorem UU_adapted {δ : ℝ} (hδ : 0 < δ) (e : Ex) (x y : ℝ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => UU e (dr T V ω) (rd T ω) δ x y t := by
  unfold UU
  exact (((measurable_const.add (h.lamL_adapted hδ e x y t)).add
    ((Real.measurable_log.comp (h.fl_adapted hδ x t)).const_mul _)).add
    ((Real.measurable_log.comp (h.fl_adapted hδ y t)).const_mul _)).exp

theorem UU_cont {δ : ℝ} (hδ : 0 < δ) (e : Ex) (x y : ℝ) (ω : Ω) :
    Continuous fun t : ℝ≥0 => UU e (dr T V ω) (rd T ω) δ x y t := by
  have hp := h.pth ω
  unfold UU
  refine Real.continuous_exp.comp (((continuous_const.add ?_).add (continuous_const.mul
    ((h.fl_cont hδ x ω).log fun t => (fl_pos _ hδ _ _).ne'))).add (continuous_const.mul
    ((h.fl_cont hδ y ω).log fun t => (fl_pos _ hδ _ _).ne')))
  rw [← continuousOn_univ]
  have := InteractingSLE.OneForce.continuousOn_primitive (ζ := ⊤)
    (g := lamL e (dr T V ω) (rd T ω) δ x y) fun t _ => hp.ii_lamL hδ e x y t.coe_nonneg
  exact this.mono fun t _ => ENNReal.coe_lt_top

end Sys

end IGBlueprint.Lib.ExtMillerWu
