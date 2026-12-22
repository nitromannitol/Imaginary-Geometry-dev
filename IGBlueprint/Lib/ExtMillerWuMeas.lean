import IGBlueprint.Lib.ExtMillerWuCut
import IGBlueprint.Lib.ExtMillerWuShift

/-!
# Miller–Wu, intersection dimension: positions at the restart time are measurable there
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open InteractingSLE.Sec6.Prop65 (hitLe isStoppingTime_hitLe le_hitLe_of_forall le_of_le_hitLe hitLe_le)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The driver in real time. -/
def wr {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ) : ℝ := W s.toNNReal ω

variable {κ ρ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ε R : ℝ≥0} {δ x : ℝ}

theorem Lf.wrc (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (ω : Ω) : Continuous (wr W ω) :=
  (h.Wc ω).comp continuous_real_toNNReal

theorem Lf.flow_ct (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (hδ : 0 < δ) (x : ℝ) (ω : Ω) :
    Continuous fun t : ℝ≥0 => regFlow (wr W ω) δ x t :=
  (continuousOn_regFlow (h.wrc ω) hδ x).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg

theorem Lf.flow_ad (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (hδ : 0 < δ) (x : ℝ) (t : ℝ≥0) :
    Measurable[𝓖 t] fun ω => regFlow (wr W ω) δ x t := by
  obtain ⟨⟨K, hK⟩, ⟨M, hM⟩, -⟩ := lipData_regDrift_two (w := fun _ => (0 : ℝ)) continuous_const hδ
  refine QuantumZipper.Dynkin.measurable_of_integralEq 𝓖 (B := fun t ω => -W t ω)
    (fun t => (adapted_of_top h.ev.2.1 t).neg)
    (fun ω => (h.Wc ω).neg) hK
    (fun y => by rw [Real.norm_eq_abs]; exact hM y) (u := x) (e := (1 : ℝ))
    (U := fun t ω => regFlow (wr W ω) δ x t) (fun ω t => ?_) (h.flow_ct hδ x) t
  rw [regFlow_eq (h.wrc ω) hδ x t.coe_nonneg, smul_eq_mul, mul_one]
  have e1 : wr W ω t = W t ω := by simp [wr]
  have e2 : ∫ s in (0 : ℝ)..t, Bessel.regDrift 2 δ (regFlow (wr W ω) δ x s) =
      ∫ s in (0 : ℝ)..t, Bessel.regDrift 2 δ (regFlow (wr W ω) δ x (s.toNNReal : ℝ)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp only [Real.coe_toNNReal s hs.1]
  rw [e1, e2]
  try ring

/-- The flow of `x` stays above `δ` up to the restart time, read through a stopping time. -/
def RegM (W V : ℝ≥0 → Ω → ℝ) (ε R : ℝ≥0) (δ x : ℝ) : Set Ω :=
  {ω | δ < x ∧ zt W V ε R ω ≤ hitLe (fun t ω => regFlow (wr W ω) δ x t - δ) 0 (ε + R) ω}

theorem Lf.meas_RegM (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (ε R : ℝ≥0) (hδ : 0 < δ) (x : ℝ) :
    MeasurableSet[(h.zt_st ε R).measurableSpace] (RegM W V ε R δ x) := by
  have h1 := (h.zt_st ε R).measurableSet_le_stopping_time
    (isStoppingTime_hitLe (𝓕 := 𝓖) (Y := fun t ω => regFlow (wr W ω) δ x t - δ)
      (fun ω => (h.flow_ct hδ x ω).sub continuous_const)
      (fun t => (h.flow_ad hδ x t).sub_const _) 0 (ε + R))
  have e : RegM W V ε R δ x = {_ω : Ω | δ < x} ∩ {ω | (zt W V ε R ω : WithTop ℝ≥0) ≤
      (hitLe (fun t ω => regFlow (wr W ω) δ x t - δ) 0 (ε + R) ω : WithTop ℝ≥0)} := by
    ext ω
    simp only [RegM, mem_ofPred_eq, mem_inter_iff, WithTop.coe_le_coe]
  rw [e]
  exact (MeasurableSet.const _).inter h1

theorem Lf.w0 (h : Lf κ ρ xL ρL P 𝓖 W V VL B) : ∀ᵐ ω ∂P, W 0 ω = 0 := by
  filter_upwards [h.ev.2.2.2.2] with ω hω
  exact hω.1

theorem Lf.reg_of_mem (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (hδ : 0 < δ) {ω : Ω} (hw : W 0 ω = 0)
    (hω : ω ∈ RegM W V ε R δ x) : Reg (wr W ω) δ x (zt W V ε R ω) := by
  intro s hs
  have h0 : (0 : ℝ) < (fun (t : ℝ≥0) ω => regFlow (wr W ω) δ x t - δ) 0 ω := by
    have := regFlow_eq (h.wrc ω) hδ x (t := 0) le_rfl
    simp only [NNReal.coe_zero, this, intervalIntegral.integral_same, wr, Real.toNNReal_zero, hw]
    linarith [hω.1]
  have h1 := le_of_le_hitLe (Y := fun (t : ℝ≥0) ω => regFlow (wr W ω) δ x t - δ)
    (fun ω => (h.flow_ct hδ x ω).sub continuous_const) h0 (t := s.toNNReal)
    ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hω.2)
  simp only [Real.coe_toNNReal s hs.1] at h1
  linarith

omit mΩ in
theorem zt_le_cap (W V : ℝ≥0 → Ω → ℝ) (ε R : ℝ≥0) (ω : Ω) : zt W V ε R ω ≤ ε + R :=
  add_le_add le_rfl (hitLe_le _ _ _ _)

theorem Lf.mem_of_reg (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (hδ : 0 < δ) {ω : Ω} (hw : W 0 ω = 0)
    (hω : ∀ s ∈ Icc (0 : ℝ) (zt W V ε R ω), δ < regFlow (wr W ω) δ x s) : ω ∈ RegM W V ε R δ x := by
  refine ⟨?_, le_hitLe_of_forall (fun ω => (h.flow_ct hδ x ω).sub continuous_const)
    (zt_le_cap W V ε R ω) fun s hs => sub_pos.2 (hω s ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩)⟩
  have h1 := hω 0 ⟨le_rfl, NNReal.coe_nonneg _⟩
  rw [regFlow_eq (h.wrc ω) hδ x le_rfl] at h1
  simpa [wr, hw] using h1

/-- The position at the restart time is measurable there. -/
theorem Lf.meas_pos (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (ε R : ℝ≥0) (hδ : 0 < δ) (x : ℝ) :
    Measurable[(h.zt_st ε R).measurableSpace] fun ω => regFlow (wr W ω) δ x (zt W V ε R ω) :=
  meas_at (X := fun t ω => regFlow (wr W ω) δ x t) (h.flow_ad hδ x) (h.flow_ct hδ x) (h.zt_st ε R)

end IGBlueprint.Lib.ExtMillerWu
