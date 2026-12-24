import IGBlueprint.Chordal
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.ZhanGT4.CrosscutRestart
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.RS.KoebeLoewnerTime

/-! The Loewner cocycle for the trace of a run (for `thin_trace`, node 78.1): after time `q` the trace is the
image, by the inverse map at time `q`, of the trace of the shifted driver, wherever that trace is in `H`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_1Join

theorem loewner_join (a : Stage) (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (q T : ℝ≥0)
    (hqT : q ≤ T) (hT : (T : ℝ≥0∞) < a.life) (v : ℝ≥0 → ℝ) (hv : Continuous v) (hv0 : v 0 = 0)
    (hag : ∀ s ≤ T - q, a.W (q + s) - a.W q = v s) (γ : ℝ≥0 → ℂ) (hγ : IsGeneratingTrace v ⊤ γ)
    (hH : ∀ s : ℝ≥0, 0 < s → γ s ∈ H) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f H ∧ InjOn f H ∧
      ∀ s : ℝ≥0, 0 < s → s ≤ T - q → a.η (q + s) = f (γ s) := by
  set W : ℝ → ℝ := fun r => a.W r.toNNReal with hWd
  set V : ℝ → ℝ := fun r => v r.toNNReal with hVd
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hVc : Continuous V := hv.comp continuous_real_toNNReal
  have hW00 : W 0 = 0 := by simp [hWd, hW0]
  have hV00 : V 0 = 0 := by simp [hVd, hv0]
  have hq : (0 : ℝ) ≤ q := q.coe_nonneg
  refine ⟨fwdMapInv W q, differentiableOn_fwdMapInv hWc hW00 hq, injOn_fwdMapInv hWc hW00 hq,
    fun s hs hsT => ?_⟩
  have hqs : ((q + s : ℝ≥0) : ℝ≥0∞) < a.life :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by
      calc q + s ≤ q + (T - q) := by gcongr
        _ = T := add_tsub_cancel_of_le hqT)) hT
  have h1 : Tendsto (fwdMapInv W ((q + s : ℝ≥0) : ℝ)) (𝓝[H] 0) (𝓝 (a.η (q + s))) :=
    ha.1.tendsto_fwdMapInv_tip hW.continuousOn hW0 hqs
  have h2 : Tendsto (fwdMapInv V (s : ℝ)) (𝓝[H] 0) (𝓝 (γ s)) :=
    hγ.tendsto_fwdMapInv_tip hv.continuousOn hv0 ENNReal.coe_lt_top
  have h3 : Tendsto (fun z => fwdMapInv W q (fwdMapInv V s z)) (𝓝[H] 0) (𝓝 (fwdMapInv W q (γ s))) :=
    ((differentiableOn_fwdMapInv hWc hW00 hq).differentiableAt
      (isOpen_H.mem_nhds (hH s hs))).continuousAt.tendsto.comp h2
  have hne : (𝓝[H] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
    simp
  refine tendsto_nhds_unique h1 (h3.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [NNReal.coe_add, fwdMapInv_add_shift hWc hW00 hq s.coe_nonneg hz]
  congr 1
  refine InteractingSLE.ZhanGT4.fwdMapInv_congr hVc (continuous_shiftDrive hWc q) hV00 (RS.shiftDrive_zero W q)
    s.coe_nonneg (fun r hr => ?_) hz
  have hr' : r.toNNReal ≤ T - q := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hsT
  show v r.toNNReal = a.W ((q : ℝ) + r).toNNReal - a.W (q : ℝ).toNNReal
  rw [Real.toNNReal_add hq hr.1, Real.toNNReal_coe, hag _ hr']

end IGBlueprint.Lib.N78_1Join
