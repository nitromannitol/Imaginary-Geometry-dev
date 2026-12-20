import IGBlueprint.Lib.N10_1Width
import IGBlueprint.Lib.N2_6Moment
import QuantumZipper.Proofs.ItoLite.Dynkin

/-! Append the regularized logarithmic derivative to the stopped force
coordinates. The regularization is inactive up to the width exit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1

variable {nL nR : ℕ} (K : CapObs nL nR)

open IGBlueprint.Lib.N2_6

variable {Ω : Type*}
  (U : ℝ≥0 → Ω → Co nL nR) (B : ℝ≥0 → Ω → ℝ) (ε : ℝ)

def logRate (s : ℝ) (ω : Ω) : ℝ :=
  -2 / (max ((U s.toNNReal ω).2.2 K.i1 -
    ((U s.toNNReal ω).1 + Real.sqrt K.q * B s.toNNReal ω)) ε) ^ 2

def augment (t : ℝ≥0) (ω : Ω) : Co nL nR × ℝ :=
  (U t ω, ∫ s in (0 : ℝ)..t, logRate K U B ε s ω)

theorem augment_zero (ω : Ω) : augment K U B ε 0 ω = (U 0 ω, 0) := by
  simp [augment]

variable {U B ε}

theorem continuous_logRate (hε : 0 < ε) (hU : ∀ ω, Continuous (U · ω))
    (hB : ∀ ω, Continuous (B · ω)) (ω : Ω) :
    Continuous (logRate K U B ε · ω) := by
  have hc := (hU ω).comp continuous_real_toNNReal
  have hb := (hB ω).comp continuous_real_toNNReal
  refine continuous_const.div
    ((((continuous_apply K.i1).comp hc.snd.snd).sub (hc.fst.add
      (continuous_const.mul hb))).max continuous_const |>.pow 2) ?_
  exact fun s => pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hε (le_max_right _ _)))

theorem continuous_augment (hε : 0 < ε) (hU : ∀ ω, Continuous (U · ω))
    (hB : ∀ ω, Continuous (B · ω)) (ω : Ω) :
    Continuous (augment K U B ε · ω) :=
  (hU ω).prodMk ((intervalIntegral.continuous_primitive
    (fun a b => (continuous_logRate K hε hU hB ω).intervalIntegrable a b) 0).comp
      NNReal.continuous_coe)

theorem measurable_augment {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    (hε : 0 < ε) (hU : ∀ ω, Continuous (U · ω)) (hB : ∀ ω, Continuous (B · ω))
    (hum : ∀ t, Measurable[𝓖 t] (U t)) (hbm : ∀ t, Measurable[𝓖 t] (B t)) (t : ℝ≥0) :
    Measurable[𝓖 t] (augment K U B ε t) := by
  let Y := fun (s : ℝ) ω => logRate K U B ε (min s t) ω
  have hy (s : ℝ) : Measurable[𝓖 t] (Y s) := by
    let v := (min s (t : ℝ)).toNNReal
    have hv : v ≤ t := Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)
    have hu := (hum v).mono (𝓖.mono hv) le_rfl
    have hb := (hbm v).mono (𝓖.mono hv) le_rfl
    exact measurable_const.div ((((measurable_pi_apply K.i1).comp hu.snd.snd).sub
      (hu.fst.add (measurable_const.mul hb))).max measurable_const |>.pow_const 2)
  have hc (ω : Ω) : Continuous (Y · ω) :=
    (continuous_logRate K hε hU hB ω).comp (continuous_id.min continuous_const)
  have he : augment K U B ε t = fun ω => (U t ω, ∫ s in (0 : ℝ)..t, Y s ω) := by
    funext ω
    refine Prod.ext rfl ?_
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.coe_nonneg]
    intro s hs
    simp only [Y,min_eq_left hs.2]
  rw [he]
  exact (hum t).prodMk (QuantumZipper.Dynkin.measurable_intervalIntegral_of_continuous
    (mα := 𝓖 t) hy hc 0 t)

theorem augment_density (hε : 0 < ε) (hU : ∀ ω, Continuous (U · ω))
    (hB : ∀ ω, Continuous (B · ω)) (ω : Ω) (t : ℝ≥0)
    {l : ℝ → Co nL nR} (hi : IntervalIntegrable l volume 0 t)
    (he : U t ω = U 0 ω + ∫ s in (0 : ℝ)..t, l s) :
    let L := fun s => (l s, logRate K U B ε s ω)
    IntervalIntegrable L volume 0 t ∧
    augment K U B ε t ω = augment K U B ε 0 ω + ∫ s in (0 : ℝ)..t, L s := by
  intro L
  have hr := (continuous_logRate K hε hU hB ω).intervalIntegrable
    (μ := volume) (0 : ℝ) t
  have hL : IntervalIntegrable L volume 0 t :=
    ⟨hi.1.prodMk hr.1,hi.2.prodMk hr.2⟩
  refine ⟨hL,?_⟩
  rw [augment_zero]
  apply Prod.ext
  · have h := (ContinuousLinearMap.fst ℝ (Co nL nR) ℝ).intervalIntegral_comp_comm hL
    change U t ω = U 0 ω + (∫ s in (0 : ℝ)..t, L s).1
    exact he.trans (congrArg (U 0 ω + ·) h)
  · have h := (ContinuousLinearMap.snd ℝ (Co nL nR) ℝ).intervalIntegral_comp_comm hL
    change (∫ s in (0 : ℝ)..t, logRate K U B ε s ω) = 0 + (∫ s in (0 : ℝ)..t, L s).2
    rw [zero_add]
    exact h

end IGBlueprint.Lib.N10_1
