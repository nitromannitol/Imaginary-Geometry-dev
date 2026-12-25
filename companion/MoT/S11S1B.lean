import IGBlueprint.Lib.N7_2FinLife
import MoT.S07CN
import MoT.S03S1A
import MoT.S04B1E
import MoT.S05M6
import MoT.S07A
import MoT.S07N4C
import MoT.Sk11Def

/-!
# 11.S3, first part: the pullback of the terminal field as a Borel function

* `pull (d, G)`: the pullback of `K₀` by the slit map of the stopped driver `d`, as a Borel function of `(d, G)` (`measurable_pull`); it is
  `f^* K₀` for the chord (`pull_stage`) and `F_{0,T}^* K₀` for the reverse flow (`pull_rev`);
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S11S1

open Anc Sk11

/-! ## The pullback as a Borel function -/

/-- The continuous version of a stopped driver, read backwards. -/
def back (d : (ℝ≥0 → ℝ) × ℝ≥0) (s : ℝ) : ℝ :=
  Lib.StageLaw.reg d.1 ((d.2 : ℝ) - s).toNNReal - Lib.StageLaw.reg d.1 d.2

/-- The pullback of the terminal field `K₀ = G - θ_* log|z|` by the slit map of the stopped driver `d`. -/
def pull (γ w : ℝ) (q : ((ℝ≥0 → ℝ) × ℝ≥0) × HField) : HField :=
  chg γ hWin (QuantumZipper.revMap (back q.1) q.1.2) (fieldK γ w q.2)

theorem continuous_back (d : (ℝ≥0 → ℝ) × ℝ≥0) : Continuous (back d) := by
  have h := Lib.StageLaw.continuous_reg d.1
  exact (h.comp (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))).sub continuous_const

theorem measurable_back (s : ℝ) : Measurable fun d => back d s := by
  have hreg : Measurable fun d : (ℝ≥0 → ℝ) × ℝ≥0 => (⟨Lib.StageLaw.reg d.1, Lib.StageLaw.continuous_reg _⟩ : HalfPath) :=
    S04B1.measurable_id_of_eval _ fun t => (measurable_pi_apply t).comp
      (Lib.StageLaw.measurable_reg (X := fun t (d : (ℝ≥0 → ℝ) × ℝ≥0) => d.1 t) fun t => (measurable_pi_apply t).comp measurable_fst)
  have ht : Measurable fun d : (ℝ≥0 → ℝ) × ℝ≥0 => ((d.2 : ℝ) - s).toNNReal :=
    measurable_real_toNNReal.comp ((measurable_coe_nnreal_real.comp measurable_snd).sub_const s)
  exact (S07N4.continuous_evalP.measurable.comp (hreg.prodMk ht)).sub (S07N4.continuous_evalP.measurable.comp (hreg.prodMk measurable_snd))

theorem measurable_add_const (g : HField) : Measurable fun h : HField => h + g :=
  LQGMetric.measurable_distOn_iff.2 fun φ => (LQGMetric.measurable_distOn_apply φ).add_const (g φ)

theorem measurable_fieldK (γ w : ℝ) : Measurable (fieldK γ w) := measurable_add_const _

theorem measurable_slit {z : ℂ} (hz : 0 < z.im) :
    Measurable fun d : (ℝ≥0 → ℝ) × ℝ≥0 => QuantumZipper.revMap (back d) d.2 z :=
  S07C.meas_F (S := back) (τ := fun d => (d.2 : ℝ)) measurable_back continuous_back (measurable_coe_nnreal_real.comp measurable_snd)
    (fun d => d.2.2) hz

theorem measurable_pull (γ w : ℝ) : Measurable (pull γ w) := by
  have h : Measurable fun q : HField × ((ℝ≥0 → ℝ) × ℝ≥0) => chg γ hWin (QuantumZipper.revMap (back q.2) q.2.2) q.1 :=
    S05M6.measurable_chg_family γ (F := fun d : (ℝ≥0 → ℝ) × ℝ≥0 => QuantumZipper.revMap (back d) d.2)
      (fun d => S07C.revMap_conf (continuous_back d) d.2.2) fun z hz => measurable_slit hz
  have h1 : Measurable fun q : ((ℝ≥0 → ℝ) × ℝ≥0) × HField => (fieldK γ w q.2, q.1) :=
    ((measurable_fieldK γ w).comp measurable_snd).prodMk measurable_fst
  have h2 := h.comp h1
  exact h2

/-- For a continuous driver from `0` this is the pullback by the inverse of the centered forward map. -/
theorem pull_eq {γ w : ℝ} {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : f 0 = 0) (L : ℝ≥0) (G : HField) {F : ℂ → ℂ}
    (hF : EqOn (QuantumZipper.fwdMapInv (fun t => f t.toNNReal) L) F QuantumZipper.H) :
    pull γ w ((f, L), G) = chg γ hWin F (fieldK γ w G) := by
  refine S03S1.chg_congr γ (fun z hz => ?_) _
  have h1 := QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev (fun t : ℝ => f t.toNNReal) (hf.comp continuous_real_toNNReal)
    (by simp [h0]) L.coe_nonneg hz
  refine Eq.trans ?_ (h1.symm.trans (hF hz))
  refine QuantumZipper.ReverseFlow.revMap_congr_drive z fun s _ => ?_
  simp only [back, Lib.StageLaw.reg_eq hf, Real.toNNReal_coe]

theorem pull_stage {γ w : ℝ} {a : Stage} (hc : Continuous a.W) (h0 : a.W 0 = 0) (G : HField) :
    pull γ w (stoppedDrive a, G) = chg γ hWin (slitMap a) (fieldK γ w G) := by
  refine pull_eq (f := fun v => a.W (min v (lastVisit a))) (by fun_prop) (by simp [h0]) _ G fun z hz => ?_
  refine QuantumZipper.RegCont.fwdMapInv_congr (T := lastVisit a) ((hc.comp (continuous_id.min continuous_const)).comp continuous_real_toNNReal)
    (by simp [h0]) (hc.comp continuous_real_toNNReal) (by simp [h0]) (fun t ht => ?_) ⟨(lastVisit a).2, le_rfl⟩ hz
  show a.W (min t.toNNReal (lastVisit a)) = a.W t.toNNReal
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2)]

theorem pull_rev {γ w : ℝ} {U : ℝ → ℝ} {T : ℝ≥0} (hU : ContinuousOn U (Icc 0 T)) (G : HField) :
    pull γ w ((fun v : ℝ≥0 => S07A.revDrive U 0 T v, T), G) = chg γ hWin (S07A.FRev U 0 T) (fieldK γ w G) := by
  have h := S07A.reverse_is_inverse (T := T) hU le_rfl T.2 le_rfl
  have h1 := h.2.2.2.2.2
  rw [sub_zero] at h1
  refine pull_eq (f := fun v : ℝ≥0 => S07A.revDrive U 0 T v) (h.1.comp NNReal.continuous_coe) (by
    simpa using S07A.revDrive_zero (U := U) T.2) T G fun z hz => ?_
  refine Eq.trans ?_ (h1 hz)
  refine QuantumZipper.RegCont.fwdMapInv_congr (T := T) ((h.1.comp NNReal.continuous_coe).comp continuous_real_toNNReal)
    (by simpa using S07A.revDrive_zero (U := U) T.2) h.1 (S07A.revDrive_zero T.2) (fun t ht => ?_) ⟨T.2, le_rfl⟩ hz
  simp [Real.coe_toNNReal t ht.1]

end MoT.S11S1
