import IGBlueprint.Lib.N57_1FinDefs
import IGBlueprint.Lib.N49_2FinMov
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N17_1FinWord

/-!
# Node 57.1: the law of the signed field

`lawStep`: the field of the constant height, moved by `z ↦ x - 1/z` with its angle and with the sign changed, has the two boundary values of the root word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N57_1Fin

open IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N49_2Fin (neg_inv_H add_real_H)

variable {K : ℝ}

theorem ne_zero_of_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by
  have h1 : (0 : ℝ) < z.im := hz
  rw [h] at h1; simp at h1

theorem bij_root (x : ℝ) : IsConformalBijection (fun z : ℂ => (x : ℂ) - z⁻¹) (points hWin) (points hWin) := by
  have hmem : ∀ z ∈ H, (x : ℂ) - z⁻¹ ∈ H := fun z hz => by
    have h := add_real_H (neg_inv_H hz) x
    rwa [neg_add_eq_sub] at h
  refine ⟨fun z hz => ?_, hmem, fun z _ w _ e => ?_, fun w hw => ?_⟩
  · exact ((differentiableAt_const _).sub (differentiableAt_inv (ne_zero_of_H hz))).differentiableWithinAt
  · exact inv_injective (sub_right_injective e)
  · have h1 : ((x : ℂ) - w) ≠ 0 := fun h => by
      have h2 : (0 : ℝ) < w.im := hw
      rw [← sub_eq_zero.1 h] at h2; simp at h2
    refine ⟨((x : ℂ) - w)⁻¹, ?_, by simp⟩
    have h2 : w + ((-x : ℝ) : ℂ) ∈ H := add_real_H hw (-x)
    have h3 := neg_inv_H h2
    have e : ((x : ℂ) - w)⁻¹ = -(w + ((-x : ℝ) : ℂ))⁻¹ := by
      rw [← inv_neg]; congr 1; push_cast; ring
    show ((x : ℂ) - w)⁻¹ ∈ H
    rw [e]; exact h3

/-- **`LawStep`.** -/
theorem lawStep : LawStep := by
  intro K s x hK
  have hK0 : 0 < K := by linarith [hK.1]
  have hU : LQGMetric.ZBAdmissible hWin := N7_1F.hWin_adm
  have hB := bij_root x
  have hm : ContinuousOn (fun _ : ℂ => s.rootHeight K) (points hWin) := continuousOn_const
  have harg : ContinuousOn Complex.arg (points hWin) := fun z hz =>
    (Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < z.im from hz).ne')).continuousWithinAt
  have hg : ContinuousOn (fun z : ℂ => 2 * chi (dual K) * z.arg - period (dual K)) (points hWin) :=
    (continuousOn_const.mul harg).sub continuousOn_const
  have hme : Measurable (pullAdd hWin (fun z => (x : ℂ) - z⁻¹) (fun z => 2 * chi (dual K) * z.arg - period (dual K)) : HField → HField) :=
    N9_5Fin.meas_pull hB hg
  have hn : Measurable fun T : HField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  refine ⟨(hn.comp hme).aemeasurable, ?_⟩
  have e : (rootSigned K x : HField → HField) = (fun T : HField => -T) ∘
      pullAdd hWin (fun z => (x : ℂ) - z⁻¹) (fun z => 2 * chi (dual K) * z.arg - period (dual K)) := rfl
  rw [e, ← Measure.map_map hn hme, Side.rootLaw, N9_5Fin.pull_law hU hU hB hm hg]
  refine (N34_5FinDsk.neg_law hU (hm.add hg)).trans ?_
  rw [Word.field]
  refine N15_6.gffLaw_congr fun z hz => ?_
  have h2 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK0
  have h3 : chi (dual K) = (crit K + 2) * lam K / π := by rw [← h2]; field_simp
  cases s
  · refine Eq.trans ?_ (N9_5Fin.mean_adj K (K - 6) 0 hz).symm
    show -((period (dual K) - lam K) + (2 * chi (dual K) * z.arg - period (dual K))) = _
    unfold N9_5Fin.two period
    rw [h3]; unfold crit; field_simp; ring
  · refine Eq.trans ?_ (N9_5Fin.mean_adj K 0 (K - 6) hz).symm
    show -(lam K + (2 * chi (dual K) * z.arg - period (dual K))) = _
    unfold N9_5Fin.two period
    rw [h3]; unfold crit; field_simp; ring

end IGBlueprint.Lib.N57_1Fin
