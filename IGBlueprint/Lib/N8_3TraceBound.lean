import IGBlueprint.Lib.N8_2Up
import InteractingSLE.Spec.Supplement.GW2RzChain
import InteractingSLE.Spec.Supplement.G12RemSwallow
import InteractingSLE.Spec.Supplement.GB7aCmpPath

/-!
# Node 8.3, piece D: the trace is bounded by the driver
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib

/-- A generated stage with continuous driver keeps its trace within `M + 3√t`. -/
theorem norm_eta_le {a : Stage} (hg : a.generated) (hW : Continuous a.realDriver)
    (hW0 : a.realDriver 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) t, |a.realDriver s| ≤ M) {u : ℝ≥0} (hu : u ≤ t) :
    ‖a.η u‖ ≤ M + 3 * √t := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, t.coe_nonneg⟩)
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [hg.1.1, norm_zero]
    positivity
  have hu0' : (0 : ℝ) < u := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu0)
  obtain ⟨L, htL, hLζ⟩ := exists_between ht
  have hLtop : L ≠ ⊤ := ne_top_of_lt hLζ
  have hL0 : (L.toNNReal : ℝ≥0∞) = L := ENNReal.coe_toNNReal hLtop
  have htL0 : t < L.toNNReal := ENNReal.coe_lt_coe.1 (hL0.symm ▸ htL)
  have hL0ζ : (L.toNNReal : ℝ≥0∞) ≤ a.life := (hL0.symm ▸ hLζ).le
  have hL : InteractingSLE.IsLoewnerTraceLT a.realDriver (L.toNNReal : ℝ)
      (fun s : ℝ => a.η s.toNNReal) :=
    InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hg.1 hL0ζ fun _ _ _ => rfl
  have h1 := InteractingSLE.Supp7.G12.trace_mem_closure_fwdHull hW hW0 hL hu0'
    (NNReal.coe_lt_coe.2 (hu.trans_lt htL0))
  have h2 := InteractingSLE.Theorem14.GW2Rz.fwdHull_subset_closedBall_start hW hu0' (M := M)
    fun r hr => by
      rw [hW0, sub_zero]
      exact hM r ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.2 hu)⟩
  have h3 := closure_minimal h2 Metric.isClosed_closedBall h1
  rw [Metric.mem_closedBall, hW0, Complex.ofReal_zero, dist_zero_right] at h3
  simp only [Real.toNNReal_coe] at h3
  exact h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 hu)) (by norm_num)))

/-- A stage which never reaches `D < R` is followed through its whole lifetime. -/
theorem agree_of_not_reach {w : Word} {R D : ℝ} {a b : Stage} (hag : N8_2Up.AgreeWithin w R a b)
    (ha : a.generated) (hDR : D < R)
    (hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ‖a.η t‖ < D) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ a.life) : (t : ℝ≥0∞) ≤ b.life ∧ b.η t = a.η t ∧
      ((t : ℝ≥0∞) = a.life → b.life = a.life) := by
  have h := hag t ht fun u hu =>
    ((hlt u ((ENNReal.coe_le_coe.2 hu).trans ht)).trans hDR).le
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

end IGBlueprint.Lib.N8_3
