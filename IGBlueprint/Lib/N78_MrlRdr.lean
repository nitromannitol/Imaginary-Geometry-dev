import IGBlueprint.Lib.N79_1CloTwo
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.Lib.N79_1FedRwlFlt
import IGBlueprint.Lib.N79_1CovPts

/-!
# Node 78.1, `RealStep`: readers of the lines near a real point

`Flat b c ε v`: the steps `b` have the one value `v` in the half disc about `-c`. `rd`: one function of the field in this half disc which gives the lines of
the constant data `v` and the lines of `b`. `line_out`: the line stopped at this half disc is a piece of the line stopped at a half disc about its start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mrl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Reads)
open IGBlueprint.Lib.N79_1FedPsd (flat)
open IGBlueprint.Lib.N79_1FedRwl (flat_valid)
open IGBlueprint.Lib.N79_1Cov (discOut)
open IGBlueprint.AnnularCut (halfDisc)

attribute [-instance] curveTopology

variable {q : ℝ} {b : Steps} {v : ℝ}

/-- In the half disc about `-c` the data have the one value `v`. -/
def Flat (b : Steps) (c ε v : ℝ) : Prop := ∀ s : ℝ, |s + c| < ε → s ∉ b.changes → b.value s = v

theorem Flat.unique {c ε v' : ℝ} (hε : 0 < ε) (h : Flat b c ε v) (h' : Flat b c ε v') : v = v' := by
  obtain ⟨s, h1, h2⟩ := ((Ioo_infinite (show -c - ε < -c + ε by linarith)).sdiff b.changes.finite_toSet).nonempty
  have h3 : |s + c| < ε := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  exact (h s h3 h2).symm.trans (h' s h3 h2)

/-- The reader of the line from `-y`, for the constant data and for `b`. -/
def rd (q : ℝ) (b : Steps) (c ε y : ℚ) : Fld (halfDisc c ε) → Curve :=
  Classical.epsilon fun F => ∃ v : ℝ, Flat b c ε v ∧ Reads q (flat v) c ε y F ∧ Reads q b c ε y F

theorem ready_of_flat (hq : flowing q) (hb : b.valid) {c ε y : ℚ} (hF : Flat b c ε v) (hy : |(y : ℝ) - c| < ε)
    (hr : ((flat v).word q (-(y : ℝ)) 0).ready) : (b.word q (-(y : ℝ)) 0).ready :=
  N79Transfer.ready_agree hq.1 (flat_valid v) hb (c := (c : ℝ)) (R := (ε : ℝ)) (fun t ht _ h => (hF t ht h).symm) (N79_1Clo.neg_near hy) hr

theorem rd_spec (hq : flowing q) (hb : b.valid) {c ε y : ℚ} (hF : Flat b c ε v) (hy : |(y : ℝ) - c| < ε)
    (hr : ((flat v).word q (-(y : ℝ)) 0).ready) : Reads q (flat v) c ε y (rd q b c ε y) ∧ Reads q b c ε y (rd q b c ε y) := by
  have hε : (0 : ℝ) < ε := (abs_nonneg _).trans_lt hy
  obtain ⟨F, h1, h2, h3⟩ := N79_1Clo.two_readers hq (flat_valid v) hb (-(y : ℝ)) 0 c ε hr (ready_of_flat hq hb hF hy hr) (N79_1Clo.neg_near hy)
    fun t ht _ h => (hF t ht h).symm
  obtain ⟨v', a1, a2, a3⟩ := Classical.epsilon_spec (p := fun F => ∃ v : ℝ, Flat b c ε v ∧ Reads q (flat v) c ε y F ∧ Reads q b c ε y F)
    ⟨F, v, hF, ⟨h1, h2⟩, ⟨h1, h3⟩⟩
  obtain rfl := hF.unique hε a1
  exact ⟨a2, a3⟩

/-- The line stopped at the half disc about `-c` is a piece of the line stopped at the half disc of radius `2ε` about `-y`. -/
theorem line_out (L : Curve) {c ε y : ℝ} (hy : |y - c| < ε) :
    (L.through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ).subarc (L.through (discOut (-y) (2 * ε))) := by
  refine N79_1Clo.through_subarc L (compl_subset_compl.2 (image_mono fun ζ hζ => ⟨hζ.1, ?_⟩))
  have h1 : ‖ζ - ((-y : ℝ) : ℂ)‖ ≤ ‖ζ + c‖ + ‖((y - c : ℝ) : ℂ)‖ := by
    rw [show ζ - ((-y : ℝ) : ℂ) = (ζ + c) + ((y - c : ℝ) : ℂ) by push_cast; ring]; exact norm_add_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [hζ.2]

end IGBlueprint.Lib.N78_Mrl
