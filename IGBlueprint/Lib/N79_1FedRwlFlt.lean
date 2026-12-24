import IGBlueprint.Lib.N79_1FedRwlLaw
import IGBlueprint.Lib.N79_1CloEdg
import IGBlueprint.Lib.N79_1PosStaCodE
import IGBlueprint.Lib.N27_5FinHRTip

/-!
# `LinePart` of node 79.1: the lines of a constant

`flat_spec`: `flatLine` reads the line. `flat_big`: almost surely, for all rational data at once, `flatLine` is a simple curve in its half disc, and the line of
a smaller half disc is an arc of the line of the larger one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedRwl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Reads)
open IGBlueprint.Lib.N79_1FedPsd (flat flatLine)
open IGBlueprint.Lib.N79_1FedCon (mem_disc disc_le)
open IGBlueprint.Lib.N79_1Clo (InHalf stopped_in line_geom neg_near through_subarc)
open IGBlueprint.AnnularCut (halfDisc)

variable {q : ℝ}

theorem flat_valid (v : ℝ) : (flat v).valid := fun _ _ => Eventually.of_forall fun _ => rfl

theorem flat_spec (hq : flowing q) (v : ℝ) {c ε y : ℚ} (hy : |(y : ℝ) - c| < ε) (hr : ((flat v).word q (-(y : ℝ)) 0).ready) :
    Reads q (flat v) c ε y (flatLine q v c ε y) :=
  Classical.epsilon_spec (p := Reads q (flat v) c ε y)
    (HalfDiscLine.exists_stopped_line_reader hq (flat_valid v) (-(y : ℝ)) 0 c ε hr (neg_near hy))

theorem restrict_twice {U A B : Window} (hAB : A ≤ B) (hBU : B ≤ U) (h : Fld U) : restrictField A (restrictField B h) = restrictField A h := by
  rw [← N79_1PosSta.pull_restrict hBU, N27_5FinHR.restrict_pull (f := fun z => z) hAB differentiableOn_id (injOn_id _) (fun _ hz => hBU hz) continuousOn_const,
    N79_1PosSta.pull_restrict (hAB.trans hBU)]

theorem small_le {c ε c₁ ε₁ : ℝ} (h : |c₁ - c| + ε₁ ≤ ε) {ζ : ℂ} {r : ℝ} (hr : ‖ζ + c₁‖ < ε₁ + r) : ‖ζ + c‖ < ε + r := by
  have h1 : ‖ζ + c‖ ≤ ‖ζ + c₁‖ + ‖((c₁ - c : ℝ) : ℂ)‖ := by
    rw [show ζ + (c : ℂ) = (ζ + c₁) - ((c₁ - c : ℝ) : ℂ) by push_cast; ring]; exact norm_sub_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith

theorem small_win {c ε c₁ ε₁ : ℝ} (h : |c₁ - c| + ε₁ ≤ ε) : halfDisc c₁ ε₁ ≤ halfDisc c ε := fun z hz => by
  have h1 := mem_disc.1 (show z ∈ points (halfDisc c₁ ε₁) from hz)
  exact mem_disc.2 ⟨h1.1, by simpa using small_le h (ζ := z) (r := 0) (by simpa using h1.2)⟩

/-- What holds for the lines of a field `G` in the half disc. -/
def Lines (q v : ℝ) (c ε : ℚ) (G : Fld (halfDisc c ε)) : Prop :=
  (∀ y : ℚ, |(y : ℝ) - c| < ε → ((flat v).word q (-(y : ℝ)) 0).ready → InHalf c ε y (flatLine q v c ε y G)) ∧
    ∀ c₁ ε₁ y : ℚ, |(y : ℝ) - c₁| < ε₁ → |(c₁ : ℝ) - c| + ε₁ ≤ ε → ((flat v).word q (-(y : ℝ)) 0).ready →
      (flatLine q v c₁ ε₁ y (restrictField (halfDisc c₁ ε₁) G)).subarc (flatLine q v c ε y G)

theorem near_mono {c ε c₁ ε₁ y : ℝ} (h : |c₁ - c| + ε₁ ≤ ε) (hy : |y - c₁| < ε₁) : |y - c| < ε := by
  have := abs_sub_le y c₁ c; linarith

theorem flat_big (hq : flowing q) (v : ℝ) (c ε : ℚ) : ∀ᵐ h ∂(flat v).law, Lines q v c ε (restrictField (halfDisc c ε) h) := by
  have hv := flat_valid v
  refine Eventually.and (ae_all_iff.2 fun y => ?_) (ae_all_iff.2 fun c₁ => ae_all_iff.2 fun ε₁ => ae_all_iff.2 fun y => ?_)
  · by_cases h : |(y : ℝ) - c| < ε ∧ ((flat v).word q (-(y : ℝ)) 0).ready
    · filter_upwards [(flat_spec hq v h.1 h.2).2, line_geom hq hv h.2] with g g1 g2 _ _
      rw [g1]; exact stopped_in g2.1 g2.2.1 g2.2.2 h.1
    · exact Eventually.of_forall fun g h1 h2 => absurd ⟨h1, h2⟩ h
  · by_cases h : |(y : ℝ) - c₁| < ε₁ ∧ |(c₁ : ℝ) - c| + ε₁ ≤ ε ∧ ((flat v).word q (-(y : ℝ)) 0).ready
    · filter_upwards [(flat_spec hq v h.1 h.2.2).2, (flat_spec hq v (near_mono h.2.1 h.1) h.2.2).2] with g g1 g2 _ _ _
      rw [restrict_twice (small_win h.2.1) (disc_le _ _), g1, g2]
      refine through_subarc _ (compl_subset_compl.2 (image_mono fun ζ hζ => ⟨hζ.1, ?_⟩))
      simpa using small_le h.2.1 (ζ := ζ) (r := 0) (by simpa using hζ.2)
    · exact Eventually.of_forall fun g h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h

end IGBlueprint.Lib.N79_1FedRwl
