import IGBlueprint.Lib.N79_1FedMrgLin
import IGBlueprint.Lib.N79_1FedConLaw
import IGBlueprint.Lib.N79HalfDiscLine

/-!
# `follows_edge` of node 79.1: lines of a field with constant data in a half disc

`rdF`: the line from the height `y` as a function of the field in the half disc. `fineSet`: a measurable set of fields in the half disc, of full measure
for constant data, on which these functions give lines with the heights of a flow line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1FedMrg (Turns ae_turns)

variable {q v c ε : ℝ}

/-- The constant data. -/
def flat (v : ℝ) : Steps := ⟨fun _ => v, ∅⟩

theorem flat_valid : (flat v).valid := fun _ _ => Eventually.of_forall fun _ => rfl

/-- The line from the height `y`, read in the half disc. -/
def rdF (q v c ε y : ℝ) : Fld (halfDisc c ε) → Curve := Classical.epsilon fun F => Reads q (flat v) c ε y F

theorem rdF_reads (hq : flowing q) {y : ℝ} (hy : |y - c| < ε) (hr : ((flat v).word q (-y) 0).ready) : Reads q (flat v) c ε y (rdF q v c ε y) :=
  Classical.epsilon_spec (p := fun F => Reads q (flat v) c ε y F) (HalfDiscLine.exists_stopped_line_reader hq flat_valid (-y) 0 c ε hr (by
    rw [show -y + c = -(y - c) by ring, abs_neg]; exact hy))

/-- The lines from the rational heights are lines of a half-plane field, with its heights. -/
def Fine (q v c ε : ℝ) (g : Fld (halfDisc c ε)) : Prop := ∀ y : ℚ, |(y : ℝ) - c| < ε → ((flat v).word q (-(y : ℝ)) 0).ready →
  ∃ (G : HField) (S : ℝ → ℝ → ℝ), restrictField (halfDisc c ε) G = g ∧
    rdF q v c ε y g = ((flat v).line q (-(y : ℝ)) 0 G).through (halfD c ε)ᶜ ∧ Turns q G ((flat v).line q (-(y : ℝ)) 0 G) (-(y : ℝ)) S

theorem disc_half : halfDisc c ε ≤ hWin := fun _ hz => (N79_1FedCon.mem_disc.1 hz).1

theorem fine_ae (hq : flowing q) : ∀ᵐ G ∂(flat v).law, Fine q v c ε (restrictField (halfDisc c ε) G) := by
  refine ae_all_iff.2 fun y => ?_
  by_cases h : |(y : ℝ) - c| < ε ∧ ((flat v).word q (-(y : ℝ)) 0).ready
  · filter_upwards [(rdF_reads hq h.1 h.2).2, ae_turns hq flat_valid h.2] with G h1 ⟨S, h2⟩ _ _
    exact ⟨G, S, rfl, h1, h2⟩
  · exact .of_forall fun G h1 h2 => absurd ⟨h1, h2⟩ h

theorem exists_fine (hq : flowing q) : ∃ E : Set (Fld (halfDisc c ε)), MeasurableSet E ∧ (∀ g ∈ E, Fine q v c ε g) ∧
    ∀ᵐ G ∂(flat v).law, restrictField (halfDisc c ε) G ∈ E := by
  have hP := HalfDiscLine.prob_steps (flat_valid (v := v))
  have hm : Measurable (restrictField (halfDisc c ε) : HField → Fld (halfDisc c ε)) := N79Transfer.measurable_restrict disc_half
  have h1 : ∀ᵐ g ∂(flat v).law.map (restrictField (halfDisc c ε)), Fine q v c ε g :=
    N22_1Fin.ae_map_of_ae' hm (N37_4Fin.stdAe_std _) (N37_4Fin.stdAe_std _) (fine_ae hq)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  refine ⟨Nᶜ, hNm.compl, fun g hg => by_contra fun h => hg (hN h), ?_⟩
  exact ae_of_ae_map hm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0)

/-- A measurable set of good fields. -/
def fineSet (q v c ε : ℝ) : Set (Fld (halfDisc c ε)) :=
  if h : flowing q then (exists_fine (v := v) (c := c) (ε := ε) h).choose else ∅

theorem fineSet_spec (hq : flowing q) : MeasurableSet (fineSet q v c ε) ∧ (∀ g ∈ fineSet q v c ε, Fine q v c ε g) ∧
    ∀ᵐ G ∂(flat v).law, restrictField (halfDisc c ε) G ∈ fineSet q v c ε := by
  unfold fineSet
  rw [dite_eq_left hq]
  exact (exists_fine (v := v) (c := c) (ε := ε) hq).choose_spec

end IGBlueprint.Lib.N79_1Fed.Taf
