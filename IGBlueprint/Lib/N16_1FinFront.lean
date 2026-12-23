import IGBlueprint.Lib.N16_1FinDrv
import IGBlueprint.Lib.N9_2Path
import IGBlueprint.Lib.N15_1Back
import InteractingSLE.Frozen.Spec.IsCenteredCounterflowDriver_boundaryWalks_frontiers
import InteractingSLE.Frozen.Spec.exists_isStagedHistory

/-!
# Node 16.1: the left frontier of a boundary-filling counterflow

`exists_left`: for a field with two boundary values and a complete centred counterflow, if the angle
`π/2` flow line from `0` has legal weights, it is a chord `A` whose finite points lie in the completed range
of the counterflow, and the range misses the left side of `A` (IG I, Theorem 1.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open InteractingSLE

theorem Nice.mem_trace {a : Stage} (h : Nice a) {p : Sph} :
    p ∈ a.path.trace ↔ p = pole ∨ ∃ t, pt (a.η t) = p := by
  rw [N9_2Path.trace_path h.1]
  constructor
  · rintro ⟨u, hu, rfl⟩
    unfold Stage.fromTime
    split_ifs with h1
    · exact Or.inr ⟨_, rfl⟩
    · left; simp [Stage.endPoint, h.2.1]
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [Stage.fromTime, Stage.endPoint, h.2.1]⟩
    · refine ⟨N15_1.tauI t, (N15_1.tauI t).2, ?_⟩
      have hr : (N15_1.tauI t : ℝ) / (1 - N15_1.tauI t) = t := by
        have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
        show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
        field_simp; ring
      simp only [Stage.fromTime, N15_1.tau_lt_one, ite_true, hr, Real.toNNReal_coe]

theorem Nice.finiteTrace {a : Stage} (h : Nice a) : a.path.finiteTrace = range a.η := by
  ext z
  show pt z ∈ a.path.trace ↔ _
  rw [h.mem_trace]
  constructor
  · rintro (h | ⟨t, ht⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact ⟨t, OnePoint.coe_injective ht⟩
  · rintro ⟨t, rfl⟩; exact Or.inr ⟨t, rfl⟩

theorem Nice.completed {a : Stage} (h : Nice a) :
    (a.path.map exchange).finiteTrace = counterflowCompletedRange a.W :=
  N15_1.finiteTrace_counterflow h.1 h.2.1 h.2.2.1 h.2.2.2

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **The left frontier.** -/
theorem exists_left {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {b : ℝ → ℝ} {J : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
    (hh : IsGFFWithBoundaryData P h b J) {W' : ℝ≥0 → Ω → ℝ} {ζ' : Ω → ℝ≥0∞}
    (hcf : IsCenteredCounterflowDriver κ P h W' ζ') (hζ' : ∀ᵐ ω ∂P, ζ' ω = ⊤)
    (hl : (flowWord κ b J (Real.pi / 2)).legal) :
    ∃ A : Ω → Curve, AEMeasurable A P ∧ P.map A = chordal κ (flowWord κ b J (Real.pi / 2)) ∧
      ∀ᵐ ω ∂P, (A ω).finiteTrace ⊆ counterflowCompletedRange (fun t => W' t ω) ∧
        counterflowCompletedRange (fun t => W' t ω) ∩ leftSideOf (A ω).finiteTrace = ∅ := by
  obtain ⟨E, hE⟩ := exists_isStagedHistory hκ hκ4 b J hb hh
  set spec := boundaryWalkSpec b J (Real.pi / 2) false with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec b J
      ⟨by linarith [Real.pi_pos], le_rfl⟩ false
  have hF : IsFlowLineDriver κ b J (Real.pi / 2) P h (fun t ω => (E spec 0 ω).1 t)
      (fun ω => (E spec 0 ω).2) := by
    refine IsStagedHistory.isFlowLineDriver_first hκ hb hh (hE spec hprog).1 rfl (t := ⊤)
      (rest := (spec.2.2).tail) ?_
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  obtain ⟨h1, h2, h3⟩ := driver_path hκ hF hl
  refine ⟨_, h1, h2, ?_⟩
  filter_upwards [h3, IsCenteredCounterflowDriver.boundaryWalks_frontiers hκ hκ4 b J hb hh hcf hζ' E
    (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2)] with ω h4 h5
  obtain ⟨h6, a, ha, haW, haP⟩ := h4
  have e : ExplState.physSet κ b J spec (fun k => E spec k ω) =
      (drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2).finiteTrace := by
    rw [AuditFix.Frontier.physSet_boundaryWalkSpec_of_top κ b J _ false h6, haP, ha.finiteTrace]
    have h7 := ha.tipSet
    rw [haW] at h7
    rw [show Chart.id.tipSet (E spec 0 ω).1 ⊤ = range a.η from h7]
    exact singleton_union.trans (insert_eq_of_mem ⟨0, ha.trace.1⟩)
  rw [← e]
  exact h5.2.1

end IGBlueprint.Lib.N16_1Fin
