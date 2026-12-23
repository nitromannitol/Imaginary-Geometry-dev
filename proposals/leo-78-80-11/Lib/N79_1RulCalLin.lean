import IGBlueprint.Lib.N62_8FinSt
import IGBlueprint.Lib.N62_8FinRig
import IGBlueprint.Lib.N79_1CloEdg
import IGBlueprint.Lib.N6_3FinLines

/-!
# Node 79.1, `CalStep`: the lines of the edge with their absolute heights

`Held k x θ g Y`: the path of the stage `Y` is a simple curve of the closed half-plane which leaves the real line at once, and at each of its times
in the open half-plane the field `g`, read from the root `x`, has its flow line heights on both sides, also after contacts with the real line.
`ae_held`: a line of a half-plane field is such a path, moved to its root. `ae_edge`: so an edge line of the strip is the quarter turn of such a path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N79_1RulCal

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1Clo (lineIn lineIn_spec ae_lineIn edge_transfer InHalf)

attribute [-instance] curveTopology

variable {k : ℝ}

/-- The path of a stage with its absolute heights in the field `g`, read from the root `x`. -/
structure Held (k x θ : ℝ) (g : HField) (Y : Stage) : Prop where
  simple : Y.path.Simple
  start : Y.path.run 0 = pt 0
  upper : Y.path.trace ⊆ closure half
  finite : ∀ t ∈ Ico (0 : ℝ) 1, Y.path.run t ≠ pole
  leaves : ∀ s t : ℝ, 0 ≤ s → s < t → t < 1 → ∃ r ∈ Ioo s t, Y.path.run r ∈ half
  banked : ∀ r ∈ Ioo (0 : ℝ) 1, Y.path.run r ∈ half → Banked k (fromRoot k x θ g) (boundaryPassage k 0 Y.path) r

/-- **A line of a half-plane field has its absolute heights at all its times.** -/
theorem ae_held (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} (hw : (b.word k x θ).ready) :
    ∀ᵐ g ∂b.law, ∃ Y : Stage, Held k x θ g Y ∧ b.line k x θ g = Y.path.map (translate (x : ℂ)) := by
  have := N42_1Fin.prob_law hk hb
  obtain ⟨S, hS, -⟩ := rigidStep hk
  obtain ⟨E, -, e1, e2⟩ := stageStepD hk S hS
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨h', X, hT, -, -, hlaw, -, -⟩ := N5_2Fin.flow_stage hk.1 hF
  have hP : PathOf k (b.word k x θ) b.law h' fun g => (X g).path := by
    have h1 := N4_1.aemeasurable_pathPair hk.1 hw.1
    refine ⟨AEMeasurable.comp_aemeasurable (g := fun a : Stage × HField => (a.1.path, a.2)) (by rw [hlaw.2]; exact h1) hlaw.1, ?_⟩
    unfold paired
    rw [← hlaw.2]
    exact (AEMeasurable.map_map_of_aemeasurable (by rw [hlaw.2]; exact h1) hlaw.1).symm
  have h2 := N79_1PosSta.ae_graph hk hw
  rw [← (N79_1Clo.moved_law hk hb hw).2] at h2
  have h1 := e1 _ hw
  rw [← hlaw.2] at h1
  filter_upwards [ae_of_ae_map hlaw.1 h1, N6_3Fin.ae_graph hk.1 hw.1 hP, ae_of_ae_map (N79_1Clo.moved_law hk hb hw).1 h2]
    with g g1 g2 g3
  have he : fromRoot k x θ g = h' g := N27_4Fin.translate_eq (hT g)
  have hG := (e2 _ g1).toStageGoodC.toStageGood
  have g4 : graphPath k (b.word k x θ) (fromRoot k x θ g) = (X g).path := by rw [he]; exact g2
  refine ⟨X g, ⟨g4 ▸ g3.1, hG.start, hG.upper, hG.finite, hG.leaves, by rw [he]; exact hG.banked⟩, ?_⟩
  rw [← g4]; rfl

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {c ε y : ℝ}

/-- The edge line is a stopped line of a half-plane field which is the field of the strip in the half disc. -/
def Edged (p : PairParameters) (I : AnnularCut) (s : Bool) (c ε y : ℝ) (f : Fld (halfDisc c ε)) : Prop :=
  ∃ (g : HField) (Y : Stage), restrictField (halfDisc c ε) g = f ∧ Held p.q (-y) (pathAngle p s) g Y ∧
    lineIn p I s c ε y f = (Y.path.map (translate ((-y : ℝ) : ℂ))).through (halfD c ε)ᶜ ∧ InHalf c ε y (lineIn p I s c ε y f)

/-- **The edge lines of the strip.** -/
theorem ae_edge (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (hy : |y - c| < ε)
    (hW : (edgeWord p I s c ε y).ready) : ∀ᵐ h ∂I.gaussian p, Edged p I s c ε y (I.edgeField p h c ε) := by
  refine edge_transfer hI h0 hε ?_
  filter_upwards [ae_held hp.1 (edgeSteps_spec p I c ε).1 hW, (lineIn_spec hp hy hW).2, ae_lineIn hp hy hW] with g ⟨Y, g1, g2⟩ g3 g4
  exact ⟨g, Y, rfl, g1, by rw [g3, g2], g4⟩

end IGBlueprint.Lib.N79_1RulCal
