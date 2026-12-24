import IGBlueprint.Lib.N40_4FinFbs
import IGBlueprint.Lib.N56_8FinRed
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N5_2FinP

/-!
# A boundary flow line is the stage sample of its field

For a boundary flow line `X` from `x` at angle `θ` of a field `h`, let `h'` be `h` translated to the start, with `θ χ` added.
Then `h'` has the law of the field of the gate word of `(x, θ)`,
the line is the graph reading of `h'` translated back to `x`, and, when the word is legal, it is the path of the stage sample of `h'` translated back to `x`.
No validity of the boundary data is assumed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k x θ : ℝ} {b : Steps}
  {h : Ω → HField} {X : Ω → Curve}

/-- The field seen from the start of the line. -/
def startField (k x θ : ℝ) (h : HField) : HField :=
  pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h

/-- **The line is read from the field.** The translated field has the law of the word field, and the line is its graph reading. -/
theorem line_graph (hk : 0 < k) (hX : BoundaryLine k b x θ P h X) :
    HasLawOn P (fun ω => startField k x θ (h ω)) ((b.word k x θ).field k) ∧
      ∀ᵐ ω ∂P, X ω = b.line k x θ (h ω) := by
  obtain ⟨-, η, ζ, hF, hA⟩ := hX
  have hw : (b.word k x θ).ordered := word_ordered b k x θ
  obtain ⟨h', hT, hm, hP'⟩ := N5_2Fin.flow_path hk hF hA
  have h2 : (fun ω => startField k x θ (h ω)) = h' := funext fun ω => N27_4Fin.translate_eq (hT ω)
  have hlaw : P.map h' = (b.word k x θ).field k := by
    have e := AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP'.1
    have hg : Measurable fun g : HField => (graphPath k (b.word k x θ) g, g) :=
      (N15_6.fieldGraph_graphPath hk hw).1.prodMk measurable_id
    rw [hP'.2, ← N5_2Fin.graph_pair hk hw, Measure.map_map measurable_snd hg] at e
    exact e.symm.trans Measure.map_id
  refine ⟨h2 ▸ ⟨hm.aemeasurable, hlaw⟩, ?_⟩
  filter_upwards [N6_3Fin.ae_graph hk hw hP'] with ω h1
  show X ω = (graphPath k (b.word k x θ) (startField k x θ (h ω))).map (translate x)
  rw [congrFun h2 ω, h1, N6_3Fin.map_translate_back]

/-- **The line is the stage sample of its field**, when the word is legal. -/
theorem line_stage (hk : flowing k) (hX : BoundaryLine k b x θ P h X) (hr : (b.word k x θ).ready) :
    ∀ᵐ ω ∂P, X ω = (sampleStage (k, b.word k x θ, startField k x θ (h ω))).path.map (translate x) := by
  obtain ⟨hlaw, hline⟩ := line_graph hk.1 hX
  have h1 := N40_4Fin.smp_graph hk hr
  rw [← hlaw.2] at h1
  filter_upwards [hline, ae_of_ae_map hlaw.1 h1] with ω h2 h3
  rw [h2, h3]
  rfl

end IGBlueprint.PrintedIV
