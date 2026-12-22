import IGBlueprint.Lib.N27_3PanelCover
import IGBlueprint.Lib.N27_3CapClosed
import IGBlueprint.Lib.N27_3TrackTurns
import IGBlueprint.Lib.N27_3_FieldTransfer

/-! Node 27.3, piece `panelCoverNear`: the assembly with the three parts
`trackTurns`, `fieldTransfer` and `capReading` supplied. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem panelCoverNear (hk : flowing k) (hc : ChartCodes) (hf : FlatTransition)
    (ho : OwnTests k) (hb : CollarTest)
    (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (L : Set Window) (hl : DiskList V L)
    (R : CutCode → Ω → Store d.U) (M : CutCode → Ω → Fld d.U)
    (hs : ∀ c, Saved d P z h γ c (R c) (M c)) :
    ∃ B : Set (Panel d.U), B.Countable ∧
      ∀ᵐ x ∂P, let a := fun i => Passage.ray d.U (z i) (γ x i) k (θ i);
        ∀ l r m n T s t, ClearPair V (a 0) (a 1) l r m n →
          s ∈ Ioo l T → T < r → t ∈ Ioo m n → (a 0).firstAt (a 1) T s t →
          ∀ d' ∈ Ioo l s, ∃ w ∈ B, ∃ u ∈ Ioo l d', ∃ v ∈ Ioo m t, ∃ p q,
            Usable k P (R w.c) (fun y => h y - M w.c y) w x
              (restrictField V (h x)) (a 0) (a 1) u r v n T s t p q :=
  panelCoverNear_of_parts trackTurns fieldTransfer capReading hk hc hf ho hb d P z θ h γ hF
    V hV L hl R M hs

end IGBlueprint.Lib.N27_3
