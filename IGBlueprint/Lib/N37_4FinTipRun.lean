import IGBlueprint.Lib.N37_4FinTipAcv

/-!
# Node 37.4: the two halves of `TipPath`

`TipHeights`: in each view at the tip the mean has the heights of the chord without forces, for one choice of the logarithm and the angle.
`TipTrace`: if the heights are as they should be, then the ray after the tip is the path of the field in the view.
`tipPath_from`: the two give `TipPath`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin LQGMetric

/-- `M` is the harmonic mean of the field given the stopped part `c`. -/
def MeanAt (C : Window) (c : Curve) (J : Measure (Reply C)) (M : Fld C) : Prop :=
  GreenGiven J ⊥ Prod.snd (fun _ => M) (fun _ => points (win (points C \ c.finiteTrace))) ∧ HarmonicDist M (points (win (points C \ c.finiteTrace)))

/-- **The heights in the views at the tip.** -/
def TipHeights : Prop := TipFib fun p θ C c J => ∀ M : Fld C, MeanAt C c J M → ∀ v : SlitView, v.atTip (win (points C \ c.finiteTrace)) c →
  ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), bankHeights v p (θ 1) 0 0 L α M

/-- **The path in the views at the tip**, once the heights are known. -/
def TipTrace : Prop := TipFib fun p θ C c J => ∀ M : Fld C, MeanAt C c J M → ∀ v : SlitView, v.atTip (win (points C \ c.finiteTrace)) c →
  ∀ (L : ℂ → ℂ) (α : ℂ → ℝ), bankHeights v p (θ 1) 0 0 L α M → traced v p (θ 1) 0 0 L α c J

/-- **The assembly.** -/
theorem tipPath_from (h1 : TipHeights) (h2 : TipTrace) : TipPath := by
  intro p U Ω _ d m P hd K hK
  filter_upwards [h1 d m P hd K hK, h2 d m P hd K hK] with a e1 e2 d' hdv hni h0 S hS K' hK'
  filter_upwards [e1 d' hdv hni h0 S hS K' hK', e2 d' hdv hni h0 S hS K' hK'] with c f1 f2 M hM1 hM2 v hv
  obtain ⟨L, α, hb⟩ := f1 M ⟨hM1, hM2⟩ v hv
  exact ⟨L, α, hb, f2 M ⟨hM1, hM2⟩ v hv L α hb⟩

end IGBlueprint.Lib.N37_4Fin
