import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N27_3_LineFlow

/-! Node 27.3: definitions of the root check of the strict height bounds. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

def weightAt (k : ℝ) (g : GatePair) (e : Side) : ℝ :=
  e.sign * g.height k / lam k - 2


abbrev BankCode := ℕ → ℝ


structure Shore where
  side : Side
  x : ℝ
  hx : x ∈ side.ray
  W : Window
  sub : W ≤ hWin
  R : HField → BankCode
  J : BankCode × HField → Fld W
  F : BankCode → ℂ → ℂ
  S : Set (BankCode × HField)
  mr : Measurable R
  mj : Measurable J
  ms : MeasurableSet S


def Shore.word (p : Shore) (m : ℝ) := Word.one p.side p.x m


def ReadsBank (k : ℝ) (g : GatePair) (h : HField) (e : Side)
    (t : ℝ) (p : Shore) : Prop :=
  let μ := g.steps.law
  let i := p.R h
  let w := p.word (weightAt k g e)
  let B := g.second k h
  ∃ _ : IsProbabilityMeasure μ, p.side = e.opp ∧
  (condDistrib (id : HField → HField) p.R μ i).map (fun f => p.J (i,f)) ≪
    (w.field k).map (restrictField p.W) ∧
  (∀ᵐ f ∂w.field k, (i,f) ∈ p.S) ∧
  (∃ y : ℝ, p.side.sign * p.x < p.side.sign * y ∧
    Tendsto (fun u => pt (p.F i (B.pos u))) (𝓝[<] t) (𝓝 (realPt y))) ∧
  ∀ f : HField, (i,f) ∈ p.S → restrictField p.W f = p.J (i,h) →
    ∀ u ∈ Ioo 0 t, pt (p.F i (B.pos u)) ∈ (graphPath k w f).trace


end IGBlueprint.Lib.N27_3
