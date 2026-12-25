import MoT.SrfOpen
import MoT.S13C0Def

/-!
# 13.P1, words: the length on one edge; what one cut says about `P_w`

`LengthReadings` speaks of both rays at once. A piece of a cut has at first a length on its outer ray only, so its readings are written for an open
set `J` of the line: `J` is one ray, or both.
-/

set_option autoImplicit false
noncomputable section

open scoped ENNReal
open MeasureTheory Set Filter Topology IGBlueprint

namespace MoT.S13P1

/-- **The length on the edge `J`** exists and follows every chart which carries an open set `I` of the line into `J` (the limit exists there), has no
atoms and full support. -/
structure EdgeReads (γ : ℝ) (J : Set ℝ) (h : HField) : Prop where
  chart : ∀ ψ : ℂ → ℂ, Conf ψ hWin hWin → ∀ I : Set ℝ, IsOpen I → ∀ g : ℝ → ℝ,
    (∀ x ∈ I, g x ∈ J ∧ Tendsto ψ (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) →
    QuantumZipper.IsVagueLimitOnR I (lenSeq γ (chg γ hWin ψ h)) (qLenOn γ I (chg γ hWin ψ h)) ∧
      ∀ B ⊆ I, MeasurableSet B → qLenOn γ I (chg γ hWin ψ h) B = qLenOn γ J h (g '' B)
  diffuse : diffuseSupport J (qLenOn γ J h)

/-- What every cut of a thick wedge says about the chain of `P_w`: different labels, areas, finite earlier areas; for a thin weight there are
infinitely many beads, all of finite area. -/
structure Base (γ w : ℝ) (r : RawChain HField) : Prop where
  labels : S13C0.Labelled r
  area : ∀ i l h, r i = some (l, h) → AreaReadings γ h ∧ ∀ x, qArea γ h (Metric.ball 0 x) < ⊤
  prefix_area : ∀ i, (r i).isSome → (∑' j, if (r j).isSome ∧ lab r j < lab r i then qArea γ (fieldAt r j) univ else 0) < ⊤
  thin : w < γ ^ 2 / 2 → {i | (r i).isSome}.Infinite ∧ ∀ i, (r i).isSome → qArea γ (fieldAt r i) univ < ⊤

/-- What a cut with `P_w` on its outer side `s` says about the bank `s` of the chain. -/
structure RayReg (γ w : ℝ) (s : Side) (r : RawChain HField) : Prop where
  reads : ∀ i l h, r i = some (l, h) → EdgeReads γ s.ray h ∧ ∀ x, qLenOn γ s.ray h ((fun y => s.sign * y) '' Ioc 0 x) < ⊤
  before : ∀ i, (r i).isSome → (∑' j, if (r j).isSome ∧ lab r j < lab r i then qLenOn γ s.ray (fieldAt r j) s.ray else 0) < ⊤
  total : (∑' j, if (r j).isSome then qLenOn γ s.ray (fieldAt r j) s.ray else 0) = ⊤
  thin : w < γ ^ 2 / 2 → ∀ i, (r i).isSome → qLenOn γ s.ray (fieldAt r i) s.ray < ⊤

end MoT.S13P1
