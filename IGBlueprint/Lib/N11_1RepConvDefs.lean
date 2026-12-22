import IGBlueprint.Lib.N11_1RepOne

/-! # Node 11.1, `Conv`: the parts

`Conv` splits into five deterministic statements: `Frames` (limit of the maps and of the lifts on one component of
the complement of the record), `Values` (limit of the active means), `Free` (the free boundary of a component),
`Calm` and `Far` (the means near a free boundary point and near infinity). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinRail (Dat)
open IGBlueprint.Lib.N4_1Diff (activeMean)

/-- Times which increase to `τ`. -/
def tail (τ : ℝ≥0∞) : Filter ℝ≥0 := comap (fun t : ℝ≥0 => (t : ℝ≥0∞)) (𝓝[<] τ)

/-- The lift of the argument of the derivative at the time `t`. -/
def lf (a : Stage) (t : ℝ≥0) (z : ℂ) : ℝ := (QuantumZipper.logDerivFwd a.toDrive.realDriver t z).im

/-- `τ` is the last time at which the set `O` is not swallowed, or the end `T`. -/
structure Last (a : Stage) (T : ℝ≥0∞) (O : Set ℂ) (τ : ℝ≥0∞) : Prop where
  pos : 0 < τ
  le : τ ≤ T
  off : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → Disjoint O (a.toDrive.hull s)
  last : τ = T ∨ ∃ t : ℝ≥0, τ = t ∧ O ⊆ a.toDrive.hull t

/-- The maps of the flow, normalised by one marker, converge on `O` to a conformal map. -/
structure Frame (a : Stage) (O : Set ℂ) (τ : ℝ≥0∞) (Y : ℂ → ℂ) (l : ℂ → ℝ) (v c : ℝ≥0 → ℝ) : Prop where
  diff : DifferentiableOn ℂ Y O
  bij : BijOn Y O H
  lift : Lift O Y l
  pos : ∀ᶠ s in tail τ, 0 < c s
  conv : TendstoLocallyUniformlyOn (fun s z => (a.toDrive.centered s z - v s) / c s) Y (tail τ) O
  arg : TendstoLocallyUniformlyOn (lf a) l (tail τ) O

/-- The angles at `z` of the marks and of the tip converge. -/
structure Angles (w : Word) (a : Stage) (τ : ℝ≥0∞) (z : ℂ) : Prop where
  tip : ∃ φ : ℝ, Tendsto (fun s => (a.toDrive.centered s z).arg) (tail τ) (𝓝 φ)
  left : ∀ i, ∃ φ : ℝ, Tendsto (fun s => (a.toDrive.centered s z -
    ((min 0 (a.toDrive.left w i s - a.W s) : ℝ) : ℂ)).arg) (tail τ) (𝓝 φ)
  right : ∀ i, ∃ φ : ℝ, Tendsto (fun s => (a.toDrive.centered s z -
    ((max 0 (a.toDrive.right w i s - a.W s) : ℝ) : ℂ)).arg) (tail τ) (𝓝 φ)

/-- (1) The limit maps. -/
def Frames : Prop := ∀ (w : Word) (a : Stage) (T : ℝ≥0∞), w.ready → Fine w a → 0 < T → T ≤ a.life →
  ∀ z ∈ off (cutE a T), ∃ τ Y l v c, let O := connectedComponentIn (off (cutE a T)) z
    Last a T O τ ∧ Frame a O τ Y l v c ∧ Angles w a τ z

/-- (2) The limits of the active means. -/
def Values : Prop := ∀ (k : ℝ) (w : Word) (a : Stage) (τ : ℝ≥0∞) (O : Set ℂ) (Y : ℂ → ℂ) (l : ℂ → ℝ)
    (v c : ℝ≥0 → ℝ), ordinary k → w.ready → Fine w a → 0 < τ → τ ≤ a.life → IsOpen O →
  IsConnected O → O ⊆ H → (∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → Disjoint O (a.toDrive.hull s)) →
  Frame a O τ Y l v c → ∀ z ∈ O, Angles w a τ z →
  ∃ b Bad h, (∀ B : ℝ, (∀ s r, 0 ≤ r → |w.cum s r| ≤ B) → Dat b (lam k * (1 + B)) Bad h) ∧
    TendstoLocallyUniformlyOn (activeMean k w a) (fun z => b (Y z) - chi k * l z) (tail τ) O

/-- (3) The free boundary of a component. -/
def Free : Prop := ∀ (w : Word) (a : Stage) (T τ : ℝ≥0∞) (O : Set ℂ) (Y : ℂ → ℂ) (l : ℂ → ℝ)
    (v c : ℝ≥0 → ℝ), Fine w a → 0 < T → T ≤ a.life →
  (∃ z ∈ off (cutE a T), O = connectedComponentIn (off (cutE a T)) z) → Last a T O τ →
  Frame a O τ Y l v c → ∀ x : ℝ, (x : ℂ) ∈ closure O → pt x ∉ (cutE a T).trace →
    Tendsto l (𝓝[O] (x : ℂ)) (𝓝 0) ∧
    ∃ r > 0, Metric.ball (x : ℂ) r ∩ H ⊆ O ∧ ∃ Yh : ℂ → ℂ,
      DifferentiableOn ℂ Yh (Metric.ball x r) ∧ InjOn Yh (Metric.ball x r) ∧
      EqOn Yh Y (Metric.ball x r ∩ H) ∧ ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (x : ℂ) r → (Yh t).im = 0

/-- (4) The active means near a free point of the line, uniformly in the time. -/
def Calm : Prop := ∀ (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0∞), ordinary k → w.ready → Fine w a → 0 < T →
  T ≤ a.life → ∀ x : ℝ, pt x ∉ (cutE a T).trace → ∀ ε > 0,
    ∀ᶠ z in 𝓝[off (cutE a T)] (x : ℂ), ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → z ∉ a.toDrive.hull s →
      |activeMean k w a s z - w.mean k z| ≤ ε

/-- (5) The active means near infinity, uniformly in the time. -/
def Far : Prop := ∀ (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0∞), ordinary k → w.ready → Fine w a → 0 < T →
  T ≤ a.life → pole ∉ (cutE a T).trace → ∀ ε > 0,
    ∀ᶠ z in cocompact ℂ ⊓ 𝓟 (off (cutE a T)), ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → z ∉ a.toDrive.hull s →
      |activeMean k w a s z - w.mean k z| ≤ ε

end IGBlueprint.Lib.N11_1Rep
