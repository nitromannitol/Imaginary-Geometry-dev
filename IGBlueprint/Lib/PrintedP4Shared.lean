import IGBlueprint.Meetings

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- A local arc at every time. -/
def Arcs (a : Passage) : Prop := ∀ s ∈ a.I, a.localArc s

/-- `b` stays on the arc of `a` through `a.pos s` for a while after `t`, in either direction. -/
def RunsOn (a b : Passage) (s t : ℝ) : Prop :=
  ∀ d > 0, ∀ᶠ u in 𝓝[>] t, b.pos u ∈ a.pos '' (a.I ∩ Icc (s - d) (s + d))

/-- If `b` runs on `a` after a common point, then it runs forwards, and the two go on together until
one of them ends; `G` is the part of the plane in which this is claimed. -/
def NoLeaving (G : Set ℂ) (a b : Passage) : Prop :=
  ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → RunsOn a b s t →
    ∀ S ∈ a.I, s < S → (∀ q ∈ Icc s S, a.pos q ∈ G) → ∀ T ∈ b.I, t < T →
      (∃ T' ∈ b.I, t < T' ∧ a.piece s S = b.piece t T') ∨
      (∃ S' ∈ Ioc s S, a.piece s S' = b.piece t T)

/-- No stretch of a line lies in its own past. -/
def NoRetrace (a : Passage) : Prop :=
  ∀ s₁ s₂ : ℝ, s₁ < s₂ → Icc s₁ s₂ ⊆ a.I → ¬ a.pos '' Icc s₁ s₂ ⊆ a.pos '' (a.I ∩ Iio s₁)

/-- The deterministic step: the rule of Theorem 1.7 at every common point gives `NoLeaving`. -/
def NoLeavingOfRule : Prop :=
  ∀ (k : ℝ) (G : Set ℂ) (a b : Passage), IsOpen G → a.I.OrdConnected → b.I.OrdConnected →
    Arcs a → Arcs b →
    (∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → a.pos s ∈ G →
      (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
      (¬ a.sameIn b s t → a.rule b k s t)) →
    NoLeaving G a b

end IGBlueprint.PrintedIV
