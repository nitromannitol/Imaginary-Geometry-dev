import Mathlib
import MoT.SrfCut

/-! # Definitions and lemmas for `Item15` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- A competing realization of the welded cone: a continuous path `p` on the sphere from `0` to `∞`,
in the common clock of the two banks, and conformal maps `G m` of the input disks onto *distinct*
components of its complement, such that for a dense set of times both bank points land on `p` at the
prescribed time. Text, Theorem 16.2, "Uniqueness even with a competing continuous curve". -/
structure ConeCompetitor (d : CutData) (p : ℝ → Sph) (G : ℕ → SphereMap) : Prop where
  cont : ContinuousOn p unitInterval
  start : p 0 = pt 0
  finish : p 1 = pole
  conf : ∀ m, (d.out m).isSome →
    ∃ U, IsComp (p '' unitInterval)ᶜ U ∧ IsUniformization (G m) half U
  distinct : ∀ m m', (d.out m).isSome → (d.out m').isSome → G m '' half = G m' '' half → m = m'
  land : ∃ T ⊆ Ioo (0 : ℝ) 1, Ioo (0 : ℝ) 1 ⊆ closure T ∧
    ∀ s m x, (d.out m).isSome → 0 < x → (d.piece m).u s x ∈ T →
      Tendsto (G m) (𝓝[half] realPt (s.sign * x)) (𝓝 (p ((d.piece m).u s x)))

end MoT
