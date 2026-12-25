import Mathlib
import MoT.SrfCut

/-! # Definitions and lemmas for `Item14` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- A competing conformal realization of the length quotient inside the bead `i`. `d .left`, `d .right`
list the pieces of the two sides of the sampled curve. The competitor is a continuous path `p` in the
closed half-plane from `0` to `∞`, in the clock of the sampled curve, that is in the common length
clock of the two inner banks (`Matched`), with conformal maps `G s m` of the input disks.
* the disks fill the components of `ℍ \ p`, each component once;
* for a dense set of times both inner bank points land on `p` at the prescribed time;
* the outer banks go to the boundary of `ℍ`.
No regularity or injectivity of `p` is assumed (`paper/README.md` on 1.4). -/
structure Competitor (d : Side → CutData) (i : ℕ) (p : ℝ → Sph) (G : Side → ℕ → SphereMap) :
    Prop where
  cont : ContinuousOn p unitInterval
  start : p 0 = pt 0
  finish : p 1 = pole
  inside : MapsTo p unitInterval (closure half)
  conf : ∀ s m, ((d s).out m).isSome → (d s).idx m = i →
    ∃ U, IsComp (half \ p '' unitInterval) U ∧ IsUniformization (G s m) half U
  fill : ∀ U, IsComp (half \ p '' unitInterval) U →
    ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ G q.1 q.2 '' half = U
  land : ∃ T ⊆ Ioo (0 : ℝ) 1, Ioo (0 : ℝ) 1 ⊆ closure T ∧
    ∀ s m x, ((d s).out m).isSome → (d s).idx m = i → 0 < x → ((d s).piece m).u s.opp x ∈ T →
      Tendsto (G s m) (𝓝[half] realPt (s.opp.sign * x)) (𝓝 (p (((d s).piece m).u s.opp x)))
  outer : ∀ s m x, ((d s).out m).isSome → (d s).idx m = i → 0 < x →
    ∃ q ∈ frontier half, Tendsto (G s m) (𝓝[half] realPt (s.sign * x)) (𝓝 q)

end MoT
