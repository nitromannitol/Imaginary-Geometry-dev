import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_2FinHyp

/-!
# Node 28.2, persistence at a return of the conical ray: the vocabulary of the pieces

A path `p` lands at the time `τ` on a wall `W`. `Lands D W u N e p τ χ`: the conformal map `χ` of the half-plane
onto the component of `u` in `D \ W`, normalized by `χ i = u` and `χ 0 = p τ` (as a prime end), with the wall
that is hit on the side `e` and the approach of the path on the other side, extends to the closed outer cap of
the nest `N`. `landG`: the reading function of node 4.1 for one force at the root. `LandRead`: the path after the
landing is the image of the curve which this function reads in the field; the heights on both sides are read
from the field as well, so the reading determines the path. `Returns`: the first return of a ray to its past
after a rational time. `Loop`, `PastLoop`, `Ladder`: the loops of a ray (node 28.1) in the form of passages.
This file is not changed any more.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-! ### Landings and their readings -/

/-- The component of `u` in `D` off the wall `W`. -/
def cellOf (D W : Set ℂ) (u : ℂ) : Set ℂ := connectedComponentIn (D \ W) u

/-- **The normalized chart at a landing.** -/
structure Lands (D W : Set ℂ) (u : ℂ) (N : Nest) (e : Side) (p : ℝ → ℂ) (τ : ℝ) (χ : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ χ H
  bij : BijOn χ H (cellOf D W u)
  base : χ Complex.I = u
  cont : ContinuousOn χ (closure (points N.outer.inside))
  inj : InjOn χ (closure (points N.outer.inside))
  maps : MapsTo χ (closure (points N.outer.inside)) D
  wall : ∀ x ∈ N.outer.flat, χ x ∈ W
  back : ∃ x : ℝ → ℝ, Tendsto x (𝓝[<] τ) (𝓝 0) ∧ ∀ᶠ t in 𝓝[<] τ, x t ∈ e.opp.ray ∧ χ (x t) = p t
  fwd : ∃ y : ℝ → ℂ, Tendsto y (𝓝[>] τ) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] τ, y t ∈ closure H ∧ χ (y t) = p t
  enters : ∃ᶠ t in 𝓝[>] τ, p t ∈ cellOf D W u

/-- The reading function of a nest for one force of weight `v` at the root, on the side `e` (node 4.1). -/
def landG (k v : ℝ) (e : Side) (N : Nest) : Fld N.middle.inside → Curve :=
  Classical.epsilon fun G => atOpening N k (.one e 0 v) G

/-- The base interval of the middle cap on the side `i` of the origin. -/
def bankOf (N : Nest) : Side → Set ℝ
  | .left => Ioo N.middle.l 0
  | .right => Ioo 0 N.middle.r

/-- The field has the boundary value `v` on the side `i` of the origin. -/
def BankVal (N : Nest) (i : Side) (η : Fld N.middle.inside) (v : ℝ) : Prop :=
  Tendsto (fun n => η (bankTest N.middle.inside (bumpIn (bankOf N i)) n)) atTop (𝓝 v)

/-- The path `p` runs on `[τ, τ']` through the image of the curve `c`, which ends on the edge of the inner cap. -/
structure Rides (N : Nest) (χ : ℂ → ℂ) (c : Curve) (p : ℝ → ℂ) (τ τ' : ℝ) : Prop where
  lt : τ < τ'
  clock : ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc τ τ') ∧ StrictMonoOn ρ (Icc τ τ') ∧ ρ τ = 0 ∧ ρ τ' = 1 ∧
    ∀ t ∈ Icc τ τ', p t = χ (value (c.run (ρ t)))
  inside : ∀ r ∈ Icc (0 : ℝ) 1, value (c.run r) ∈ closure (points N.inner.inside)
  last : c.finish ∈ N.inner.edge.trace

/-- **The path after the landing is read from the field**, in the chart `χ` with a lift `α` of the argument of its
derivative. The weight `v` and the additive constant `c` are determined by the field (`BankVal`). -/
def LandRead (k : ℝ) (N : Nest) (e : Side) (χ : ℂ → ℂ) (α : ℂ → ℝ) {O : Window} (h : Fld O) (p : ℝ → ℂ)
    (τ τ' : ℝ) : Prop :=
  ∃ v c : ℝ, -2 < v ∧
    let η := shift (coordField N.middle.inside χ α (chi k) h) c
    (∀ i : Side, BankVal N i η ((Word.one e 0 v).heights k i.sign)) ∧ Rides N χ (landG k v e N η) p τ τ'

/-! ### Returns of a ray -/

/-- The passage returns at the time `τ` to its past, for the first time after a rational time. -/
def Returns (a : Passage) (τ : ℝ) : Prop :=
  τ ∈ a.I ∧ ∃ q : ℚ, (q : ℝ) < τ ∧ (q : ℝ) ∈ a.I ∧ a.pos τ ∈ a.earlier q ∧
    ∀ v ∈ Ioo (q : ℝ) τ, a.pos v ∉ a.earlier q

/-- The unbounded component of the complement of a bounded set. -/
def outer (C : Set ℂ) : Set ℂ := {z | ∃ U, U ⊆ Cᶜ ∧ IsPreconnected U ∧ z ∈ U ∧ ¬ Bornology.IsBounded U}

/-- The passage closes at the time `t` a simple loop which it began at the time `u`. The whole past is inside or on the
loop, the future stays outside or on it. -/
structure Loop (a : Passage) (u t : ℝ) : Prop where
  lt : u < t
  sub : Icc u t ⊆ a.I
  base : a.pos u = a.pos t
  inj : InjOn a.pos (Ico u t)
  past : Disjoint (a.earlier t) (outer (a.pos '' Icc u t))
  future : ∀ s ∈ a.I, t < s → a.pos s ∈ closure (outer (a.pos '' Icc u t))

/-- The passage after the loop `[u, t]` is simple up to `s` and meets the loop in the order of the loop, off its base,
at a set of times without interior. -/
structure PastLoop (a : Passage) (u t s : ℝ) : Prop where
  loop : Loop a u t
  lt : t < s
  mem : s ∈ a.I
  inj : InjOn a.pos (Icc t s)
  order : ∀ r ∈ Ioc t s, ∀ r' ∈ Ioc t s, ∀ y ∈ Icc u t, ∀ y' ∈ Icc u t, a.pos r = a.pos y →
    a.pos r' = a.pos y' → u < y ∧ y < t ∧ (r < r' → y < y')
  off : ∀ r r', t ≤ r → r < r' → r' ≤ s → ∃ v ∈ Ioo r r', a.pos v ∉ a.pos '' Icc u t

/-- **The ladder of loops** from `w` to `T`: the passage is fresh on `(w, c 0)`, `c 0` closes the first loop, each later
`c i` closes the next loop, and between them the passage is simple and beyond the last loop. -/
structure Ladder (a : Passage) (w T : ℝ) (n : ℕ) (u c : ℕ → ℝ) : Prop where
  mem : w ∈ a.I
  first : w < u 0
  fresh : ∀ s ∈ Ioo w (c 0), a.fresh s
  loop : ∀ i ≤ n, Loop a (u i) (c i)
  after : ∀ i < n, c i < u (i + 1)
  beyond : ∀ i < n, ∀ s ∈ Ioo (c i) (c (i + 1)), PastLoop a (u i) (c i) s
  last : ∀ s ∈ Ioc (c n) T, PastLoop a (u n) (c n) s
  le : c n ≤ T

end IGBlueprint.Lib.N28_2FinPer
