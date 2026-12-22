import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N29_11FinSide
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N30_1FinSelf
import IGBlueprint.Lib.N30_1FinKoebeDefs
import IGBlueprint.Lib.N30_1SurveyGeometry

/-!
# Node 30.1: the rule for a pair of paths, and the steps of the contact part

`PairRule x y` is what the finite-record induction needs from two paths `x`, `y`: the times at which
`x` runs along `y` in the same direction form an interval (`conv`), a common arc contains such a time
(`run`), and off finitely many points `x` does not switch between the two sides of `y` (`turn`).

The goals are propositions with a plan of proof in the docstring. No open node is used in
`GoalContact`, `GoalSelf`, `GoalRun`, `GoalTurn`, `GoalCR`, `GoalNR`, `GoalSwap`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N30_1SurveyGeometry (CircularFaces ContactGeometry)

/-- In the chart `F` the path `y` near the time `t` is in the real axis, with `y t` at the origin. -/
def Flat (F : ℂ ≃ₜ ℂ) (y : ℝ → ℂ) (t : ℝ) : Prop :=
  F (y t) = 0 ∧ ∀ᶠ u in 𝓝 t, (F (y u)).im = 0

/-- Off a finite set of points the path `x` does not switch between the sides of `y`. -/
def Turns' (x y : ℝ → ℂ) : Prop :=
  ∃ Bad : Set ℂ, Bad.Finite ∧ ∀ s t, x s = y t → x s ∉ Bad →
    ∃ F : ℂ ≃ₜ ℂ, Flat F y t ∧ NoSwitch (fun u => (F (x u)).im) s

/-- The rule for the pair `(x, y)`. -/
structure PairRule (x y : ℝ → ℂ) : Prop where
  conv : ∀ J : Set ℝ, J.OrdConnected → {s | ∃ t ∈ J, Germ x y s t}.OrdConnected
  run : ∀ a b c d : ℝ, a < b → c < d → x '' Icc a b ⊆ y '' Icc c d → InjOn y (Icc c d) →
    ∃ s ∈ Icc a b, ∃ t ∈ Icc c d, Germ x y s t
  turn : Turns' x y

/-- **Contacts of simple arcs which are read from paths with the pair rule.**

Plan. Fix `i ≠ j`, `x = X i`, `y = X j`, clocks `g = g i`, `h = g j`.
First clause: let `E` be the preimage and `W = interior E`. `(c i).run` is constant on `Iio 0` and on
`Ioi 1`, so points of `frontier W` outside `[0, 1]` do not exist. Let
`G = {τ ∈ Ioo 0 1 | ∃ ρ ∈ Ioo 0 1, Germ x y (g τ) (h ρ)}`; by `conv` it is order connected, so its
frontier has at most two points; and `G ⊆ W` (near `g τ` the path `x` runs along `y` near `h ρ`).
`W ∩ Ioo 0 1 ⊆ closure G`: a small interval `[a, b]` in `W ∩ Ioo 0 1` which avoids the at most two
times at which the simple arc `c i` is at an end of `c j`; then `x '' Icc (g a) (g b)` is a compact
subset of `y '' (h '' Ioo 0 1)`, hence of `y '' Icc (h ρ₀) (h ρ₁)` (the simple arc `c j` is a
homeomorphism onto its image), and `run` gives a point of `G` in `[a, b]`. So
`frontier W ⊆ {0, 1} ∪ frontier G`.
Second clause: `Bad` is the set of `turn` with the two ends of `c j`. At other contacts take
`F.symm` for the chart of `turn`, and `N` from `N30_1RecordedFlattening.exists_real_bank_of_local_line`
for `w = value ∘ (c j).run`; the clocks are continuous and strictly increasing, so frequent visits on
one side of the time `τ` are frequent visits on the same side of `g τ`. -/
def GoalContact : Prop :=
  ∀ (m : ℕ) (c : Fin m → Curve) (X : Fin m → ℝ → ℂ) (g : Fin m → ℝ → ℝ),
    (∀ i, (c i).Simple) → (∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ)) → (∀ i, Continuous (X i)) →
    (∀ i, ContinuousOn (g i) (Ioo 0 1)) → (∀ i, StrictMonoOn (g i) (Ioo 0 1)) →
    (∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, value ((c i).run r) = X i (g i r)) →
    (∀ i j, PairRule (X i) (X j)) → ContactGeometry c

/-- **One ray and itself.**

Plan. `Nice e` gives `e.noCrossTo T` for all `T` (`Nice.ord`, first clause of `ordinaryTo`). `Germ x x s t`
forces `s = t`: otherwise a short later arc is in the older trace, against `exists_new_time`
(`N30_1FinSelf`). So in `conv` the set is `J`. `run`: if the intervals meet use `Germ.refl`; otherwise
`GoalRun` gives a common arc at distinct times, in one of the two directions, and again the later one
is in the older trace. `turn` with `Bad = ∅`: `F` is the flattening of `N28_4Fin.exists_flat` at `t`. For `s = t`
the imaginary part vanishes near `s`. For `t < s` use `side_of_noCross` (a neighbourhood of `0` in the
real axis is covered by the arc near `t`, `N30_1RecordedFlattening.exists_real_bank_of_local_line`).
For `s < t` the arc near `t` is on one side of the arc near `s` in a flattening `G` at `s`
(`side_of_noCross`), and `no_switch_of_side` with this `G` and `F` gives the claim. -/
def GoalSelf : Prop := ∀ (e : PlaneRay) (z : ℂ), Nice e → PairRule (pos e z) (pos e z)

/-- **A common arc has a common germ**, in the same or in the opposite direction.

Plan. `y` is injective on the compact interval, so `R = y⁻¹ ∘ x` is continuous on `[a, b]`; shorten
`[a, b]` so that `x` is injective on it; then `R` is strictly monotone
(`ContinuousOn.strictMonoOn_of_injOn_Icc'`, compare `N29_11Fin.exists_run`); take the middle time. -/
def GoalRun : Prop := ∀ x y : ℝ → ℂ, Continuous x → Continuous y → (∀ s, LocArc x s) →
  ∀ a b c d : ℝ, a < b → c < d → x '' Icc a b ⊆ y '' Icc c d → InjOn y (Icc c d) →
    ∃ s ∈ Ioo a b, ∃ t ∈ Icc c d, Germ x y s t ∨ Germ x (neg y) s (-t)

/-- **At most one crossing.** `Bad` is the point of the crossing, and `F` is the flattening of
`N28_4Fin.exists_flat` at `t`; `height e` is `∓ im`, so no switch in both directions is `NoSwitch`. -/
def GoalTurn : Prop := ∀ x y : ℝ → ℂ, (∀ t, LocArc y t) →
  {q : ℝ × ℝ | XP y x q.1 q.2}.Subsingleton → Turns' x y

/-- **Two rays with the contact rule of 28.2** (congruent angles).

Plan. `Germ x y s t` gives `Co`, hence `Mat x y s t` (`mat_of_rule`), and `Mat x y s t` gives for
every `s' > s` a `t' > t` with `Germ x y s' t'` (`Mat.later`, `germ` in the interior of the
isomorphism); times are unique and ordered (`mat_unique`, `mat_lt`). This is `conv`. `run`: `GoalRun`;
the opposite direction is excluded by `CR.norev`. `turn`: `GoalTurn`. -/
def GoalCR : Prop := ∀ (x y : ℝ → ℂ) (z w : ℂ), Ridge x z → Ridge y w →
  (∀ s t, x s = y t → CR x y s t) → {q : ℝ × ℝ | XP y x q.1 q.2}.Subsingleton → PairRule x y

/-- **Two rays without common arcs.** `conv` is empty, `run` is impossible by `GoalRun`, and `turn`
is `GoalTurn`. -/
def GoalNR : Prop := ∀ (x y : ℝ → ℂ) (z w : ℂ), Ridge x z → Ridge y w →
  (∀ s t, ¬ Co x y s t) → (∀ s t, ¬ Co x (neg y) s (-t)) →
  {q : ℝ × ℝ | XP y x q.1 q.2}.Subsingleton → PairRule x y

/-- **No crossing is symmetric** for paths without common arcs.

Plan. Let `f` be a flattening of `x` at `s`, `x s = y t`. If `y` switches in no direction, then, as it
is not in the real axis on a one-sided neighbourhood (this would be a common arc: compare
`GoalRun`), `y` is on one closed side near `t`: `0 < height` frequently on the right in direction `e`
excludes the other side on the left, and then the left excludes the other side on the right.
`no_switch_of_side` (`N30_1FinSelf`, `α = x`, `B` the arc of `y` near `t`) gives that `x` does not
switch in any flattening of `y` at `t`. -/
def GoalSwap : Prop := ∀ (x y : ℝ → ℂ) (z w : ℂ), Ridge x z → Ridge y w →
  (∀ s t, ¬ Co x y s t) → (∀ s t, ¬ Co x (neg y) s (-t)) →
  (∀ s t, ¬ XP x y s t) → ∀ s t, ¬ XP y x t s

/-- The two kinds of whole-plane rays. -/
def Mode (p : Seed) (e : PlaneRay) : Prop :=
  (avoid p.q ≤ p.ρ → Function.Injective e.η) ∧
    (p.ρ < avoid p.q → ∀ S, ∃ u v : ℝ, u < v ∧ v ≤ S ∧ e.closes u v)

/-- The rays of a survey, up to given live times, are whole-plane rays with the pair rule. -/
def FamilyOf {n : ℕ} (d : Survey n) (γ : Fin n → Ray) : Prop :=
  (∀ i, Fine (around d.b.U (d.z i)) (γ i)) ∧
  ∀ T : Fin n → ℝ, (∀ i, Ray.live (around d.b.U (d.z i)) (γ i) (T i)) →
    ∃ e : Fin n → PlaneRay, (∀ i, Nice (e i) ∧ Mode d.p (e i)) ∧
      (∀ i j, PairRule (pos (e i) (d.z i)) (pos (e j) (d.z j))) ∧
      ∀ i, ∀ q ≤ T i, (e i).η q = N25_6Fin.posAt (around d.b.U (d.z i)) (γ i) q

end IGBlueprint.Lib.N30_1Fin
