import IGBlueprint.Meetings

/-!
# IG IV, Theorem 1.7: the height difference of the print and the number `Flattening.gap`

**Theorem 1.7 as proved now.** NOT DECIDED in the half plane, the plane, a proper domain and the conic setting: the
proved rules use the height difference `Flattening.gap` read from the windings of the two lines. That this number is
the jump `D` of the caption, given the flow line data of the mean, is proved at isolated contacts
(`PrintedHeightJumpSolve`). Open: in the plane and conic settings step (c) below, one integer between the two heights
fixed by the mean (the proved conic rule chooses it per sample).

**What is said.** `JumpAt M k ψ e D` is the caption's `D` for a function `M` (the mean of the field), a chart `ψ` of the
upper half plane onto the component `C`, and the side `e` of the hit: for a branch `A` of `arg ψ'` the function
`M ∘ ψ - χ A` has one value just right of `0` and one just left of `0`, and `D` is the value on the side of the
incoming line minus the value on the side of the other line. For a hit on the right this is the caption word for word
(right minus left); for a hit on the left the chart sends the earlier point of the incoming line to `-1`, and `D` is
left minus right, which is the reading under which the print's left rule (with `-D` in place of `D`) holds; a mirror
image of a right hit then has the opposite `D`, as the print's left range says. The three statements `gap_is_jump_*`
say: if both lines carry, near the common point and on the side of the hit, the flow line data of the mean with heights
equal to their offsets (`HeightOn`), then every flattening which straightens the receiving line and sees the incoming
line arrive from the side `e` gives a gap `d`, and `d` is the jump `D` in every chart of the caption.

**Why `JumpAt` fixes the number.** Two branches of `arg ψ'` on the connected half plane differ by one constant multiple
of `2π`, so both one-sided values move by the same multiple of `2πχ` and `D` does not move; for a fixed branch the
one-sided limits are unique because the real points are limit points of the half plane. No `D` exists when `ψ'`
vanishes somewhere (no branch), or when `M ∘ ψ - χ A` has no limit, or different limits, at the real points on one
side of `0`, for instance when `M` oscillates near the common point.

**Why the integer is fixed by the mean.** In `HeightOn` the height `c` of a line is pinned by the values of `M` and by
the line's own secant angles (`Passage.arg`): the turn `j` between a branch of `arg ψ'` and these angles is defined
without choice (`Matched`), and the data must equal the side value of height `c` plus `j` turns. So no integer is
chosen per sample. The project's line data (`offLine`, `offRead`, `IsHeight`, `IsHeightPair`) are written with the
driver lifts of the arc rays, while `OffRay.passage` takes its secant angles by a choice; no definition ties the two,
so those data cannot fix the offsets entering `Flattening.gap`. This is why the heights here are written in the
caption's conformal form; the bridge is lemma (L4) below.

**What is not said.** Nothing on the range `(-πχ, 2λ - πχ)`, on crossing, merging or bouncing, on the conditional law,
or on a line hitting a boundary segment instead of a line. Contacts to which another stretch of `a`, or an earlier
stretch of `b`, comes back are excluded by `a.isolatedIn a.I s` and `b.fresh t`: there the caption component can touch
the other stretch and not the outgoing arm of `a`, and the first version of this file, without the two hypotheses, was
false (example of the first reader: a strand of `a` which returns inside the sector between `b` and the outgoing arm).
The print does not mention such points, and shows one in its figure; whether the contacts of the print are almost
surely isolated ones is OPEN (for `κ ≤ 8/3` a line of the free field does not touch itself).
The heights of `HeightOn` stand on the chosen lift `Passage.arg`; the conditional law alone gives them only up to a
multiple of `2πχ` for each line (a common one cancels in `D`), so fixing these integers belongs to the bridge (c). In the conic setting `D` is the jump of
`M - α arg - β log|·|`, whose side values are constant along the lines, and a common point
on the cut of the argument is not covered: the local branch there must be continuous. In the plane the mean is one
representative; adding a multiple of `2πχ` to the mean and to both offsets changes neither side (`JumpAt.add_const`).

**Definitions.**
* `traces a b t` — the receiving line and the incoming line up to the hitting time (the set removed in the caption).
* `ChartAlong` — a conformal map of the upper half plane onto a component, continuous and one-to-one up to a real
  segment laid along a line, with the orientation which puts the component on the side `σ` of the line.
* `CaptionMap` — the caption's `C` and `φ⁻¹`: the segment from `0` to `1` (right hit) or `-1` (left hit) runs back
  along the incoming line from the hitting point.
* `diffQuot`, `Matched` — the turn between a branch of `arg ψ'` and the secant angles of a line.
* `sideValue` — the flow line value `σλ' + c + χ(θ - π/2)` on the side `σ` of a line of height `c`, read in a chart
  whose segment runs along the line in the direction `θ` (`0` on the left, `π` on the right). Its constants cancel in
  `D`, which only compares two lines seen from the same side (`sideValue_sub`).
* `HeightOn`, `JumpAt`, `GapIsJump`.

**Which contacts.** The statements hold for every contact which `Passage.signed` allows: the flattening only has to
see `b` arrive from the side `e` (`fromSide`, height `≥ 0` just before `t` and `> 0` at times accumulating at `t`);
there is no hypothesis that the height is strictly positive just before `t`. For a hit on the right the caption
component lies on the right of `b`, so near the contact its boundary is the end of `b` together with the outgoing arm
of `a` after `s`. Contacts of `b` with the past of `a` (times before `s`) lie on the other side of `b`: the small
components they cut off are not the caption component, the end of `b` and the outgoing arm still form a simple arc, and
the caption chart exists as before. Such times occur among the stopping times of the print (the first time at which
the local time of the contacts reaches a level), so the theorem speaks of them. Contacts of `b` with the outgoing arm
accumulating at `t` would cut the right side of the end of `b` into pieces on different components; then no
component carries the right side of a whole end piece, the caption chart does not exist, and the statements say
nothing, as the print defines no `D` there.

**Row F2, corrected.** The local description of the caption component, and so the existence of its chart, fails when
earlier contacts of `b` accumulate at `t` on the outgoing arm of `a`, not when they accumulate on the past of `a`. The
proved lemma `sector` (through `arms`) and the lemma `difference` on the bank use strict positivity of the height just
before `t`; they have to be proved again under the weaker hypothesis that `b` does not meet the outgoing arm of `a`
just before `t`, which is the case covered here.

**Proof steps of `gap = D`.**
* (a) In the caption chart the line data give constant values on each side of `0`, namely `sideValue + 2πχ j` on
  each side: from `HeightOn` on short segments, with one turn `j` for overlapping segments. PROVED ON PAPER (the
  coordinate change rule of flow line data).
* (b) The turn `n - m` read by any flattening equals the difference of the turns `j` read by the caption chart, both
  being comparisons of continuous lifts of the same secant angles. The print treats it as clear. PROVED at isolated
  contacts, together with (a) and (d), in `PrintedHeightJumpSolve`.
* (c) The heights of the line data of the mean stand on the secant angles of the passages, with one integer for both
  lines fixed by the mean. OPEN (the bridge from the driver lifts of `offRead` to `HeightOn`).
* (d) `D` does not depend on the chart nor on the branch. PROVED ON PAPER (a branch change moves both sides by the same
  multiple of `2πχ`; a change of chart fixing `0` has positive derivative on the real line near `0`).

**Consequence for "D is a constant".** The full range `(-πχ, 2λ - πχ)` has length `2λ`, longer than `2πχ` exactly when
`κ > 2`; its bounce part `(0, 2λ - πχ)` is longer than `2πχ` exactly when `κ > 8/3`. So for `κ > 8/3` two bounce values
differing by `2πχ` are possible at a contact, and `D` cannot be read from the angles alone: the multiple of `2πχ` must
come from the mean, as in `HeightOn`. In the conic setting the gap still uses the period `2πχ` (the term `χ arg ψ'`);
the conic period `2π(χ + α)` only enters the global bookkeeping of the heights.

**Rows for the proved rules.** `two_ray_rule` (proper domain, two rays with offsets `-θχ` and secant angles normalised
far back): its heights are fixed by the rays' own normalisation, not by the mean, and it speaks of `Flattening.gap`;
linking it to `D` needs the present statements and (L4). `conic_off_rule` and `conic_off_rule_every` (conic, lines
from `exp u` and `exp u'`): the receiving offset carries `+ j · 2πχ` with `j` chosen per sample, so they give `D` only
up to a multiple of `2πχ` chosen per sample.

**Examples (by hand, for non-emptiness).** Plane: `a(u) = iu` with secant angle `π/2`, `b(u) = -u` with secant angle
`π`, both on all of `ℝ`, `s = t = 0`, side right. The caption component is the first quadrant with `ψ(w) = √w`; the
flattening `z ↦ -iz` with the constant `-π/2` straightens `a`, `b` arrives from the right, and `m = n = 0`. With
`M = β + γ Arg z` on the quadrant, both lines carry flow line data, with heights `c_b = β - λ' - πχ/2` and
`c_a = β + (γ + χ)π/2 - λ' - πχ/2`, the turns in the square root chart are `0`, and `D = -(γ + χ)π/2 = c_b - c_a = d`.
Domain: the same inside the unit disk. Conic: the same moved to the common point `1`, with `M + α Arg z + β' log|z|`
and the principal argument near `1`.

**Lemmas and guessed sizes.** (L1) `D` is unique under `JumpAt`: GUESS 60–120 lines. (L2) step (a): GUESS 80–150.
(L3) step (b): GUESS 400–900. (L4) step (c), from `IsHeightPair` to `HeightOn`: GUESS 800 or more, size unknown.
Each `gap_is_jump_*` from (L1)–(L3): GUESS 50–100.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedHeightJump

open IGBlueprint

/-- The points of the passage `a` together with the points of the passage `b` up to the time `t`. -/
def traces (a b : Passage) (t : ℝ) : Set ℂ := a.pos '' a.I ∪ b.pos '' (b.I ∩ Iic t)

/-- The map `ψ` is conformal from the upper half plane onto `C`, continuous and one-to-one up to the real segment
`[x₀, x₁]`, and lays this segment along the passage `a` at the times `τ x`. The time decreases in `x` when `σ` is the
right side and increases when it is the left side, so that `C` lies on the side `σ` of `a`. -/
def ChartAlong (C : Set ℂ) (ψ : ℂ → ℂ) (a : Passage) (σ : Side) (x₀ x₁ : ℝ) (τ : ℝ → ℝ) : Prop :=
  x₀ < x₁ ∧ DifferentiableOn ℂ ψ H ∧ ψ '' H = C ∧
    ContinuousOn ψ (H ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₁) ∧ InjOn ψ (H ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₁) ∧
    ContinuousOn τ (Icc x₀ x₁) ∧ StrictMonoOn (fun x => -σ.sign * τ x) (Icc x₀ x₁) ∧
    MapsTo τ (Icc x₀ x₁) a.I ∧ ∀ x ∈ Icc x₀ x₁, ψ (x : ℂ) = a.pos (τ x)

/-- The chart `ψ` of the caption: it maps the upper half plane onto a component `C` of `O` minus the receiving line `a`
and the incoming line `b` up to the time `t`, sends `0` to the common point `b(t)`, and lays the segment from `0` to
`1` (hit on the right) or to `-1` (hit on the left) back along `b` before `t`. -/
def CaptionMap (O : Set ℂ) (a b : Passage) (t : ℝ) (e : Side) (C : Set ℂ) (ψ : ℂ → ℂ) (τ : ℝ → ℝ) : Prop :=
  IsComp (O \ traces a b t) C ∧ ChartAlong C ψ b e (min 0 e.sign) (max 0 e.sign) τ ∧ τ 0 = t

/-- The difference quotient of `ψ` at a pair of distinct points, and the derivative of `ψ` on the diagonal. -/
def diffQuot (ψ : ℂ → ℂ) (p : ℂ × ℂ) : ℂ := if p.1 = p.2 then deriv ψ p.1 else (ψ p.2 - ψ p.1) / (p.2 - p.1)

/-- The branch `A` of the argument of `ψ'` and the secant angles of `a` along the chart differ by `j` turns: a
continuous argument of the difference quotients of `ψ`, equal to `A` on the diagonal, plus the direction of the real
segment, is the secant angle of `a` minus `j` full turns. -/
def Matched (ψ : ℂ → ℂ) (A : ℂ → ℝ) (a : Passage) (x₀ x₁ : ℝ) (τ : ℝ → ℝ) (j : ℤ) : Prop :=
  let S := H ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₁
  let P := {p : ℂ × ℂ | p.1 ∈ S ∧ p.2 ∈ S ∧ (p.1 ≠ p.2 ∨ p.1 ∈ H)}
  ∃ Θ : ℂ × ℂ → ℝ, ContinuousOn Θ P ∧ (∀ p ∈ P, ArgOf (Θ p) (diffQuot ψ p)) ∧ (∀ w ∈ H, Θ (w, w) = A w) ∧
    ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc x₀ x₁, τ x < τ y →
      a.arg (τ x) (τ y) = Θ ((x : ℂ), (y : ℂ)) + ((y : ℂ) - x).arg + fullTurn * (j : ℝ)

/-- The flow line value on the side `σ` of a line of height `c`, in a chart whose real segment runs along the line in
the direction `0` (left side) or `π` (right side): `σλ' + c + χ(θ - π/2)`. -/
def sideValue (k : ℝ) (σ : Side) (c : ℝ) : ℝ := σ.sign * lp k + c + chi k * (σ.select 0 π - π / 2)

/-- Along the times `J` the passage `a` carries on its side `σ` the flow line data of height `c` for `M`. In every
chart of a component of `O \ K` along an arc of `a` within `J`, and for every branch `A` of `arg ψ'` with turn `j`
against the secant angles of `a`, the function `M ∘ ψ - χ A` tends at each inner point of the segment to the side
value of height `c` plus `j` times `2πχ`. -/
def HeightOn (M : ℂ → ℝ) (k : ℝ) (O K : Set ℂ) (a : Passage) (J : Set ℝ) (σ : Side) (c : ℝ) : Prop :=
  ∀ (C : Set ℂ) (ψ : ℂ → ℂ) (x₀ x₁ : ℝ) (τ : ℝ → ℝ) (A : ℂ → ℝ) (j : ℤ),
    IsComp (O \ K) C → ChartAlong C ψ a σ x₀ x₁ τ → MapsTo τ (Icc x₀ x₁) J → Lift H ψ A →
    Matched ψ A a x₀ x₁ τ j → ∀ x ∈ Ioo x₀ x₁,
      Tendsto (fun w => M (ψ w) - chi k * A w) (𝓝[H] (x : ℂ)) (𝓝 (sideValue k σ c + period k * (j : ℝ)))

/-- `D` is the height difference of the print for the function `M` in the chart `ψ`, with the incoming line on the
side `e` of `0`: for a branch `A` of `arg ψ'` the function `M ∘ ψ - χ A` tends to `R` at all real points just right of
`0` and to `L` at all real points just left of `0`, and `D` is the value on the side `e` minus the other value. -/
def JumpAt (M : ℂ → ℝ) (k : ℝ) (ψ : ℂ → ℂ) (e : Side) (D : ℝ) : Prop :=
  ∃ A : ℂ → ℝ, Lift H ψ A ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ R L : ℝ,
    (∀ x : ℝ, x ∈ Ioo 0 ε → Tendsto (fun w => M (ψ w) - chi k * A w) (𝓝[H] (x : ℂ)) (𝓝 R)) ∧
    (∀ x : ℝ, x ∈ Ioo (-ε) 0 → Tendsto (fun w => M (ψ w) - chi k * A w) (𝓝[H] (x : ℂ)) (𝓝 L)) ∧
    D = e.sign * (R - L)

/-- Adding a constant to the function does not change its height difference; in the plane this is the shift of the
mean by a multiple of `2πχ`. -/
theorem JumpAt.add_const {M : ℂ → ℝ} {k : ℝ} {ψ : ℂ → ℂ} {e : Side} {D : ℝ} (c : ℝ) (h : JumpAt M k ψ e D) :
    JumpAt (fun z => M z + c) k ψ e D := by
  obtain ⟨A, hA, ε, hε, R, L, hR, hL, hD⟩ := h
  refine ⟨A, hA, ε, hε, R + c, L + c, fun x hx => ?_, fun x hx => ?_, by rw [hD]; ring⟩
  · exact ((hR x hx).add_const c).congr fun w => by
      show M (ψ w) - chi k * A w + c = M (ψ w) + c - chi k * A w; ring
  · exact ((hL x hx).add_const c).congr fun w => by
      show M (ψ w) - chi k * A w + c = M (ψ w) + c - chi k * A w; ring

/-- Seen from one side, the side values of two lines differ by the difference of their heights. -/
theorem sideValue_sub (k : ℝ) (σ : Side) (c₁ c₂ : ℝ) : sideValue k σ c₁ - sideValue k σ c₂ = c₁ - c₂ := by
  unfold sideValue; ring

/-- The gap read by flattenings is the print's jump: every flattening which straightens the receiving line `a` at `s`
and sees the incoming line `b` arrive at `t` from the side `e` gives a gap `d`, and `d` is the jump of `M` in every
chart of the caption. -/
def GapIsJump (O : Set ℂ) (M : ℂ → ℝ) (k : ℝ) (a b : Passage) (s t : ℝ) (e : Side) : Prop :=
  ∀ (f : Flattening) (d : ℝ), f.straight a s → f.fromSide e b t → f.gap e a b k s t d →
    ∀ (C : Set ℂ) (ψ : ℂ → ℂ) (τ : ℝ → ℝ), CaptionMap O a b t e C ψ τ → JumpAt M k ψ e d

/-- In the whole plane: if two lines meet at an isolated common point, and near it both carry on the
side of the hit the flow line data of the mean `M` with heights equal to their offsets, then the gap of the two lines
is the print's height difference `D`. -/
def gap_is_jump_plane : Prop :=
  ∀ (k : ℝ) (M : ℂ → ℝ) (a b : Passage) (s t : ℝ) (e : Side),
    -- flow lines of the field, `0 < κ < 4`, as in the theorem
    flowing k →
    -- the common point `a(s) = b(t)`, each line a simple arc near it with continuous secant angles (caption)
    a.pairedAt b s t →
    -- isolated contact: no other stretch of `a`, and no stretch of `b` before `t`, comes back to the common point; near
    -- it the removed set is the two local arcs (not said in the print, see the header)
    a.isolatedIn a.I s → b.fresh t →
    -- the conditional law: flow line data on both lines, near the common point on the side of the hit, with the
    -- heights standing on the mean (theorem, conditional law); the representative of the mean is any one
    (∃ δ > 0, HeightOn M k univ (traces a b t) a (Ioo s (s + δ)) e a.offset ∧
      HeightOn M k univ (traces a b t) b (Ioo (t - δ) t) e b.offset) →
    GapIsJump univ M k a b s t e

/-- In a proper open domain: if two lines meet at a common point of the domain which is isolated, and near it
both carry on the side of the hit the flow line data of the mean `M` with heights equal to their offsets, then the gap
of the two lines is the print's height difference `D`, with the component taken inside the domain. -/
def gap_is_jump_domain : Prop :=
  ∀ (k : ℝ) (O : Set ℂ) (M : ℂ → ℝ) (a b : Passage) (s t : ℝ) (e : Side),
    -- flow lines of the field, `0 < κ < 4`, as in the theorem
    flowing k →
    -- a proper domain (caption: a domain other than the plane)
    IsOpen O → O ≠ univ →
    -- the common point lies in the domain; hits on a boundary segment are not stated here
    a.pos s ∈ O →
    -- the common point `a(s) = b(t)`, each line a simple arc near it with continuous secant angles (caption)
    a.pairedAt b s t →
    -- isolated contact: no other stretch of `a`, and no stretch of `b` before `t`, comes back to the common point; near
    -- it the removed set is the two local arcs (not said in the print, see the header)
    a.isolatedIn a.I s → b.fresh t →
    -- the conditional law: flow line data on both lines, near the common point on the side of the hit, with the
    -- heights standing on the mean (theorem, conditional law)
    (∃ δ > 0, HeightOn M k O (traces a b t) a (Ioo s (s + δ)) e a.offset ∧
      HeightOn M k O (traces a b t) b (Ioo (t - δ) t) e b.offset) →
    GapIsJump O M k a b s t e

/-- In the conic setting: if two lines meet at an isolated common point other than `0`, and near it both carry on the
side of the hit the flow line data of `M - α arg - β log|·|` for a continuous branch of the argument near the point,
with heights equal to their offsets, then the gap of the two lines is the print's height difference `D` of the same
function `M - α arg - β log|·|`, which is the field `h_{αβ}` of the print near the point. -/
def gap_is_jump_conic : Prop :=
  ∀ (k α β : ℝ) (M Θ₀ : ℂ → ℝ) (V : Set ℂ) (a b : Passage) (s t : ℝ) (e : Side),
    -- flow lines of the field, `0 < κ < 4`, as in the theorem
    flowing k →
    -- the conic parameter of the field with the arg and log terms (theorem, last part; `α > -χ`)
    -chi k < α →
    -- the common point `a(s) = b(t)`, each line a simple arc near it with continuous secant angles (caption)
    a.pairedAt b s t →
    -- isolated contact: no other stretch of `a`, and no stretch of `b` before `t`, comes back to the common point; near
    -- it the removed set is the two local arcs (not said in the print, see the header)
    a.isolatedIn a.I s → b.fresh t →
    -- the singular point `0` is not the common point
    a.pos s ≠ 0 →
    -- a continuous branch of the argument near the common point; this keeps the cut away from it
    IsOpen V → a.pos s ∈ V → ContinuousOn Θ₀ V → (∀ z ∈ V, ArgOf (Θ₀ z) z) →
    -- the conditional law: `α`-flow line data on both lines near the common point on the side of the hit, with the
    -- heights standing on the mean; the arg and log terms are added as in the project's line data
    (∃ δ > 0,
      HeightOn (fun z => M z - α * Θ₀ z - β * Real.log ‖z‖) k univ (traces a b t) a (Ioo s (s + δ)) e a.offset ∧
      HeightOn (fun z => M z - α * Θ₀ z - β * Real.log ‖z‖) k univ (traces a b t) b (Ioo (t - δ) t) e b.offset) →
    GapIsJump univ (fun z => M z - α * Θ₀ z - β * Real.log ‖z‖) k a b s t e

end IGBlueprint.PrintedHeightJump
