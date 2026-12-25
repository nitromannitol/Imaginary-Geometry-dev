import IGBlueprint.Lib.PrintedP18Ray

/-!
# IG IV, Theorem 1.8, last sentence, at a tip on another line at a point of the line's own past

"On the event that `ηᵢ(tᵢ)` is disjoint from `∂D_N ∖ ηᵢ([0,tᵢ))`, the continuation of `ηᵢ` stopped upon
hitting `∂D_N ∖ ηᵢ([0,tᵢ))` is almost surely equal to the flow line of the conditional GFF `h` given `F`
starting at `ηᵢ(tᵢ)` with angle `θᵢ` stopped upon hitting `∂D_N ∖ ηᵢ([0,tᵢ])`."

The event of the print allows a tip on another line `ηₖ`, if the line `i` has been at that point before.
Every disk around such a tip meets `ηₖ`, so the germ in the half disk at the tip, which starts the flow
line in `RayLast`, is not available. Here a flow line of the conditional field from the tip is a curve `Y`
with the past of the line which

* stays in the domain and off `∂D_N ∖ ηᵢ([0,tᵢ))`;
* runs along nothing: in every time interval it has a point in the domain `D_N` which is left;
* is run by helper lines wherever it is off the other lines;
* turns to the side of the line: whenever `Y` and the line agree up to a time `r`, then arbitrarily soon
  after `r` a point of `Y` and a point of the line are joined inside `D_N`, within an arbitrarily small
  disk around the common position. At `r = tᵢ` this says from which side the tip is approached; at later
  times it says the same at points where the line touches its old past on another line.

These four conditions are those of (a). They do not single the line out: they see the curve `Y` and
not the multiple of `2π` in its angle, so a second flow line of the conditional field which leaves the
tip into the same sector with its angle turned by `2π` passes them, and at a later touching point on
another line nothing forces `Y` to go on like the line. So (b) compares the line with fewer curves.
Such a `Y` also

* is linked to the line at the tip: arbitrarily close to the tip, one helper line (in a general
  background one flow line read in a small travel disk) runs along a piece of `Y` and along a piece of
  the line, near the tip and in the domain `D_N` which is left;
* is run by helper lines at every time, touching points on other lines included;
* if the tip is off the other lines, starts there as the germ of a flow line of the conditional field;
* (upper half plane) does not return to the starting point of the line.

The link asks more than that `Y` has the heights of the line: it gives the two a common stretch
arbitrarily close to the tip. So (b) says that a flow line from the tip which is linked to the line in
this way is the line. That every flow line with the heights of the line is linked to it is not stated,
and no heights are read from the conditional field at the prime end. So uniqueness at the tip is
largely put into the condition.

(b) asks nothing about where the tip is, so it also covers a tip off the other lines with a later touch.
It contains that the line is one of the curves compared. The set `∂D_N ∖ ηᵢ([0,tᵢ))` here need not be
closed: at a point which the line only approaches, the clause on contacts says nothing.

No premise that the lines escape: `escapes_of_legal` gives it.

Statements only. Nothing here is proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

/-! The upper half plane; other domains by the chart. -/

namespace Lines

variable {p q N : ℕ} {Ω : Type} (S : Lines p q N Ω)

/-- `Y`, from the tip of the line `i` at time `s` up to time `t`, is a flow line of the conditional field
from that tip, in the sense which makes sense also when the tip is on another line. -/
structure FromDoubleRay (i : Fin q) (ω : Ω) (s : ℝ) (Y : Ray) (t : ℝ) : Prop where
  lt : s < t
  regular : IGBlueprint.Lib.N25_1Fin.Rg (.flow S.k 0 0) (around hWin (S.z i)) Y
  past : ∀ v ≤ s, Ray.atClock (around hWin (S.z i)) Y v = Ray.atClock (around hWin (S.z i)) (S.γ i ω) v
  free : ∀ v ∈ Icc s t,
    let C := Passage.ray hWin (S.z i) Y S.k (S.θ i)
    v ∈ C.I ∧ C.pos v ∈ H ∧ C.pos v ∉ S.stopSet i ω s
  dense : ∀ a b, s ≤ a → a < b → b ≤ t →
    ∃ v ∈ Ioo a b, (Passage.ray hWin (S.z i) Y S.k (S.θ i)).pos v ∈ S.rest ω
  side : ∀ r ∈ Ico s t,
    let C := Passage.ray hWin (S.z i) Y S.k (S.θ i)
    (∀ u ∈ Icc s r, C.pos u = (S.ray i ω).pos u) → ∀ ε > 0,
      ∃ v ∈ Ioo r (min t (r + ε)), ∃ v' ∈ Ioo r (r + ε), v' ∈ (S.ray i ω).I ∧
        JoinedIn (S.rest ω ∩ Metric.ball (C.pos r) ε) (C.pos v) ((S.ray i ω).pos v')
  goes : ∀ v, s < v → v < t →
    let C := Passage.ray hWin (S.z i) Y S.k (S.θ i)
    C.pos v ∉ S.others (.inr i) ω →
      Goes (S.helper (.inr i) ω) (S.rest ω) C (S.others (.inr i) ω) s v

/-- Arbitrarily close to the tip one helper line runs along a piece of `Y` and along a piece of the
line `i`, and between the two pieces it stays within `ε` of the tip and in the domain which is left. -/
def SharesHelper (i : Fin q) (ω : Ω) (s : ℝ) (Y : Ray) : Prop :=
  let C := Passage.ray hWin (S.z i) Y S.k (S.θ i)
  let B := S.ray i ω
  ∀ ε > 0, ∃ (n : ℕ) (a c a' c' u₀ u₁ u₀' u₁' : ℝ),
    let A := S.helper (.inr i) ω n
    s < a ∧ a < c ∧ c < s + ε ∧ s < a' ∧ a' < c' ∧ c' < s + ε ∧ u₀ < u₁ ∧ u₀' < u₁' ∧
    Icc a c ⊆ C.I ∧ Icc a' c' ⊆ B.I ∧
    A.piece u₀ u₁ = C.piece a c ∧ A.piece u₀' u₁' = B.piece a' c' ∧
    ∀ u ∈ Icc (min u₀ u₀') (max u₁ u₁'), u ∈ A.I ∧ A.pos u ∈ S.rest ω ∩ Metric.ball (B.pos s) ε

/-- `FromDoubleRay` with what the line is compared by: a link to it near the tip, helper lines at every time,
the germ at a tip off the other lines, and no return to the starting point. -/
structure FromTouchRay (i : Fin q) (ω : Ω) (s : ℝ) (Y : Ray) (t : ℝ) : Prop
    extends S.FromDoubleRay i ω s Y t where
  away : ∀ v, Ray.live (around hWin (S.z i)) Y v → (Ray.atClock (around hWin (S.z i)) Y v).η v ≠ 0
  heights : S.SharesHelper i ω s Y
  touch : ∀ v, s < v → v < t →
    Goes (S.helper (.inr i) ω) (S.rest ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i))
      (S.stopSet i ω s) s v
  start : (S.ray i ω).pos s ∉ S.others (.inr i) ω →
    tipGerm (S.z i) Y S.k (S.θ i) (S.h ω) (S.others (.inr i) ω) (S.rest ω) s

end Lines

/-- **(a)** At a tip on another line at a point of its own past, the continuation of the line is a flow line
of the conditional field from the tip, up to every time before it hits `∂D_N ∖ ηᵢ([0,tᵢ))`. -/
def RayDoubleFrom {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) :
    Prop :=
  ∀ᵐ ω ∂P, ∀ (i : Fin q) (s : ℝ), S.rayStop i ω s → s ∈ (S.ray i ω).I →
    (S.ray i ω).pos s ∈ S.others (.inr i) ω → ∀ t, s < t →
      (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
        (S.ray i ω).pos v ∉ S.stopSet i ω s) →
      S.FromDoubleRay i ω s (S.γ i ω) t

/-- **(b)** At the last stop of the line, wherever its tip lies, the line is such a flow line from the tip;
every flow line of the conditional field from the tip which is linked to the line near the tip is the
line, up to the first contact of either; and a second one makes this contact at the same point. -/
def RayDoubleOnly {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) :
    Prop :=
  ∀ᵐ ω ∂P, ∀ (i : Fin q) (s : ℝ), S.rayStop i ω s → s ∈ (S.ray i ω).I →
    (∀ t, s < t →
      (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
        (S.ray i ω).pos v ∉ S.stopSet i ω s) →
      S.FromTouchRay i ω s (S.γ i ω) t) ∧
    (∀ (Y : Ray) (t t₁ : ℝ), S.FromTouchRay i ω s Y t → s < t₁ →
      (∀ v ∈ Icc s t₁, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
        (S.ray i ω).pos v ∉ S.stopSet i ω s) →
      SameUpTo (fun u => (S.ray i ω).piece s u)
        (fun u => (Passage.ray hWin (S.z i) Y S.k (S.θ i)).piece s u) s t₁ t) ∧
    ∀ (Y : Ray) (τ τ' : ℝ) (w w' : ℂ),
      Contacts (S.ray i ω) (S.stopSet i ω s) s τ w →
      Contacts (Passage.ray hWin (S.z i) Y S.k (S.θ i)) (S.stopSet i ω s) s τ' w' →
      (∀ t ∈ Ioo s τ', S.FromTouchRay i ω s Y t) →
      w = w' ∧ SameToContact (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s τ τ'

/-! Every background, the plane included. -/

/-- `∂D_N ∖ ηᵢ([0,tᵢ))` inside the domain: the other lines without the past of the line before `s`. -/
def pastOff {n m : ℕ} {Ω : Type} {d : Survey n} (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (s : ℝ) :
    Set ℂ :=
  r.others x i \ r.position x i '' {u | Ray.live (around d.b.U (d.z i)) (r.γ x i) u ∧ u < s}

/-- `Y` stays in the domain and off `pastOff` from `s` until `τ`, and arrives there at the point `w` of
`pastOff` or of the boundary of the domain. -/
def MeetsPast {n m : ℕ} {Ω : Type} {d : Survey n} (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (Y : Ray)
    (s τ : ℝ) (w : ℂ) : Prop :=
  s < τ ∧
  (∀ v ∈ Ico s τ, Ray.live (around d.b.U (d.z i)) Y v ∧ Ray.atPoint d.b.U (d.z i) Y v ∉ pastOff r x i s) ∧
  Tendsto (Ray.atPoint d.b.U (d.z i) Y) (𝓝[<] τ) (𝓝 w) ∧ (w ∈ pastOff r x i s ∨ w ∉ points d.b.U)

/-- `FromDoubleRay` for a line from inside in any background. -/
structure FlowFromDouble {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}
    (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (s t : ℝ) (Y : Ray) : Prop where
  lt : s < t
  regular : IGBlueprint.Lib.N25_1Fin.Rg d.p (around d.b.U (d.z i)) Y
  past : ∀ v ≤ s, Ray.atClock (around d.b.U (d.z i)) Y v
    = Ray.atClock (around d.b.U (d.z i)) (r.γ x i) v
  domain : (withRay r i Y).complement x = r.complement x
  field : (withRay r i Y).field x = r.field x
  free : ∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) Y v ∧
    (withRay r i Y).position x i v ∉ pastOff r x i s
  dense : ∀ a b, s ≤ a → a < b → b ≤ t →
    ∃ v ∈ Ioo a b, (withRay r i Y).position x i v ∈ points (r.complement x)
  side : ∀ c ∈ Ico s t, (∀ u ∈ Icc s c, (withRay r i Y).position x i u = r.position x i u) → ∀ ε > 0,
    ∃ v ∈ Ioo c (min t (c + ε)), ∃ v' ∈ Ioo c (c + ε),
      Ray.live (around d.b.U (d.z i)) (r.γ x i) v' ∧
      JoinedIn (points (r.complement x) ∩ Metric.ball ((withRay r i Y).position x i c) ε)
        ((withRay r i Y).position x i v) (r.position x i v')
  goes : ∀ v, s < v → v < t → (withRay r i Y).position x i v ∉ r.others x i →
    followsNear (withRay r i Y) x i s v

/-- `followsNear` at a time which may be a touching point: the travel disk is not asked to miss the
other lines, and the line is off `pastOff` only. -/
def followsPast {n m : ℕ} {Ω : Type} {d : Survey n} (r : SurveyRun d m Ω) (x : Ω) (i : Fin n)
    (s t : ℝ) : Prop :=
  let V := around d.b.U (d.z i)
  ∃ (D : TravelDisk) (w : ℂ) (a b c c' : ℝ),
    0 < D.r ∧ ratPoint D.z ∧ (∃ q : ℚ, D.r = q) ∧ insideCompactly D.outer d.b.U ∧
    ratPoint w ∧ w ∈ points D.inside ∧ s < a ∧ a < t ∧ t < b ∧
    (∀ v ∈ Icc a b, Ray.live V (r.γ x i) v ∧ r.advancing x i v ∧
      r.position x i v ∉ pastOff r x i s ∧ r.position x i v ∈ points D.inside) ∧
    0 < c ∧ c < c' ∧ c' < 1 ∧
    let g := moveField (around D.collar w) w (d.θ i * d.p.σ) (r.field x)
    let f := D.graph d.p.q w (reduceField (Seed.flow d.p.q 0 0).r g)
    ((Ray.atClock V (r.γ x i) b).portion a b).map (translate (d.z i)) =
      (f.map (translate w)).part c c'

/-- Arbitrarily close to the tip, one flow line read in a small travel disk in the domain which is left
runs along a piece of `Y` and along a piece of the line `i`. -/
def SharesReading {n m : ℕ} {Ω : Type} {d : Survey n} (r : SurveyRun d m Ω) (x : Ω) (i : Fin n)
    (s : ℝ) (Y : Ray) : Prop :=
  let V := around d.b.U (d.z i)
  ∀ ε > 0, ∃ (D : TravelDisk) (w : ℂ) (a b a' b' c₁ c₂ c₁' c₂' : ℝ),
    0 < D.r ∧ ratPoint D.z ∧ (∃ q : ℚ, D.r = q) ∧ insideCompactly D.outer d.b.U ∧
    points D.outer ⊆ points (r.complement x) ∩ Metric.ball (r.position x i s) ε ∧
    ratPoint w ∧ w ∈ points D.inside ∧
    s < a ∧ a < b ∧ b < s + ε ∧ s < a' ∧ a' < b' ∧ b' < s + ε ∧
    (∀ v ∈ Icc a b, Ray.live V Y v ∧ Ray.atPoint d.b.U (d.z i) Y v ∈ points D.inside) ∧
    (∀ v ∈ Icc a' b', Ray.live V (r.γ x i) v ∧ r.position x i v ∈ points D.inside) ∧
    0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧ 0 < c₁' ∧ c₁' < c₂' ∧ c₂' < 1 ∧
    let g := moveField (around D.collar w) w (d.θ i * d.p.σ) (r.field x)
    let f := D.graph d.p.q w (reduceField (Seed.flow d.p.q 0 0).r g)
    ((Ray.atClock V Y b).portion a b).map (translate (d.z i)) = (f.map (translate w)).part c₁ c₂ ∧
    ((Ray.atClock V (r.γ x i) b').portion a' b').map (translate (d.z i)) =
      (f.map (translate w)).part c₁' c₂'

/-- `FromTouchRay` for a line from inside in any background. -/
structure FlowFromTouch {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}
    (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (s t : ℝ) (Y : Ray) : Prop
    extends FlowFromDouble r x i s t Y where
  heights : SharesReading r x i s Y
  touch : ∀ v, s < v → v < t → followsPast (withRay r i Y) x i s v
  start : r.position x i s ∉ r.others x i → outgoingFree (withRay r i Y) x i s

/-- **(a)** in every background. -/
def InteriorDoubleFrom : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
    (r : SurveyRun d m Ω), r.legal P → d.ordinary →
    ∀ᵐ x ∂P, ∀ (i : Fin n) (s : ℝ), r.current x i s → r.position x i s ∈ r.others x i → ∀ t, s < t →
      (∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
        r.position x i v ∉ pastOff r x i s) →
      FlowFromDouble r x i s t (r.γ x i)

/-- **(b)** in every background: the line is such a curve, every such curve is the line up to the first
contact of either, and one which is followed up to its first contact makes it at the same point as the
line, after the same curve. -/
def InteriorDoubleOnly : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
    (r : SurveyRun d m Ω), r.legal P → d.ordinary →
    ∀ᵐ x ∂P, ∀ (i : Fin n) (s : ℝ), r.current x i s →
      let V := around d.b.U (d.z i)
      let line := fun u => (Ray.atClock V (r.γ x i) u).portion s u
      (∀ t, s < t →
        (∀ v ∈ Icc s t, Ray.live V (r.γ x i) v ∧ r.position x i v ∉ pastOff r x i s) →
        FlowFromTouch r x i s t (r.γ x i)) ∧
      (∀ (Y : Ray) (t t₁ : ℝ), FlowFromTouch r x i s t Y → s < t₁ →
        (∀ v ∈ Icc s t₁, Ray.live V (r.γ x i) v ∧ r.position x i v ∉ pastOff r x i s) →
        SameUpTo line (fun u => (Ray.atClock V Y u).portion s u) s t₁ t) ∧
      ∀ (Y : Ray) (τ τ' : ℝ) (w w' : ℂ),
        MeetsPast r x i (r.γ x i) s τ w → MeetsPast r x i Y s τ' w' →
        (∀ t ∈ Ioo s τ', FlowFromTouch r x i s t Y) →
        w = w' ∧ SameCurves line (fun u => (Ray.atClock V Y u).portion s u) s τ τ'

end IGBlueprint.PrintedIV.P18
