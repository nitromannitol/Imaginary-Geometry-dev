import IGBlueprint.Lib.PrintedP18Stops

/-!
# IG IV, Theorem 1.8, last sentence, for a line from inside, when other lines are drawn completely

"On the event that `ηᵢ(tᵢ)` is disjoint from `∂D_N ∖ ηᵢ([0,tᵢ))`, the continuation of `ηᵢ` stopped upon
hitting `∂D_N ∖ ηᵢ([0,tᵢ))` is almost surely equal to the flow line of the conditional GFF `h` given `F`
starting at `ηᵢ(tᵢ)` with angle `θᵢ` stopped upon hitting `∂D_N ∖ ηᵢ([0,tᵢ])`."

`RayLast` is `OnlyRay` of `PrintedP4LastSentenceH` with the stops of `Lines`: in any order, and the other
lines stopped or drawn completely. `RayDouble` is the part of the printed event which `RayLast` leaves
out: the tip lies on another line, but only at a point which the line itself has passed before (print:
`ηᵢ([0,tᵢ))` is taken out of `∂D_N`), and the line is not stopped at such points later on either. There the
tip has no half disk in the domain, so the germ of `RayLast` does not describe it. What is asked instead
is that the continuation is a function of the pieces and the field in the rest, and that it is run by
helper lines wherever it is off the other lines.

Two points where the types say less than one could wish:
* if nothing of the line `i` is drawn, `RayLast` speaks from every rational time before the first contact,
  not from the starting point `zᵢ` itself;
* `RayDouble` says that the continuation is determined and that it is run by helper lines. It does not say
  that a second flow line of the conditional field from the same tip agrees with it. The print says that the
  continuation "is almost surely equal to the flow line of the conditional GFF" and has no separate sentence
  on uniqueness.

Statements only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

namespace Lines

variable {p q N : ℕ} {Ω : Type} (S : Lines p q N Ω)

/-- `Y` is a flow line of the conditional field, with the angle of the line `i`, from the tip of that line
at time `s` up to time `t`; `T` is the set it stays off. -/
def rayFrom (i : Fin q) (T : Set ℂ) (ω : Ω) (s : ℝ) (Y : Ray) (t : ℝ) : Prop :=
  FromTipRay S.k (S.θ i) (S.z i) (S.h ω) (S.helper (.inr i) ω) T (S.rest ω) (S.γ i ω) Y s t

/-- The line `i` is the one flow line of the conditional field from its tip at time `s`, off `T`, and a
second one which is followed up to its first contact makes it at the same point, after the same curve. -/
def rayOnly (i : Fin q) (T : Set ℂ) (ω : Ω) (s : ℝ) : Prop :=
  OnlyRay S.k (S.θ i) (S.z i) (S.h ω) (S.helper (.inr i) ω) T (S.rest ω) (S.γ i ω) s ∧
  ∀ (Y : Ray) (τ τ' : ℝ) (w w' : ℂ),
    Contacts (S.ray i ω) T s τ w → Contacts (Passage.ray hWin (S.z i) Y S.k (S.θ i)) T s τ' w' →
    (∀ t ∈ Ioo s τ', S.rayFrom i T ω s Y t) →
    w = w' ∧ SameToContact (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s τ τ'

/-- The part of the other lines at which the line `i`, stopped at `s`, has to stop: `∂D_N ∖ ηᵢ([0,tᵢ))`
inside the half plane. -/
def stopSet (i : Fin q) (ω : Ω) (s : ℝ) : Set ℂ :=
  S.others (.inr i) ω \ (S.ray i ω).pos '' {u | u ∈ (S.ray i ω).I ∧ u < s}

end Lines

/-- **The last sentence for a line from inside**, the other lines stopped or complete: at its last stop, if
it has one, and from every rational time before its first contact, if nothing of it is drawn. -/
def RayLast {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ i : Fin q,
    (∀ s, S.rayStop i ω s → s ∈ (S.ray i ω).I → (S.ray i ω).pos s ∉ S.others (.inr i) ω →
      S.rayOnly i (S.others (.inr i) ω) ω s) ∧
    ((∀ j, S.ξ j = .inr i → S.ρ j ω = ⊥) →
      (S.z i ∉ S.all ω → ∃ s : ℚ, ∀ v : ℝ, v ≤ s → v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω) ∧
      ∀ s : ℚ, (∀ v : ℝ, v ≤ s → v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω) →
        S.rayOnly i (S.all ω) ω s)

/-- **The rest of the printed event**: the tip may lie on another line at a point of its own past, and the
line goes on through such points. -/
def RayDouble {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  -- where the line is after its stop, up to the printed contact, is read from the pieces and the field
  (∀ (i : Fin q) (u : ℚ), 0 < u → ∀ B : Set ℂ, MeasurableSet B →
    Known P (restSigma P S.record S.h S.rest)
      {ω | ∃ s : ℝ, S.rayStop i ω s ∧
        (∀ v ∈ Icc s (s + u), v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.stopSet i ω s) ∧
        (S.ray i ω).pos (s + u) ∈ B}) ∧
  -- off the other lines it is run by helper lines
  ∀ᵐ ω ∂P, ∀ (i : Fin q) (s : ℝ), S.rayStop i ω s → ∀ t, s < t →
    (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.stopSet i ω s) →
    (S.ray i ω).pos t ∉ S.others (.inr i) ω →
      Goes (S.helper (.inr i) ω) (S.rest ω) (S.ray i ω) (S.others (.inr i) ω) s t

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- The ray `Y`, started at the point of the line `i`, stays in the domain and off the other lines from `s`
until `τ`, and arrives there at the point `w` of another line or of the boundary. -/
def MeetsAt (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (Y : Ray) (s τ : ℝ) (w : ℂ) : Prop :=
  s < τ ∧
  (∀ v ∈ Ico s τ, Ray.live (around d.b.U (d.z i)) Y v ∧ Ray.atPoint d.b.U (d.z i) Y v ∉ r.others x i) ∧
  Tendsto (Ray.atPoint d.b.U (d.z i) Y) (𝓝[<] τ) (𝓝 w) ∧ (w ∈ r.others x i ∨ w ∉ points d.b.U)

/-- The two families of curves, followed from `s` up to `τ` and `τ'`, are the same curves. -/
def SameCurves (c e : ℝ → Curve) (s τ τ' : ℝ) : Prop :=
  (∀ u ∈ Ioo s τ, ∃ u' ∈ Ioo s τ', c u = e u') ∧ ∀ u' ∈ Ioo s τ', ∃ u ∈ Ioo s τ, c u = e u'

/-- **The last sentence for every background, all lines from inside**, lines drawn completely allowed. The tip
is at the last stop of the line; or it is at a rational time after everything that is drawn of the line, so
that a line of which nothing is drawn is covered from every rational time. The line itself is a flow line of
the conditional field from its tip; every such flow line is the same curve as the line; and one which is
followed up to its first contact makes it at the same point as the line, after the same curve. -/
def LastSentenceInteriorWhole : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
    (r : SurveyRun d m Ω), r.legal P → d.ordinary →
    ∀ᵐ x ∂P, ∀ i s, tipFree r x i s → (r.current x i s ∨ ∃ q : ℚ, s = q) →
      let V := around d.b.U (d.z i)
      let line := fun u => (Ray.atClock V (r.γ x i) u).portion s u
      (∀ t, s < t → (∀ v ∈ Icc s t, tipFree r x i v) → FlowFromTip r x i s t (r.γ x i)) ∧
      (∀ (Y : Ray) (t t₁ : ℝ), FlowFromTip r x i s t Y → s < t₁ →
        (∀ v ∈ Icc s t₁, tipFree r x i v) →
        SameUpTo line (fun u => (Ray.atClock V Y u).portion s u) s t₁ t) ∧
      ∀ (Y : Ray) (τ τ' : ℝ) (w w' : ℂ), MeetsAt r x i (r.γ x i) s τ w → MeetsAt r x i Y s τ' w' →
        (∀ t ∈ Ioo s τ', FlowFromTip r x i s t Y) →
        w = w' ∧ SameCurves line (fun u => (Ray.atClock V Y u).portion s u) s τ τ'

/-- The form without complete lines follows. -/
theorem lastSentenceInterior_of_whole (H₀ : LastSentenceInteriorWhole) : LastSentenceInterior := by
  intro n m Ω _ d P r hl _ ho
  filter_upwards [H₀ n m Ω d P r hl ho] with x hx i s hs hcur
  exact ⟨(hx i s hs (Or.inl hcur)).1, (hx i s hs (Or.inl hcur)).2.1⟩

/-- `RayDouble` for every background, the plane included: the tip of the line `i` may lie on another line at
a point which the line `i` has passed before, and the line goes on through such points. -/
def InteriorDouble : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
    (r : SurveyRun d m Ω), r.legal P → d.ordinary →
    let live := fun (x : Ω) (i : Fin n) (v : ℝ) => Ray.live (around d.b.U (d.z i)) (r.γ x i) v
    let stops := fun (x : Ω) (i : Fin n) (s : ℝ) =>
      r.others x i \ r.position x i '' {u | live x i u ∧ u < s}
    (∀ (i : Fin n) (u : ℚ), 0 < u → ∀ B : Set ℂ, MeasurableSet B →
      Known P (restSigma P r.R r.field (points ∘ r.complement))
        {x | ∃ s : ℝ, r.current x i s ∧
          (∀ v ∈ Icc s (s + u), live x i v ∧ r.position x i v ∉ stops x i s) ∧
          r.position x i (s + u) ∈ B}) ∧
    ∀ᵐ x ∂P, ∀ (i : Fin n) (s : ℝ), r.current x i s → ∀ t, s < t →
      (∀ v ∈ Icc s t, live x i v ∧ r.position x i v ∉ stops x i s) →
      r.position x i t ∉ r.others x i → followsNear r x i s t

end IGBlueprint.PrintedIV.P18
