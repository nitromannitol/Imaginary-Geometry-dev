import IGBlueprint.Lib.PrintedP18Ray

/-!
# IG IV, Theorem 1.8, last sentence, for a line from inside, among rays which do not return to their start

`RayLastAway` is `RayLast` of `PrintedP18Ray` among the rays which never return to their starting point:
the line is such a ray, and it is compared with such rays only. The clause is needed by the types. The
passage of a ray writes its position through a logarithm of its trace, so where the trace is back at the
starting point the passage jumps, a piece of it across that time is the curve of a discontinuous function,
and `FromTipRay` says nothing through such a piece. The print does not have the clause. For the line
itself it is proved (`N28_2Fin.Fine` of a sampled ray keeps the trace away from the start, see `trace_ne` in
`PrintedP18RayUnique`), so it restricts only the second ray `Y`; that no flow line of the conditional field
from the tip returns to the starting point is a property of the law and is not proved here.

Statements only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

/-- `FromTipRay`, and `Y` does not return to its starting point `z`: its trace is away from the start at
every time at which it is defined. Not only up to `t`: a stretch joined by a helper may end later. -/
structure FromTipRayAway (k θ : ℝ) (z : ℂ) (h : HField) (A : ℕ → Passage) (T Z : Set ℂ) (γ Y : Ray)
    (s t : ℝ) : Prop extends FromTipRay k θ z h A T Z γ Y s t where
  away : ∀ v, Ray.live (around hWin z) Y v → (Ray.atClock (around hWin z) Y v).η v ≠ 0

/-- `OnlyRay` among the rays which do not return to their start: the ray is one of them, and every one of
them is the same curve as the ray up to the first contact of either. -/
def OnlyRayAway (k θ : ℝ) (z : ℂ) (h : HField) (A : ℕ → Passage) (T Z : Set ℂ) (γ : Ray) (s : ℝ) :
    Prop :=
  let B := Passage.ray hWin z γ k θ
  (∀ t, s < t → (∀ v ∈ Icc s t, v ∈ B.I ∧ B.pos v ∉ T) → FromTipRayAway k θ z h A T Z γ γ s t) ∧
  ∀ (Y : Ray) (t t₁ : ℝ), FromTipRayAway k θ z h A T Z γ Y s t → s < t₁ →
    (∀ v ∈ Icc s t₁, v ∈ B.I ∧ B.pos v ∉ T) →
    SameUpTo (fun u => B.piece s u) (fun u => (Passage.ray hWin z Y k θ).piece s u) s t₁ t

namespace P18

variable {p q N : ℕ} {Ω : Type}

/-- `Lines.rayFrom` with the clause. -/
def Lines.rayFromAway (S : Lines p q N Ω) (i : Fin q) (T : Set ℂ) (ω : Ω) (s : ℝ) (Y : Ray) (t : ℝ) :
    Prop :=
  FromTipRayAway S.k (S.θ i) (S.z i) (S.h ω) (S.helper (.inr i) ω) T (S.rest ω) (S.γ i ω) Y s t

/-- `Lines.rayOnly` with the clause, on both sides of the comparison. -/
def Lines.rayOnlyAway (S : Lines p q N Ω) (i : Fin q) (T : Set ℂ) (ω : Ω) (s : ℝ) : Prop :=
  OnlyRayAway S.k (S.θ i) (S.z i) (S.h ω) (S.helper (.inr i) ω) T (S.rest ω) (S.γ i ω) s ∧
  ∀ (Y : Ray) (τ τ' : ℝ) (w w' : ℂ),
    Contacts (S.ray i ω) T s τ w → Contacts (Passage.ray hWin (S.z i) Y S.k (S.θ i)) T s τ' w' →
    (∀ t ∈ Ioo s τ', S.rayFromAway i T ω s Y t) →
    w = w' ∧ SameToContact (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s τ τ'

/-- **`RayLast` among the rays which do not return to their starting point**, at the same times. -/
def RayLastAway [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ i : Fin q,
    (∀ s, S.rayStop i ω s → s ∈ (S.ray i ω).I → (S.ray i ω).pos s ∉ S.others (.inr i) ω →
      S.rayOnlyAway i (S.others (.inr i) ω) ω s) ∧
    ((∀ j, S.ξ j = .inr i → S.ρ j ω = ⊥) →
      (S.z i ∉ S.all ω → ∃ s : ℚ, ∀ v : ℝ, v ≤ s → v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω) ∧
      ∀ s : ℚ, (∀ v : ℝ, v ≤ s → v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω) →
        S.rayOnlyAway i (S.all ω) ω s)

end P18

end IGBlueprint.PrintedIV
