import IGBlueprint.Lib.Stm31_2
import IGBlueprint.HalfRays
import IGBlueprint.S31NetsData
import IGBlueprint.S25Interior
import IGBlueprint.Lib.N43_1FinRay
import IGBlueprint.Lib.N28_4FinRule

/-!
# Node 43.2: the separate steps

The ray of angle `θ` from `z` in the field `h` is `halfRay k θ b z h`; `Xr k θ b z h` is its position on its own clock and
`Lv k θ b z h` the set of its live times.

* `LandStep`: the ray lands (at a real point or at the pole). It follows from
  - `ContactStep`: two rays whose angles differ by a multiple of `π`: at a common point the second one stays on one side of
    the first one, or it follows it for ever;
  - `ChordStep`: over every interval without changes there is an arc of a boundary chord, from a point of the interval into
    the half-plane, whose compact pieces are pieces of rays from any dense list, of one angle `θ + n π`;
  - `BarrierStep` (deterministic): a path which leaves all compact sets and cannot cross two such arcs does not return for
    ever both to a point between their feet and to a point outside.
* `NullStep`: the ray does not land in a given null set off the changes. It follows from
  - `TailStep`: if the ray ends in the open set `O`, then a ray from a dense list which stays in `O` lands at the same point;
  - `ShiftStep`: for the constant height a horizontal shift of the seed shifts the landing point, so almost every seed on a
    horizontal line misses the null set.
* `PoleStep`: the last clause, from the third clause of 25.6 in the wording of the other group (`Repaired25_6`).
* `CloseStep` (deterministic): the stopped curves of a ray which lands converge to a curve with the right ends.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N28_2Fin (Co Fol neg)
open IGBlueprint.Lib.N28_4Fin (pass)

/-! ### The open inputs -/

/-- The frozen statement of node 31.2. -/
def Frozen31_2 : Prop := IGBlueprint.Lib.Stm.n31_2

namespace R25
open scoped Classical

/-- The statement of node 25.6. -/
def Repaired25_6 : Prop := type_of% @IGBlueprint.n25_6

end R25

/-! ### The rays -/

/-- The position of the ray from `z` on its clock. -/
def Xr (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) : ℝ → ℂ := N43_1Fin.pos hWin z (halfRay k θ b z h)

/-- The live times of the ray from `z`. -/
def Lv (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) : Set ℝ := Alive (around hWin z) (halfRay k θ b z h)

/-- The ray from `z` lands at `q`. -/
def Lands (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) (q : Sph) : Prop := Ray.lands hWin z (halfRay k θ b z h) q

/-! ### The steps -/

/-- **The ray lands.** -/
def LandStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ), flowing k → b.valid → z ∈ H →
    ∀ᵐ h ∂b.law, ∃ q ∈ frontier half, Lands k θ b z h q

/-- **The ray misses a null set of the open steps.** -/
def NullStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ), flowing k → b.valid → z ∈ H →
    ∀ A : Set ℝ, Disjoint A (b.changes : Set ℝ) → volume A = 0 →
      ∀ᵐ h ∂b.law, ∀ x ∈ A, ¬ Lands k θ b z h (realPt x)

/-- **The ray misses the pole**, for a constant height. -/
def PoleStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ), flowing k → b.valid → z ∈ H → 2 < k → b.level →
    ∀ᵐ h ∂b.law, ¬ Lands k θ b z h pole

/-- **The curve of a ray which lands** (deterministic). -/
def CloseStep : Prop :=
  ∀ (z : ℂ) (γ : Ray) (q : Sph), z ∈ H → N28_2Fin.Fine (around hWin z) γ → q ∈ frontier half → Ray.lands hWin z γ q →
    Ray.closedAt hWin z γ (Ray.limitPath hWin z γ) ∧ (Ray.limitPath hWin z γ).finish = q ∧
      (Ray.limitPath hWin z γ).trace ⊆ closure half ∧ ∀ n, (Ray.geometry hWin z γ n).trace ⊆ closure half

/-! ### The steps for the landing -/

/-- Near the common point `β s = x t` the path `x` stays on one side of the arc `β`, without a common arc. -/
def Blocks (β x : ℝ → ℂ) (s t : ℝ) : Prop :=
  ¬ Co β x s t ∧ ¬ Co β (neg x) s (-t) ∧
    ∃ (e : Side) (f : Flattening), f.straight (pass β) s ∧ ∀ᶠ u in 𝓝 t, 0 ≤ f.height e (pass x) u

/-- **Contacts of two rays whose angles differ by a multiple of `π`.** -/
def ContactStep : Prop :=
  ∀ (k θ : ℝ) (n : ℤ) (b : Steps) (z w : ℂ), flowing k → b.valid → z ∈ H → w ∈ H →
    ∀ᵐ h ∂b.law, ∀ s ∈ Lv k (θ + n * π) b w h, ∀ t ∈ Lv k θ b z h, Xr k (θ + n * π) b w h s = Xr k θ b z h t →
      Blocks (Xr k (θ + n * π) b w h) (Xr k θ b z h) s t ∨
        ∀ s' ∈ Lv k (θ + n * π) b w h, s ≤ s' → ∃ t' ∈ Lv k θ b z h, t ≤ t' ∧
          Xr k θ b z h t' = Xr k (θ + n * π) b w h s'

/-- An arc from the real point `x` into the half-plane. -/
structure Foot (β : ℝ → ℂ) (x : ℝ) : Prop where
  cont : ContinuousOn β (Icc 0 1)
  inj : InjOn β (Icc 0 1)
  start : β 0 = x
  up : ∀ s ∈ Ioc (0 : ℝ) 1, β s ∈ H

/-- **Boundary chords represented by rays.** -/
def ChordStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (p q : ℝ), flowing k → b.valid → p < q → Disjoint (Ioo p q) (b.changes : Set ℝ) →
    ∃ n : ℤ, ∀ d : ℕ → ℂ, denseList hWin d → ∀ᵐ h ∂b.law, ∃ (β : ℝ → ℂ) (x : ℝ), x ∈ Ioo p q ∧ Foot β x ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∃ i σ, Fol β (Xr k (θ + n * π) b (d i) h) s 1 σ ∧ σ s ∈ Lv k (θ + n * π) b (d i) h ∧
        σ 1 ∈ Lv k (θ + n * π) b (d i) h

/-- The path `x`, on the times `I`, does not cross the arc `β`: at a common point it stays on one side, or it follows the arc. -/
def Stays (β x : ℝ → ℂ) (I : Set ℝ) : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ I, β s = x t → Blocks β x s t ∨ ∀ s' ∈ Icc s 1, ∃ t' ∈ I, t ≤ t' ∧ x t' = β s'

/-- `q` is a limit point of the path at its end. -/
def Clusters (x : ℝ → ℂ) (I : Set ℝ) (q : Sph) : Prop := ∀ a ∈ I, ∀ O ∈ 𝓝 q, ∃ t ∈ I, a < t ∧ pt (x t) ∈ O

/-- **Two arcs separate the end of the path** (deterministic). The path is simple near each time: a path which rests on
the arc could leave it on the other side. -/
def BarrierStep : Prop :=
  ∀ (x : ℝ → ℂ) (I : Set ℝ), I.OrdConnected → IsOpen I → I.Nonempty → ContinuousOn x I → MapsTo x I H →
    (∀ t ∈ I, N28_2Fin.LocArc x t) →
    (∀ K ⊆ H, IsCompact K → ∃ a ∈ I, ∀ t ∈ I, a < t → x t ∉ K) →
    ∀ (β₁ β₂ : ℝ → ℂ) (x₁ x₂ : ℝ), x₁ < x₂ → Foot β₁ x₁ → Foot β₂ x₂ → Stays β₁ x I → Stays β₂ x I →
      ∀ m ∈ Ioo x₁ x₂, ∀ q ∈ frontier half, q ∉ realPt '' Icc x₁ x₂ → Clusters x I (realPt m) → ¬ Clusters x I q

/-! ### The steps for the null sets -/

/-- **A ray from a dense list ends like the given ray and stays near its end.** -/
def TailStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ) (d : ℕ → ℂ), flowing k → b.valid → z ∈ H → denseList hWin d →
    ∀ᵐ h ∂b.law, ∀ O : Set ℂ, IsOpen O → ∀ a ∈ Lv k θ b z h, (∀ t ∈ Lv k θ b z h, a < t → Xr k θ b z h t ∈ O) →
      ∀ q, Lands k θ b z h q → ∃ i, d i ∈ O ∧ (∀ t ∈ Lv k θ b (d i) h, Xr k θ b (d i) h t ∈ O) ∧ Lands k θ b (d i) h q

/-- The half-disc over a real interval. -/
def hBall (x r : ℝ) : Set ℂ := H ∩ Metric.ball (x : ℂ) r

/-- **Almost every seed on a horizontal line misses the null set**, inside a half-disc over an interval without changes. -/
def ShiftStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (x₀ r r' : ℝ), flowing k → b.valid → 0 < r → r < r' →
    Disjoint (Metric.ball x₀ r') (b.changes : Set ℝ) → ∀ A : Set ℝ, volume A = 0 → ∀ w ∈ H,
      ∀ᵐ t : ℝ, w + t ∈ hBall x₀ r → ∀ᵐ h ∂b.law, ∀ x ∈ A,
        ¬ (Lands k θ b (w + t) h (realPt x) ∧ ∀ s ∈ Lv k θ b (w + t) h, Xr k θ b (w + t) h s ∈ hBall x₀ r)

end IGBlueprint.Lib.N43_2Fin
