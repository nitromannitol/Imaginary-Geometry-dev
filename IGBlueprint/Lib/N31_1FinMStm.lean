import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_1FinBkE
import IGBlueprint.Lib.N27_1FinDsB
import IGBlueprint.Lib.N27_1FinLan
import IGBlueprint.Lib.N28_2FinFine

/-!
# Node 31.1, pieces M and N7: statements

`BankTrial` (piece M): the receiver is the plane ray `e` up to the time `q`. A window is the image of the half disc of
radius `2 a` at a real point `y₀` of the cover chart `ph e q`, whose base lies in one bank `Bk d e q`. The window need not
be small: nothing is assumed on the oscillation of the chart. If the model ray `g` lands with wall gap zero at a point
`x` for which `y₀ + a x` is not in the bad set `N`, and the helper ray sees `g` through the window, then the helper ray
is a trial with gap zero for the receiver stopped at the time `q`.

`IsoNull` (piece N7): for almost every canonical ray, almost every bank point at the time zero is an isolated visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Sees Lands Reads Bk ph Ar hdk)

/-- The bank point `y` of the past up to `q` is an isolated visit. -/
def Iso (e : PlaneRay) (q y : ℝ) : Prop :=
  ∃ s < q, e.η s = Complex.exp (N29_7Fin.Psi e q (y : ℂ)) ∧ ∀ M ∈ 𝓝 s, e.η s ∉ closure (e.η '' (Iic q \ M))

/-- **Piece M: a landing in a window at a bank is a trial with gap zero.** -/
def BankTrial : Prop :=
  ∀ {k θ : ℝ}, flowing k → ∀ {d : Side} {U : Window} {z z' : ℂ} {γ γ' g : Ray} {e : PlaneRay} {q : ℝ},
    Reads U z γ e q → N29_7Fin.Fine e → N28_2Fin.Fine (around U z') γ' → N28_2Fin.Fine (around hWin Complex.I) g →
    ∀ {y₀ a : ℝ}, 0 < a → a ≤ 1 → (∀ x ∈ Ioo (-(2 * a)) (2 * a), y₀ + x ∈ Bk d e q) →
    ∀ {N : Set ℝ}, (∀ y ∈ Bk d e q \ N, Iso e q y) →
    ∀ {O : Set ℂ}, IsOpen O → closure O ⊆ points U → (∀ w ∈ hdk (2 * a), ph e q y₀ w + z ∈ O) →
    Lands k d {x | y₀ + a * x ∉ N} g →
    Sees k U z' θ (hCap 2) (fun u => ph e q y₀ (a * u) + z) (fun u => Ar e q y₀ (a * u) (a * u)) g γ' →
    (Passage.ray U z γ k θ).trial (Passage.ray U z' γ' k θ) k d q O

/-- **Piece N7: almost every bank point is an isolated visit.** -/
def IsoNull : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, ∀ d : Side, volume {y ∈ Bk d e 0 | ¬ Iso e 0 y} = 0

end IGBlueprint.Lib.N31_1Fin
