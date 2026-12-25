import MoT.SrfLaws

/-!
# The curves which cut the wedge and the cone (text §13.1 and Theorems 15.4, 16.2)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

def oneCurve (μ : Measure Curve) : Measure (Fin 1 → Curve) := μ.map fun c _ => c

/-- The wedge of weight `W₁ + W₂`, in each bead an independent `SLE_k(W₁-2; W₂-2)` from the opening to
the closing point, "with forces immediately on the left and right of the opening" (DMS 1.2). -/
def cutWedge (γ W₁ W₂ : ℝ) : Measure (RawChain (Dec hWin 1)) :=
  rawDecorated γ (W₁ + W₂) (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))

/-- The cone of weight `W` with an independent whole-plane `SLE_k(W-2)` from `0` to `∞` (DMS 1.5). -/
def coneSlit (γ W : ℝ) : Measure (Dec ⊤ 1) :=
  (coneField γ W).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0))

/-- Text §13.1: the Dirichlet field "with heights `0, (T-2)λ` on the negative and positive rays". -/
def fanData (γ T : ℝ) : Steps := ⟨fun x => if x < 0 then 0 else (T - 2) * lam (γ ^ 2), {0}⟩

/-- Text §13.1: "a position `0 < x < T` means angle `(1-x) λ/χ`". The curve `j` lies at the position
`w 0 + … + w j`. All curves are flow lines from `0` of one field: DMS after 1.4, "`n` SLE processes
coupled together as flow lines with varying angles of a GFF which is independent of `W`". -/
def fanLaw (γ : ℝ) {n : ℕ} (w : Fin (n + 1) → ℝ) : Measure (Fin n → Curve) :=
  (fanData γ (∑ i, w i)).law.map fun h j =>
    (fanData γ (∑ i, w i)).line (γ ^ 2) 0
      ((1 - ∑ i ∈ Finset.Iic j.castSucc, w i) * lam (γ ^ 2) / chi (γ ^ 2)) h

/-- Sector `0` (left of the curve) and sector `1` (right of it). -/
def sideOf : Side → Fin 2
  | .left => 0
  | .right => 1

end MoT
