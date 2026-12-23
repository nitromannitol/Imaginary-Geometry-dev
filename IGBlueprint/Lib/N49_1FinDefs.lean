import IGBlueprint.S49SeparatedData
import IGBlueprint.Lib.N36_2FinDefs

/-!
# Node 49.1: definitions and steps

The proof compares the order of almost every pair of points of the surviving domain. `Rule K v w g` (36.2): the branch to `v` separates `w`
while the closing mark is apart from the tip. The branch to `v` after the cut is the branch of the field of the cut (`MarkovStep`), for each
target `v` in the surviving domain (`MoveStep`), so the rule is the same before and after the cut (`ShiftStep`).

The steps, each a `def … : Prop`.
* `SortStep`: the graph of 36.2 and its order rule. `FineStep`: one path of the branch.
* `MarkovStep`: law of the field of the cut, and the branch after the cut. `MoveStep`: change of the target. `ScaleStep`: change of the scale.
* Deterministic: `ShiftStep`, `ChartStep`, `BlockStep`, `DomStep`. Measurability: `RuleMeas`, `MapMeas`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

export IGBlueprint.OneCut (resolves)
export IGBlueprint (remainingPlain)

export IGBlueprint (radialTarget interiorTarget)
export IGBlueprint (plainFill FillingGraph targetBranch)
export IGBlueprint.Lib.N36_2Fin (J HA Sorted Shape Rule Prior)

/-! ### The statement -/

/-- **49.1**. -/
def Stm49_1 : Prop := ∀ (K : ℝ) (u : ℂ) (T : HField → ℝ≥0), narrow K → u ∈ H →
    radialStop (Word.bare.field K) (radialTarget K .bare u) 1 T →
    remainingPlain K .bare u 1 T (plainFill K)

/-! ### The objects -/

/-- The branch to `u`. -/
abbrev RT (K : ℝ) (u : ℂ) (g : HField) : Radial := radialTarget K .bare u g

/-- The cut of the branch to `u` at the time `t`. -/
def ct (K : ℝ) (u : ℂ) (g : HField) (t : ℝ≥0) : OneCut := ⟨u, RT K u g, 1, t⟩

/-- The gap of the closing mark. -/
def gp (r : Radial) : Angle := fun t => r.V 1 t - r.W t

/-- One path of the branch to `v`. -/
structure Fine (v : ℂ) (r : Radial) : Prop where
  life : r.life = ⊤
  valid : r.valid
  cW : Continuous r.W
  cV : ∀ i, Continuous (r.V i)
  start : r.W 0 = 2 * v.arg
  gap : ∀ t, gp r t ∈ Icc 0 (2*π)
  free : ∀ t, noCollisionTime (gp r) t
  mark : ∀ t, r.V 1 t = 2*π + cotInt (gp r) t

/-- The branches with continuous driver and marks. -/
def Cts (r : Radial) : Prop := Continuous r.W ∧ ∀ i, Continuous (r.V i)

/-- `r'` is the path `r` after the time `T`, turned such that the closing mark starts at `2π`. -/
def Res (r r' : Radial) (T : ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, r'.W t = r.W (T+t) + (2*π - r.V 1 T) ∧ r'.V 1 t = r.V 1 (T+t) + (2*π - r.V 1 T)

/-- The cut `b` has the domain, the marks and the field of the cut `a`, in another scale. -/
def Same (K : ℝ) (g : HField) (a b : OneCut) : Prop := b.separated ∧ b.U = a.U ∧ ∃ s : ℝ, 0 < s ∧
  (∀ z ∈ H, b.f (pt z) = a.f (pt (s*z))) ∧ b.field K g = scaleField s (a.field K g)

/-! ### Steps -/

/-- **The graph of 36.2 and its order rule.** -/
def SortStep : Prop := ∀ K, narrow K → FillingGraph K .bare (plainFill K) ∧
  ∀ᵐ g ∂J K, Sorted K (plainFill K g) g ∧ N36_2Fin.Sparse (plainFill K g)

def FineStep : Prop := ∀ K, narrow K → ∀ v ∈ H, ∀ᵐ g ∂J K, Fine v (RT K v g)

/-- **The strong Markov property** of the branch with its field, in the half-plane of the cut. -/
def MarkovStep : Prop := ∀ K, narrow K → ∀ v ∈ H, ∀ T, radialStop (J K) (RT K v) 1 T →
  let P := (J K).restrict {g | (ct K v g (T g)).separated}
  Given P (fun g => (T g, oneMark (RT K v g) 1 (T g))) (fun g => (ct K v g (T g)).field K g) (fun _ => J K) ∧
    ∀ᵐ g ∂P, let r' := RT K (ct K v g (T g)).v ((ct K v g (T g)).field K g)
      Cts r' ∧ Res (RT K v g) r' (T g)

/-- **Change of the target**: a stop of the branch to `u` is a stop of the branch to `v` as long as `v` is not separated. -/
def MoveStep : Prop := ∀ K, narrow K → ∀ u ∈ H, ∀ v ∈ H, ∀ T, radialStop (J K) (RT K u) 1 T →
  ∃ S : ℕ → HField → ℝ≥0, (∀ n, radialStop (J K) (RT K v) 1 (S n)) ∧
    ∀ᵐ g ∂J K, (ct K u g (T g)).separated → pt v ∈ (ct K u g (T g)).U → ∃ n, Same K g (ct K u g (T g)) (ct K v g (S n g))

/-- **Change of the scale.** -/
def ScaleStep : Prop := ∀ K, narrow K → ∀ v ∈ H, ∀ s : ℝ, 0 < s → ∀ g, RT K v (scaleField s g) = RT K (s*v) g

/-- **The order rule after a cut.** -/
def ShiftStep : Prop := ∀ (K : ℝ) (v : ℂ) (g g' : HField) (T : ℝ≥0), v ∈ H → let c := ct K v g T
  Fine v (RT K v g) → c.separated → Res (RT K v g) (RT K c.v g') T →
    ∀ w' ∈ H, ∀ w, c.f (pt w') = pt w → (Rule K v w g ↔ Rule K c.v w' g')

/-- **The chart of a cut.** -/
def ChartStep : Prop := ∀ (v : ℂ) (r : Radial) (T : ℝ≥0), v ∈ H → Fine v r → let c : OneCut := ⟨v, r, 1, T⟩
  c.separated → c.v ∈ H ∧ c.F (pt 0) = cpt c.W ∧ c.F pole = cpt c.V ∧ Lift H (localCoord c.F) c.α ∧ Extended c.f half c.U ∧
    c.f (pt c.v) = pt c.u ∧ c.U ⊆ half

/-- **The surviving domain is filled in one block.** -/
def DomStep : Prop := ∀ K, narrow K → FillingGraph K .bare (plainFill K) → ∀ u ∈ H, ∀ᵐ g ∂J K, ∀ t : ℝ≥0,
  (plainFill K g).singleBlock (ct K u g t).U

/-- **A block is determined by the order of almost every pair of points.** -/
def BlockStep : Prop := ∀ (A B : Curve) (f : SphereMap) (U : Region), Shape A → N36_2Fin.Sparse A → Shape B → N36_2Fin.Sparse B →
  Extended f half U → U ⊆ half → A.singleBlock U →
  (∀ᵐ p ∂HA.prod HA, Prior A (localCoord f p.2) (localCoord f p.1) ↔ Prior B p.2 p.1) → A.inBlock U = B.map f

/-- **The order rule is measurable.** -/
def RuleMeas : Prop := ∀ K, narrow K →
  MeasurableSet {p : ℂ × HField | p.1 ∈ H ∧ Cts (RT K p.1 p.2)} ∧
  MeasurableSet {p : (ℂ × ℂ) × HField | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ Cts (RT K p.1.1 p.2) ∧ Rule K p.1.1 p.1.2 p.2}

/-- **The chart of the cut is measurable.** -/
def MapMeas : Prop := ∀ K, narrow K → ∀ u ∈ H, ∀ T : HField → ℝ≥0, AEMeasurable T (J K) →
  NullMeasurableSet {g | (ct K u g (T g)).separated} (J K) ∧ ∃ φ : ℂ × HField → ℂ, Measurable φ ∧ ∀ᵐ g ∂J K, (ct K u g (T g)).separated →
    ∀ z ∈ H, φ (z, g) = localCoord (ct K u g (T g)).f z

end IGBlueprint.Lib.N49_1Fin
