import IGBlueprint.S40ProgramsData
import IGBlueprint.Lib.RepDisk

/-!
# Node 40.2 with one joint choice of the radial paths: the definitions

The frozen `HeldRay.change` (`PlaneSwitches.lean`) reads `diskVersion` at a circle word which comes
from the field. Here `diskVersion` is replaced by `RepDisk.diskVersion'`, one jointly measurable
choice. Every definition that contains `HeldRay.change` is copied with a prime. The text of each copy is
the frozen text, with the primed names in place of the old ones. `HeldRay.start`, `HeldRay.atExit` and
`HeldRay.proper` do not contain the choice and are used as they are.

`Corrected40_2` is the statement of node 40.2 with these copies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_2Cor

open IGBlueprint.Lib.RepDisk

/-- Copy of `HeldRay.change` (`PlaneSwitches.lean`), with `diskVersion'` for `diskVersion`. -/
def change' (c : HeldRay) (p : Seed) (h : PlaneField) (s θ : ℝ) : HeldRay :=
  let e := c.e
  let a := (c.marks s).turn ((θ-c.angle)*p.σ/lam p.q)
  let b := e.inDisk p s (shift h (θ*p.σ))
  let d := diskVersion' p.q p.b p.C a b
  let u := fun t : ℝ => (t-s).toNNReal
  let j := c.stages.length+1
  let W := fun t => if t < s then e.U t else -d.W (u t)
  let X := fun t => if t < s then e.X t else d.W (u t) - d.V j (u t)
  let y := fun t => if t < s then e.η t else value (e.inv s (pt (d.tip (u t))))
  ⟨⟨W,X,y⟩, c.stages ++ [(c.angle,s)],
    fun t => if t < s then c.marks t else d.atCut a (u t),θ,false⟩

/-- Copy of `HeldRay.step` (`PlaneSwitches.lean`). -/
def step' (p : Seed) (h : PlaneField) (c : HeldRay) (j : PlaneStop × ℝ) :=
  if c.done then c else
    match j.1 c.stages c.e with
    | none => {c with done := true}
    | some s => change' c p h s j.2

/-- Copy of `StrictPlan.run` (`PlaneSwitches.lean`). -/
def run' (u : StrictPlan) (p : Seed) (h : PlaneField) :=
  u.changes.foldl (step' p h) (HeldRay.start p h u.first)

/-- Copy of `PlaneDictionary.dense` (`S40Programs.lean`). -/
def dense' (D : PlaneDictionary) (p : Seed) (A : Set ℝ) :=
  (∀ θ ∈ A, ∀ n, (D θ n).valid) ∧
  ∀ᵐ h ∂wpField p.r, ∀ u, D.offers A u →
    let c := run' u p h.rep
    c.done = false → ∀ a b : ℝ, a < b → (∀ i ∈ c.stages, i.2 ≤ a) →
      ∃ n, ∃ t ∈ Ioo a b, D c.angle n c.stages c.e = some t

/-- Copy of `StrictPlan.localGraph` (`S40Programs.lean`). -/
def localGraph' (u : StrictPlan) (p : Seed) :=
  let H := wpField p.r
  let c := fun h : WPField p.r => run' u p h.rep
  AEMeasurable (HeldRay.e ∘ c) H ∧
    ∀ V O, exitWindow V ⊤ → exitWindow O ⊤ → insideCompactly V O →
      Recovers H (fun h => h.part O) (fun h => (c h).atExit V)

/-- Copy of `strictGerm` (`S40Programs.lean`). -/
def strictGerm' (p : Seed) (C : Set StrictPlan) :=
  let H := wpField p.r
  ∀ (n m : ℕ) (v : Fin n → StrictPlan), (∀ i, v i ∈ C) →
    let γ := fun (h : WPField p.r) i => (run' (v i) p h.rep).e.sequence
    ∀ s : WPField p.r → Schedule n m, Schedule.adapted ⊤ (fun _ => 0) H γ s .all →
      ∀ d, SurveyKernel (.plane p.r) H ModField.rep (fun _ => 0) γ s d

/-- The statement of node 40.2 (`n40_2`, `S40Programs.lean`) with the joint choice of paths. -/
def Corrected40_2 : Prop :=
  ∀ (K : ℝ) (p : Seed) (C : Set StrictPlan), p.sector K → C.Countable → (∀ u ∈ C, u.valid) →
    (∀ u ∈ C, localGraph' u p) ∧ strictGerm' p C ∧
    (∀ᵐ h ∂wpField p.r, ∀ u ∈ C,
      (originRay p u.first h.rep).aligned p (shift h.rep (u.first*p.σ)) ∧
      (run' u p h.rep).proper p u.first) ∧
    ∀ q : ℕ → ℚ, Function.Surjective q → ∀ A ⊆ strictAngles,
      dense' (PlaneDictionary.rational q) p A

end IGBlueprint.Lib.N40_2Cor
