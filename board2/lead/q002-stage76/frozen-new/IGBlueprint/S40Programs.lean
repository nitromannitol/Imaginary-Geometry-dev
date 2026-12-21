import IGBlueprint.PlaneSwitches
import IGBlueprint.S25Germ

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A stopping dictionary acts on the current held angle. Its
indices are countable and available again after every finite list. -/
abbrev PlaneDictionary := ℝ → ℕ → PlaneStop

namespace PlaneDictionary

def offers (D : PlaneDictionary) (A : Set ℝ) (u : StrictPlan) :=
  u.first ∈ A ∧ ∀ i : Fin u.changes.length,
    let θ := ((u.changes.take i.val).getLast?.map Prod.snd).getD u.first
    (u.changes.get i).2 ∈ A ∧ ∃ n, (u.changes.get i).1 = D θ n

def dense (D : PlaneDictionary) (p : Seed) (A : Set ℝ) :=
  (∀ θ ∈ A, ∀ n, (D θ n).valid) ∧
  ∀ᵐ h ∂wpField p.r, ∀ u, D.offers A u →
    let c := u.run p h.rep
    c.done = false → ∀ a b : ℝ, a < b → (∀ i ∈ c.stages, i.2 ≤ a) →
      ∃ n, ∃ t ∈ Ioo a b, D c.angle n c.stages c.e = some t

def rational (q : ℕ → ℚ) : PlaneDictionary := fun _ n r _ =>
  if ∀ i ∈ r, i.2 < (q n : ℝ) then some (q n) else none

end PlaneDictionary

def StrictPlan.localGraph (u : StrictPlan) (p : Seed) :=
  let H := wpField p.r
  let c := fun h : WPField p.r => u.run p h.rep
  AEMeasurable (HeldRay.e ∘ c) H ∧
    ∀ V O, exitWindow V ⊤ → exitWindow O ⊤ → insideCompactly V O →
      Recovers H (fun h => h.part O) (fun h => (c h).atExit V)

def strictGerm (p : Seed) (C : Set StrictPlan) :=
  let H := wpField p.r
  ∀ (n m : ℕ) (v : Fin n → StrictPlan), (∀ i, v i ∈ C) →
    let γ := fun (h : WPField p.r) i => ((v i).run p h.rep).e.sequence
    ∀ s : WPField p.r → Schedule n m, Schedule.adapted ⊤ (fun _ => 0) H γ s .all →
      ∀ d, SurveyKernel (.plane p.r) H ModField.rep (fun _ => 0) γ s d

/-- 40.2. Validation of the construction before the two walls are
given. At every compact observation the integer is grounded locally.
A later survey can compare integer labels between different words. -/
theorem n40_2 (K : ℝ) (p : Seed) (C : Set StrictPlan) (hp : p.sector K)
    (hc : C.Countable) (hv : ∀ u ∈ C, u.valid) :
    (∀ u ∈ C, u.localGraph p) ∧ strictGerm p C ∧
    (∀ᵐ h ∂wpField p.r, ∀ u ∈ C,
      (originRay p u.first h.rep).aligned p (shift h.rep (u.first*p.σ)) ∧
      (u.run p h.rep).proper p u.first) ∧
    ∀ q : ℕ → ℚ, Function.Surjective q → ∀ A ⊆ strictAngles,
      (PlaneDictionary.rational q).dense p A := by
  sorry

def lowerWall (p : Seed) (h : PlaneField) := originRay p (π/2) h
def upperWall (p : Seed) (h : PlaneField) := originRay p (3*π/2) h
def lowLine (p : Seed) (h : PlaneField) := sheets p (π/2) (lowerWall p h).sequence 0
def highLine (p : Seed) (h : PlaneField) := sheets p (3*π/2) (upperWall p h).sequence 0

/-- 40.3. These are the actual lifts in the same section.
There is no restriction on the contact set of a switching test. -/
theorem n40_3 (K : ℝ) (p : Seed) (C : Set StrictPlan) (hp : p.sector K)
    (hc : C.Countable) (hv : ∀ u ∈ C, u.valid) :
    ∀ᵐ h ∂wpField p.r, ∀ u ∈ C,
      (lowLine p h.rep).between (u.line p h.rep) (highLine p h.rep) := by
  sorry

end IGBlueprint
