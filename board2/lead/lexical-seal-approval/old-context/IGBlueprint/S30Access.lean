import IGBlueprint.S29Lifts
import IGBlueprint.S25Germ

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Finite records, with a common source type. The conical
alternative allows one or two directions at the singularity. -/

structure Survey (n : ℕ) where
  b : Background
  p : Seed
  z : Fin n → ℂ
  θ : Fin n → ℝ

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

namespace Survey

def ordinary (d : Survey n) := d.p = Seed.flow d.p.q 0 0

def conical (d : Survey n) :=
  (∀ i, d.z i = 0) ∧
  ∃ a b, 0 ≤ a ∧ a < b ∧ b < d.p.r/d.p.σ ∧ range d.θ ⊆ {a,b}

def samples (d : Survey n) (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray) :=
  d.p.good ∧ d.p.q < 4 ∧ (d.ordinary ∨ d.conical) ∧ RayFamily d.b d.p P d.z d.θ h γ

def cutsFit (d : Survey n) (γ : Fin n → Ray) (s : Schedule n m) :=
  ∀ j, let i := (s j).label
    (s j).atCut.valid (around d.b.U (d.z i)) (γ i)

def arc (d : Survey n) (γ : Fin n → Ray) (r : Request n) :=
  match r.atCut with
  | .cut t => Ray.front d.b.U (d.z r.label) (γ r.label) t
  | .seed => Curve.const (pt (d.z r.label))
  | .full => Ray.limitPath d.b.U (d.z r.label) (γ r.label)

end Survey

def smoothBoundary (V : Window) :=
  ∃ (l : ℕ) (g : Fin l → ℝ → ℂ),
    frontier (points V) = ⋃ i, range (g i) ∧
    (∀ i j, i ≠ j → Disjoint (range (g i)) (range (g j))) ∧
    ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i) ∧ Function.Periodic (g i) fullTurn ∧
      (∀ t, deriv (g i) t ≠ 0) ∧ InjOn (g i) (Ico 0 fullTurn)

def circularDomain (O : Set ℂ) :=
  ∃ (l : ℕ) (a : Fin l → ℂ) (r : Fin l → ℝ),
    let K := fun i => Metric.closedBall (a i) (r i)
    (∀ i, 0 < r i ∧ K i ⊆ D) ∧
    (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧ O = D \ ⋃ i, K i

def oneSidedAccess (c : Curve) (A O : Set ℂ) (f : ℂ → ℂ) (x : ℂ) :=
  ∃ (F : ℂ ≃ₜ ℂ) (s t : ℝ), 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
    (c.part s t).Simple ∧ F 0 = f x ∧
    F '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' (c.part s t).openTrace ∧
    F '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in 𝓝[O] x, f z ∈ F '' (H ∩ D)

def finiteExceptions (c : Fin m → Curve) (V : Window) (A : Set ℂ) :=
  ∃ (O : Set ℂ) (F : SphereMap), circularDomain O ∧ Extended F (pt '' O) (pt '' A) ∧
    let f := localCoord F
    {x ∈ frontier O | f x ∉ frontier (points V) ∧
      ¬∃ i, oneSidedAccess (c i) A O f x}.Finite

/-- 30.1. Exceptions are counted in the prime-end chart, one
component at a time. Hidden-side contacts may occur in the collar. -/
theorem n30_1 (d : Survey n) (P : Measure Ω) (h : Ω → Fld d.b.U)
    (γ : Ω → Fin n → Ray) (hf : d.samples P h γ) :
    ∀ᵐ x ∂P, ∀ (l : ℕ) (s : Schedule n l), d.cutsFit (γ x) s →
      (∀ j, ∃ t, (s j).atCut = .cut t) →
      let K := Schedule.union d.b.U d.z (γ x) s
      ∀ V, insideCompactly V d.b.U → smoothBoundary V → K ⊆ points V →
      ∀ A, IsComp (points V \ K) A → finiteExceptions (d.arc (γ x) ∘ s) V A := by
  sorry

end IGBlueprint
