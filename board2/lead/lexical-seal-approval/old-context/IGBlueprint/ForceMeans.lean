import IGBlueprint.S29Support
import IGBlueprint.Boundary

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace HalfPath

def survives (a : HalfPath) (φ : HTest) (t : ℝ≥0) :=
  tsupport φ ⊆ a.exterior t

def lifetime (a : HalfPath) (φ ψ : HTest) : WithTop ℝ≥0 :=
  ⨅ (t : ℝ≥0) (_ : ¬(a.survives φ t ∧ a.survives ψ t)), (t : WithTop ℝ≥0)

def weightedArgs (a : HalfPath) (w : Word) (s : Side) (t : ℝ≥0) (z : ℂ) :=
  let l := w.atSide s
  ∑ i : Fin l.length, (l.get i).2 * (z - a.mark s (l.get i).1 t).arg

/-- e is the extra mass on the right, and -e is added on the left. -/
def forceMean (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0)
    (W e : ℝ) (z : ℂ) :=
  let y := a.g t z
  let A := a.weightedArgs w .left t y + a.weightedArgs w .right t y
  let B := e*((y-a.edge .right t).arg - (y-a.edge .left t).arg)
  b - (Real.sqrt q)⁻¹ * (2*(y-W).arg + A + B) - chi q * a.argDeriv t z

def formula (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0)
    (W e : ℝ) (m : HTest → ℝ) :=
  W ∈ Icc (a.edge .left t) (a.edge .right t) ∧
  ∀ φ, a.survives φ t → m φ = ∫ z, a.forceMean q w b t W e z * φ z

def lastAt (a : HalfPath) (u t : ℝ≥0) :=
  a.cap t = u ∧ ∀ v, t < v → u < a.cap v

end HalfPath

abbrev ChordMeans (Ω : Type) := Ω → ℝ≥0 → HTest → ℝ

variable {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : Ω → HalfPath) (h : Ω → HField) (M : ChordMeans Ω)

def IsMeanProcess :=
  ∀ (t : ℝ≥0) (φ : HTest), ∀ᵐ x ∂P, (X x).survives φ t →
    M x t φ = condExp (F t) P (fun y => h y φ) x

def ExteriorCovariance :=
  ∀ (t : ℝ≥0) (φ ψ : HTest), ∀ᵐ x ∂P, (X x).survives φ t → (X x).survives ψ t →
    condExp (F t) P (fun y => h y φ * h y ψ) x =
      M x t φ * M x t ψ + greenCov ((X x).exterior t) φ ψ

/-- Product minus the proposed bracket, equivalently product plus
remaining Green covariance, must be a continuous local martingale. -/
def GreenBrackets :=
  (∀ φ, InteractingSLE.IsContLocalMartingaleBefore F P (fun x => (X x).lifetime φ φ)
    (fun t x => M x t φ)) ∧
  ∀ φ ψ, InteractingSLE.IsContLocalMartingaleBefore F P (fun x => (X x).lifetime φ ψ)
    (fun t x => M x t φ * M x t ψ + greenCov ((X x).exterior t) φ ψ)

def RightEndDriver (S : Ω → Set ℝ≥0) (W : Ω → ℝ≥0 → ℝ) :=
  ∃ Y : Ω → ℝ≥0 → ℝ,
    (∀ᵐ x ∂P, (X x).capContinuous (Y x) ∧ EqOn (Y x) (W x) (S x)) ∧
    ∀ u t : ℝ≥0, ∀ B, MeasurableSet B →
      Known P (F t) {x | ∃ s ≤ t, (X x).lastAt u s ∧ Y x s ∈ B}

def AllowedShifts (w : Word) (S : Ω → Set ℝ≥0) (W : Ω → ℝ≥0 → ℝ)
    (n : Ω → ℝ≥0 → ℤ) (p : ℝ) :=
  (p = 0 ∧ ∀ᵐ x ∂P, ∀ t ∈ S x, n x t = 0) ∨
  (0 < p ∧ (∀ s, 2+w.cum s 0 ∈ Ioc 0 (p/2)) ∧ RightEndDriver P F X S W)

end IGBlueprint
