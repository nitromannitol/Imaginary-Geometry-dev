import IGBlueprint.S54Source
import IGBlueprint.S53Dual

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Spectra. An exact level set counts visits of a physical
point by the directed curve in its own clock. Use complex
coordinates off the ends for Hausdorff dimension. -/

def Curve.exactLevel (c : Curve) (A : Set ℂ) (j : ℕ) :=
  {z ∈ A | c.visits (pt z) = j}

def bankJ (K ρ : ℝ) := ⌈K/(2*(ρ+2))⌉₊
def intrinsicMax (K : ℝ) : ℕ := if K < 8 then 2 else 3
def counterMax (K ρ : ℝ) := max (bankJ K ρ) (intrinsicMax K)
def bankDimension (K ρ : ℝ) (j : ℕ) :=
  ((K+4)^2-(2*j*(ρ+2)-2*ρ)^2)/(8*K)

def counterSource (K ρ μ : ℝ) : Seed :=
  ⟨dual K,(ρ+2)*lam K/lam (dual K)-2,-μ*Real.sqrt K⟩

def bankUnion (p : Seed) (d : Walls) :=
  let b := wallLines p d
  Complex.exp '' (range b.1.pos ∪ range b.2.pos)

def bankLevels (K ρ : ℝ) (p : Seed) (h : PlaneField) :=
  let J := bankJ K ρ
  let X := (conicalPath K p h).map expPacked
  let A := bankUnion p (sectorWalls p h)
  let E := X.exactLevel A
  (∀ j : ℕ, 2 ≤ j → j ≤ J →
    let δ := ((j : ℝ)-1)*p.r - period p.q/2
    (E j).Nonempty ∧ dimH (E j) = ENNReal.ofReal (bankDimension K ρ j) ∧
      contactDimension p.q δ = bankDimension K ρ j) ∧
    (J = 1 → (E 2).Nonempty ∧ (E 2).Countable) ∧
    ∀ z ∈ A, X.visits (pt z) ≤ (↑(max J 2) : ℕ∞)

def counterSpectrum (K ρ μ : ℝ) :=
  let p := counterSource K ρ μ
  let m := counterMax K ρ
  let J := bankJ K ρ
  p.sector K ∧ (p.exteriorSeed K).ρ = ρ ∧ (p.exteriorSeed K).μ = μ ∧
  J = ⌈(2*lam K+period p.q/2)/p.r⌉₊ ∧
  (∀ᵐ x ∂wpField p.r, bankLevels K ρ p x.rep) ∧
  (∀ᵐ a ∂wpLaw K ρ μ, planeMultiplicity a m) ∧
    ∀ w, ∀ v ∈ Icc (0 : ℝ) fullTurn,
      ∀ᵐ r ∂OneRadial K ρ (-μ) w v, diskMultiplicity r m

/-- 55.1. The period inequality is strict here. A threshold
which happens to be integral is counted by the same ceiling. -/
theorem n55_1 (K ρ μ : ℝ) (hK : 4 < K) (hr : crit K < ρ) :
    counterSpectrum K ρ μ := by
  sorry

end IGBlueprint
