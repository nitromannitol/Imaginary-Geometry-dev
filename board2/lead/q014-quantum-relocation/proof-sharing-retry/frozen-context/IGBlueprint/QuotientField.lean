import IGBlueprint.DiskMean

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! One quotient of the ambient distribution, even when its open
domain has many components. Period zero denotes the absolute case. -/

variable {U V : Window} {r : ℝ}

def fieldCongr (r : ℝ) (h k : Fld U) := ∃ j : ℤ, k = shift h (j*r)
def ModField (U : Window) (r : ℝ) := Quot (fieldCongr (U := U) r)
def reduceField (r : ℝ) : Fld U → ModField U r := Quot.mk (fieldCongr r)

abbrev WPField (r : ℝ) := ModField ⊤ r
abbrev RField (r : ℝ) := ModField dWin r

def mass (φ : Test U) := ∫ z, φ z
def unitTest (U : Window) : Test U := Classical.epsilon fun φ => mass φ = 1
def resonant (r : ℝ) (φ : Test U) := ∃ n : ℤ, r * mass φ = 2*π*n

namespace ModField
instance : MeasurableSpace (ModField U r) :=
  MeasurableSpace.map (reduceField r) inferInstance
instance : Inhabited (ModField U r) := ⟨reduceField r 0⟩

def rep (h : ModField U r) : Fld U :=
  Classical.epsilon fun g => reduceField r g = h ∧
    (r ≠ 0 → g (unitTest U) ∈ Ico 0 |r|)

def character (h : ModField U r) (φ : Test U) := cis (h.rep φ)

def plus (h : ModField U r) (g : Fld U) := reduceField r (h.rep + g)
def minus (h : ModField U r) := reduceField r (-h.rep)
def raise (h : ModField U r) (c : ℝ) := reduceField r (shift h.rep c)
def part (h : ModField U r) (V : Window) := reduceField r (restrictField V h.rep)
def inChart (h : ModField U r) (V : Window) (f : ℂ → ℂ) (g : ℂ → ℝ) :=
  reduceField r (pullAdd V f g h.rep)

end ModField

def planeCov (φ ψ : PlaneTest) :=
  ∫ z, ∫ w, -Real.log ‖z-w‖ * φ z * ψ w

/-- Whole-plane free field with uniform constant modulo r. Nonzero
allowed masses vanish by phase integration. Real linear combinations
of tests are allowed whenever their combined mass is resonant. -/
def IsWPField (P : Measure (WPField r)) :=
  IsProbabilityMeasure P ∧ ∀ φ : PlaneTest, resonant r φ →
    (∫ h, h.character φ ∂P) = if mass φ = 0 then charGaussian 0 (planeCov φ φ) else 0

def wpField (r : ℝ) : Measure (WPField r) := Classical.epsilon IsWPField

/-- M is any one lift of the conditional mean chosen from the observed
history. Only its reduction enters the conditional law. -/
def ModGreenGiven {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (G : MeasurableSpace Ω) (h : Ω → ModField U r)
    (M : Ω → Fld U) (A : Ω → Set ℂ) :=
  letI := mΩ
  AEMeasurable M P ∧ (∀ B, MeasurableSet B → Known P G (M ⁻¹' B)) ∧
    ∀ φ : Test U, resonant r φ →
      condExp G P (fun ω => (h ω).character φ) =ᵐ[P]
        fun ω => charGaussian (M ω φ) (greenCov (A ω) φ φ)

end IGBlueprint
