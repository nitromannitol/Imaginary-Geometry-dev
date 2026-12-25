import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Chordal

/-! Copies from `IGBlueprint/Fields.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev Window := TopologicalSpace.Opens ℂ
abbrev Fld := LQGMetric.DistOn
abbrev Test := LQGMetric.TestOn
abbrev hWin := InteractingSLE.upperHalfPlaneOpens
abbrev HField := Fld hWin

abbrev PlaneField := Fld ⊤
abbrev PlaneTest := Test ⊤

def win (U : Set ℂ) : Window := ⟨interior U, isOpen_interior⟩
def dWin : Window := win D
def points (U : Window) : Set ℂ := U
def onSphere (U : Window) : Region := pt '' points U

variable {U V : Window} {Ω : Type} [mΩ : MeasurableSpace Ω]

def asTest (U : Window) (g : ℂ → ℝ) : Test U :=
  Classical.epsilon fun φ => ∀ z, φ z = g z

def restrictField (V : Window) (h : Fld U) : Fld V :=
  Classical.epsilon fun k => ∀ φ : Test V, k φ = h (asTest U φ)

/-- Distribution of a locally integrable function on U. -/
def regular (U : Window) (g : ℂ → ℝ) : Fld U :=
  Classical.epsilon fun h => ∀ φ : Test U, h φ = ∫ z, g z * φ z

def shift (h : Fld U) (c : ℝ) : Fld U := h + regular U (fun _ => c)

def smooth (f : ℂ → ℝ) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

def Harmonic (U : Set ℂ) (u : ℂ → ℝ) := InnerProductSpace.HarmonicOnNhd u U

def Represents (h : Fld U) (A : Set ℂ) (g : ℂ → ℝ) : Prop :=
  ∀ φ : Test U, tsupport φ ⊆ A → h φ = ∫ z, g z * φ z

def HarmonicDist (h : Fld U) (A : Set ℂ) : Prop :=
  ∃ g, Harmonic A g ∧ Represents h A g

/-- Pull h on U back through f from V to U and add g on V.
The test ψ on U is the area-Jacobian transform of φ. -/
def PullAdd (f : ℂ → ℂ) (g : ℂ → ℝ) (h : Fld U) (k : Fld V) : Prop :=
  ∀ φ : Test V, ∃ ψ : Test U, tsupport ψ ⊆ f '' points V ∧
    (∀ z ∈ points V, ψ (f z) * ‖deriv f z‖^2 = φ z) ∧
    k φ = h ψ + ∫ z, g z * φ z

def pullAdd (V : Window) (f : ℂ → ℂ) (g : ℂ → ℝ) (h : Fld U) : Fld V :=
  Classical.epsilon (PullAdd f g h)

/-- Inverse chart convention. A real lift a of arg f' is supplied. -/
def coordField (V : Window) (f : ℂ → ℂ) (a : ℂ → ℝ) (σ : ℝ) (h : Fld U) : Fld V :=
  pullAdd V f (fun z => -σ*a z) h

def GFF (P : Measure Ω) (h : Ω → Fld U) (m : ℂ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Measurable h ∧
  LQGMetric.IsZBGFFProcess U (fun φ ω => h ω φ - ∫ z, m z * φ z) P

def gffLaw (U : Window) (m : ℂ → ℝ) : Measure (Fld U) :=
  Classical.epsilon fun P => GFF P id m

def Word.mean (w : Word) (q : ℝ) : ℂ → ℝ :=
  Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (w.heights q) w.marks)

def Word.field (w : Word) (q : ℝ) := gffLaw hWin (w.mean q)

abbrev greenCov := QuantumZipper.zeroGFFTestCov
abbrev energy := QuantumZipper.dirichletEnergyOn

def dirPair (U : Set ℂ) (f g : ℂ → ℝ) : ℝ :=
  (energy U (f + g) - energy U f - energy U g) / 2

def d2 (f : ℂ → ℝ) (v z : ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ f w v) z v

def negLap (f : ℂ → ℝ) (z : ℂ) : ℝ := -(d2 f 1 z + d2 f Complex.I z) / (2*π)

def charGaussian (m v : ℝ) := Complex.exp (Complex.I * (m : ℂ) - (v : ℂ)/2)

/-- This includes tests whose support meets the observed set. -/
def GreenGiven (P : Measure Ω) (G : MeasurableSpace Ω) (h M : Ω → Fld U)
    (A : Ω → Set ℂ) : Prop :=
  letI := mΩ
  AEMeasurable M P ∧ (∀ B : Set (Fld U), MeasurableSet B → Known P G (M ⁻¹' B)) ∧
  ∀ φ : Test U, condExp G P (fun ω => cis (h ω φ)) =ᵐ[P]
    fun ω => charGaussian (M ω φ) (greenCov (A ω) φ φ)

end IGBlueprint

end

end
