import IGBlueprint.Chordal

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Distributions, Gaussian characters and the field projection test.
All fields use the topological test spaces and cylinder sigma fields of LQGMetric.
A varying open set is observed by hitting its complement. -/

abbrev Window := TopologicalSpace.Opens ℂ
abbrev Fld := LQGMetric.DistOn
abbrev Test := LQGMetric.TestOn
abbrev hWin := InteractingSLE.upperHalfPlaneOpens
abbrev HField := Fld hWin
abbrev HTest := Test hWin
abbrev PlaneField := Fld ⊤
abbrev PlaneTest := Test ⊤

def win (U : Set ℂ) : Window := ⟨interior U, isOpen_interior⟩
def dWin : Window := win D
def points (U : Window) : Set ℂ := U
def onSphere (U : Window) : Region := pt '' points U

instance windowSigma : MeasurableSpace Window :=
  MeasurableSpace.generateFrom {B | ∃ U : Set ℂ, IsOpen U ∧
    B = {V : Window | (U \ points V).Nonempty}}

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

def hvalue (h : Fld U) (z : ℂ) : ℝ :=
  Classical.epsilon fun v => ∃ A g, IsOpen A ∧ z ∈ A ∧ A ⊆ points U ∧
    Harmonic A g ∧ Represents h A g ∧ g z = v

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

def dirTest (φ : Test U) := asTest U (negLap φ)

def charGaussian (m v : ℝ) := Complex.exp (Complex.I * (m : ℂ) - (v : ℂ)/2)

/-- This includes tests whose support meets the observed set. -/
def GreenGiven (P : Measure Ω) (G : MeasurableSpace Ω) (h M : Ω → Fld U)
    (A : Ω → Set ℂ) : Prop :=
  letI := mΩ
  AEMeasurable M P ∧ (∀ B : Set (Fld U), MeasurableSet B → Known P G (M ⁻¹' B)) ∧
  ∀ φ : Test U, condExp G P (fun ω => cis (h ω φ)) =ᵐ[P]
    fun ω => charGaussian (M ω φ) (greenCov (A ω) φ φ)

def OrthonormalTests {n : ℕ} (v : Fin n → Test U) : Prop :=
  ∀ i j, dirPair (points U) (v i) (v j) = if i = j then 1 else 0

def coefficients {n : ℕ} (v : Fin n → Test U) (m : ℂ → ℝ) (h : Fld U) (i : Fin n) : ℝ :=
  (h - regular U m) (dirTest (v i))

def remainder {n : ℕ} (v : Fin n → Test U) (m : ℂ → ℝ) (h : Fld U) : Fld U :=
  h - ∑ i, coefficients v m h i • regular U (v i)

/-- Joint conditional character, retaining the *entire distribution* after
orthogonal projection. A is the surviving open set. -/
def ProjectionTest (P : Measure Ω) (G : MeasurableSpace Ω) (h : Ω → Fld U)
    (m : ℂ → ℝ) (A : Ω → Set ℂ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → Test U), OrthonormalTests v → ∀ u : Fin n → ℝ,
    let J := G ⊔ observed (remainder v m ∘ h)
    let Y := fun ω => cis (∑ i, u i * coefficients v m (h ω) i)
    ∀ᵐ ω ∂P, (∀ i, tsupport (v i) ⊆ A ω) →
      condExp J P Y ω = charGaussian 0 (∑ i, (u i)^2)

/-- Locality with a larger record than the random set itself.
K is relatively closed in the half-plane, G contains its hitting field. -/
def HLocal (P : Measure Ω) (G : MeasurableSpace Ω) (h : Ω → HField) (K : Ω → Set ℂ) : Prop :=
  letI := mΩ
  InteractingSLE.IsLocalSet K h P ∧
  (∀ B : Set (Set ℂ), MeasurableSet[InteractingSLE.hittingSigma] B → Known P G (K ⁻¹' B)) ∧
  ∃ h₁ : Ω → HField, Measurable h₁ ∧
    (∀ᵐ ω ∂P, InteractingSLE.IsHarmonicDistOn (h₁ ω) (H \ K ω)) ∧
    InteractingSLE.IsCondZeroBoundaryGFF P (G ⊔ observed h₁)
      (fun ω => H \ K ω) (fun ω => h ω - h₁ ω)

/-- Distribution, in its own open set. Restriction to a fixed subwindow
is read by tests extended by zero. -/
structure Patch where
  dom : Window
  h : Fld dom

def Patch.read (p : Patch) (φ : PlaneTest) : ℝ :=
  if tsupport φ ⊆ points p.dom then p.h (asTest p.dom φ) else 0

instance : MeasurableSpace Patch := observed (fun p : Patch => (p.dom,p.read))
instance : Inhabited Patch := ⟨⟨⊤,0⟩⟩

end IGBlueprint
