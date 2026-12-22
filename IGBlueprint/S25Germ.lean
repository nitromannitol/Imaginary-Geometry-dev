import IGBlueprint.Schedules
import IGBlueprint.Lib.N25_1Root

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Relative grid neighborhoods and the labelled germ. -/

def gridSquare (n : ℕ) (i j : ℤ) :=
  let d := (2 : ℝ)^n
  {z : ℂ | z.re*d ∈ Icc (i : ℝ) (i+1) ∧ z.im*d ∈ Icc (j : ℝ) (j+1)}

def grid (U : Window) (K : Set ℂ) (n : ℕ) :=
  let d := (2 : ℝ)^n
  win (points U ∩ {z | ∃ i j : ℤ, z ∈ gridSquare n i j ∧
    ((∃ w ∈ gridSquare n i j, ∃ u ∈ K,
      max |w.re-u.re| |w.im-u.im| ≤ 2/d) ∨
    (¬ Bornology.IsBounded K ∧ ∀ w ∈ gridSquare n i j, d ≤ max |w.re| |w.im|))})

def germPatch (b : Background) (h : Fld b.U) (A : Window) (n : ℕ) : Patch :=
  let O := grid b.U (b.wall A) n
  ⟨O,b.gauge.localize O h⟩

variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]

@[instance_reducible] def germ (b : Background) (P : Measure Ω)
    (h : Ω → Fld b.U) (Z : Ω → Y) (A : Ω → Window) : MeasurableSpace Ω :=
  ⨅ n : ℕ, readSigma P (fun x => (Z x,germPatch b (h x) (A x) n))

def TrivialAt (P : Measure Ω) (G : MeasurableSpace Ω) :=
  letI := mΩ
  ∀ B, Known P G B → P B = 0 ∨ P Bᶜ = 0

def GermMean (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (Z : Ω → Y) (A : Ω → Window) (M : Ω → Fld b.U) :=
  SplitMean b P (germ b P h Z A) h A M ∧
    SplitMean b P (readSigma P (fun x => (Z x,b.gauge.pin (M x)))) h A M

def SurveyKernel {n l : ℕ} (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (z : Fin n → ℂ) (γ : Ω → Fin n → Ray) (s : Ω → Schedule n l) (d : Disclosure) :=
  let Z := fun x => Schedule.record b.U z (γ x) (s x) d
  let A := fun x => Schedule.outside b.U z (γ x) (s x)
  let P₁ := P.restrict {x | Schedule.positive (s x)}
  let P₀ := P.restrict {x | ¬ Schedule.positive (s x)}
  AEMeasurable Z P ∧ Recovers P Z A ∧
    (∃ M, GermMean b P₁ h Z A M) ∧
    TrivialAt P₀ (germ b P₀ h Z A) ∧ P₀.map h = P₀ univ • b.law

/-- 25.1. Conditional independence given the field, then adaptive
observations in labelled order. In the plane, a germ mean is observed
up to one shift. The zero-only case has the original law. -/
theorem n25_1 (b : Background) (k : ℝ) (P : Measure Ω) (n l : ℕ)
    (z : Fin n → ℂ) (θ : Fin n → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin n → Ray) (s : Ω → Schedule n l)
    (hf : OrdinaryFamily b k P z θ h γ) (ha : Schedule.adapted b.U z P γ s .all) :
    ∀ d : Disclosure, SurveyKernel b P h z γ s d := by
  intro d
  exact Lib.N25_1.n25_1_of_n22_1 b k P n l z θ h γ s hf ha Lib.N25_1.n22_1_hyp d

end IGBlueprint
