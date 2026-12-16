import IGBlueprint.S25Bank
import IGBlueprint.Lib.N26_2Z
import IGBlueprint.Lib.N26_6O

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def logBound (f : ℂ → ℝ) (A K : Set ℂ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ A \ K,
    |f z| ≤ C * (1 + max 0 (-Real.log (Metric.infDist z K)))

def chartBound (f : ℂ → ℝ) (r : ℝ) :=
  ∀ u ∈ Ioo 0 r, ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ halfDisk u, |f z| ≤ C * (1 + max 0 (-Real.log z.im))

def chartBounds (f : ℂ → ℝ) (A : Set ℂ) :=
  ∀ g r, bankChart A r g → chartBound (f ∘ g) r

def bddMean (A : Set ℂ) (m : ℂ → ℝ) := ∃ L, ∀ z ∈ A, |m z| ≤ L

def ConditionalField {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {U : Window} (P : Measure Ω) (h M : Ω → Fld U) :=
  G ≤ mΩ ∧ Recorded P G M ∧
    ∀ φ : Test U, condExp G P (fun x => h x φ) =ᵐ[P] fun x => M x φ

def invCayley (w : ℂ) := Complex.I * (1+w) / (1-w)

/-- 26.2. Local estimates, whole-domain estimate for bounded mean,
and removal of one exceptional access. The half-plane estimate
uses the disk coordinate, with the image observation also pulled back. -/
theorem n26_2 :
    (∀ {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
      (U : Window) (P : Measure Ω) (h M : Ω → Fld U) (K : Ω → Set ℂ)
      (m : ℂ → ℝ), Greenian U → Harmonic (points U) m → GFF P h m →
      ConditionalField G P h M →
      (∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points U ∧
        HarmonicDist (M x) (points U \ K x)) →
      ∀ᵐ x ∂P, let f := hvalue (M x);
        (∀ L ⊆ points U, IsCompact L → logBound f L (K x) ∧
          ∀ g r, bankChart (points U \ K x) r g → MapsTo g (halfDisk r) L →
            chartBound (f ∘ g) r) ∧
        (Bornology.IsBounded (points U) → bddMean (points U) m →
          logBound f (points U) (K x ∪ frontier (points U)) ∧
          chartBounds f (points U \ K x)) ∧
        (U = hWin → bddMean H m →
          logBound (f ∘ invCayley) D (invCayley ⁻¹' K x ∪ circle) ∧
          chartBounds (f ∘ invCayley) (D \ invCayley ⁻¹' K x))) ∧
    ∀ r : ℝ, 0 < r → ∀ f, Harmonic (halfDisk r) f → chartBound f r →
      ∀ a ∈ Ioo (-r) r,
        (∀ x ∈ Ioo (-r) r, x ≠ a → Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0)) →
          Tendsto f (𝓝[H] (a : ℂ)) (𝓝 0) ∧ oddAcross r f := by
  exact ⟨fun G _ U P h M K m hU hm hP hC hK => by
      filter_upwards [IGBlueprint.Lib.N26_2.E1 G hU hm hP hC hK,
        IGBlueprint.Lib.N26_2.E2a G hU hm hP hC hK,
        IGBlueprint.Lib.N26_2.E2b G hU hm hP hC hK] with x h1 h2 h3
      exact ⟨IGBlueprint.Lib.N26_2.localClause h1,
        fun hb hmb => IGBlueprint.Lib.N26_2.wholeClause U.isOpen (h2 hb hmb),
        fun hW hmb => IGBlueprint.Lib.N26_2.diskClause (h3 hW hmb)⟩,
    IGBlueprint.Lib.N26_2.removable_access⟩

def weakZero (r : ℝ) (f : ℂ → ℝ) :=
  ∀ ψ : ℝ → ℝ, smoothReal ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo (-r) r →
    Tendsto (fun n => against f (bankTest (hCap r) ψ n)) atTop (𝓝 0)

/-- 26.6. A fixed normalized transverse bump suffices. -/
theorem n26_6 (f : ℂ → ℝ) (r : ℝ) (hr : 0 < r) (hf : Harmonic (halfDisk r) f)
    (hb : chartBound f r) (hw : weakZero r f) : oddAcross r f := by
  exact IGBlueprint.Lib.N26_6.n26_6_of_odd hf hb (IGBlueprint.Lib.N26_6.odd_case hr hf hb hw)

end IGBlueprint
