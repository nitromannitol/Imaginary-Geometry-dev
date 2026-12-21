import IGBlueprint.S22
import IGBlueprint.S24Data
import IGBlueprint.Gauges

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Histories before right augmentation. Raw visit records include
the cut time and all earlier or simultaneous observable visits.
After fixed insertions are removed, h is the regular field. -/

structure Visits (Ω Y : Type) where
  trace : Ω → ℝ≥0 → Sph
  record : ℝ≥0 → Ω → Y
  survivor : ℝ≥0 → Ω → Window
  T : Ω → ℝ≥0∞
  cursor : ℕ → Ω → ℝ≥0∞

variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]

namespace Visits

def revealed (u : ℝ≥0∞) (t : ℝ≥0) := if u ≤ (t : ℝ≥0∞) then u else ⊤

variable (e : Visits Ω Y)

def raw (T : Ω → ℝ≥0∞) (x : Ω) := (T x,e.record (T x).toNNReal x)
def atTime (T : Ω → ℝ≥0∞) (x : Ω) := e.survivor (T x).toNNReal x

def readable (P : Measure Ω) :=
  AEMeasurable e.T P ∧ (∀ j, AEMeasurable (e.cursor j) P) ∧
  (∀ t, AEMeasurable (e.record t) P) ∧
  (∀ j, AEMeasurable (e.raw (e.cursor j)) P) ∧
  (∀ s, ∃ g : ℝ≥0 × Y → Y, Measurable g ∧
     ∀ᵐ x ∂P, ∀ t ≥ s, g (t,e.record t x) = e.record s x) ∧
  ∃ f : ℝ≥0 × Y → Sph × Window × ℝ≥0∞ × (ℕ → ℝ≥0∞), Measurable f ∧
    ∀ᵐ x ∂P, ∀ t, f (t,e.record t x) =
      (e.trace x t,e.survivor t x,revealed (e.T x) t,fun j => revealed (e.cursor j x) t)

def usual (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) :=
  ∀ t A, MeasurableSet[F t] A ↔ MeasurableSet[mΩ] A ∧
    ∀ u > t, Known P (observed (e.record u)) A

def valid (U : Window) (P : Measure Ω) :=
  e.readable P ∧
  ∀ᵐ x ∂P,
    ContinuousOn (e.trace x) {t : ℝ≥0 | (t : ℝ≥0∞) < e.T x} ∧
    ∀ s : ℝ≥0, (s : ℝ≥0∞) < e.T x →
      e.survivor s x ≤ U ∧
      (∀ t ≤ s, e.survivor s x ≤ e.survivor t x) ∧
      (∀ K ⊆ points (e.survivor s x), IsCompact K →
        ∃ t : ℝ≥0, s < t ∧ (t : ℝ≥0∞) < e.T x ∧ K ⊆ points (e.survivor t x)) ∧
      ∀ t : ℝ≥0, s < t → (t : ℝ≥0∞) < e.T x →
        ∃ j, (s : ℝ≥0∞) < e.cursor j x ∧ e.cursor j x < (t : ℝ≥0∞)

def tested {U : Window} (P : Measure Ω) (h : Ω → Fld U) (m : ℂ → ℝ) :=
  ∀ j, let T := e.cursor j
    let Q := P.restrict {x | T x < e.T x}
    ProjectionTest Q (readSigma Q (e.raw T)) h m (points ∘ e.atTime T)

end Visits

/-- 33.2. The stopped sigma field, including all initial information,
marks the hull. The local decomposition is on the ambient field, conditional on
the stopped past and the residual mean. The survivor is known from the past alone. -/
theorem n33_2 (U : Window) (m : ℂ → ℝ) (hu : scDomain U) (hm : Harmonic (points U) m)
    (P : Measure Ω) (h : Ω → Fld U) (hh : GFF P h m)
    (e : Visits Ω Y) (he : e.valid U P) (ht : e.tested P h m)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F)
    (S : Ω → ℝ≥0∞) (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) :
    ProjectionTest P hs.measurableSpace h m (points ∘ e.atTime S) ∧
    Recorded P hs.measurableSpace (e.atTime S) ∧
    ∃ M : Ω → Fld U,
      SplitMean (.proper U m) P (hs.measurableSpace ⊔ readSigma P M) h (e.atTime S) M := by
  sorry

end IGBlueprint
