import IGBlueprint.S32Order

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
structure Contour where
  η : ℝ → ℂ
deriving Inhabited

namespace Contour

instance : MeasurableSpace Contour := observed fun c : Contour => (c.η,decide (Continuous c.η))

def proper (c : Contour) :=
  Continuous c.η ∧ Tendsto (pt ∘ c.η) atBot (𝓝 pole) ∧ Tendsto (pt ∘ c.η) atTop (𝓝 pole)

def interval (c : Contour) (s t : ℝ) := c.η '' Icc s t

def areaTime (c : Contour) :=
  ∀ s t, s ≤ t → volume (c.interval s t) = ENNReal.ofReal (t-s)

def atArea (c : Contour) := c.proper ∧ Function.Surjective c.η ∧ c.areaTime

def through (c : Contour) (w : ℂ) := sInf (c.η ⁻¹' {w})

def centered (c : Contour) := c.through 0 = 0

def atMark (c : Contour) (w : ℂ) := c.η ⁻¹' ({w} : Set ℂ) = {c.through w}

def ordered (c : Contour) (z : SeedList) (r : LeafOrder) :=
  Continuous c.η ∧ ∃ T : ℕ → ℝ, DenseRange T ∧ Function.Injective T ∧
    (∀ i j, r i j ↔ T i < T j) ∧ ∀ i, c.η (T i) = z i

/-- Dense embeddings into ℝ model completion with endpoints omitted. -/
def uniqueExtension (c : Contour) (z : SeedList) (r : LeafOrder) :=
  c.ordered z r ∧
  (∀ T : ℕ → ℝ, DenseRange T → Function.Injective T → (∀ i j, r i j ↔ T i < T j) →
    ∃! a : Contour, Continuous a.η ∧ ∀ i, a.η (T i) = z i) ∧
  ∀ a : Contour, a.ordered z r →
    (∃ τ : ℝ ≃o ℝ, a.η = c.η ∘ τ) ∧
      (a.areaTime → ∃ u : ℝ, ∀ t, a.η t = c.η (t+u))

def markedImage (c : Contour) (z : SeedList) (L R : Tree) (i j : ℕ) :=
  let B := c.interval (c.through (z i)) (c.through (z j))
  let W := walkAround z L R i j
  B = closure (interior B) ∧ frontier B ⊆ W.finiteTrace ∧
    ∀ w ∉ W.finiteTrace, W.winds w (W.indexAt w) ∧ (w ∈ B ↔ W.indexAt w ≠ 0)

def realizes (c : Contour) (k : ℝ) (z : SeedList) (L R : Tree) :=
  let r := leftOrder k z L
  c.atArea ∧ c.centered ∧ c.uniqueExtension z r ∧ (∀ i, c.atMark (z i)) ∧
    ∀ i j, r i j → c.markedImage z L R i j

end Contour

/-- One field function for all prescribed dense lists. Time
translation is fixed by the first visit to the origin. -/
def ContourVersion (k : ℝ) (F : WPField (period k) → Contour) :=
  Measurable F ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : SeedList)
    (h : Ω → PlaneField) (L R : Ω → Tree), WholeTrees k P z h L R →
    ∀ᵐ x ∂P, (F (reduceField (period k) (h x))).realizes k z (L x) (R x)

def planeContour (k : ℝ) := Classical.epsilon (ContourVersion k)

def contourLaw (k : ℝ) := (wpField (period k)).map (planeContour k)

/-- 32.2. Universality with respect to dense family is an order
of quantifiers in ContourVersion. -/
theorem n32_2 (k : ℝ) (hk : flowing k) :
    ContourVersion k (planeContour k) ∧
    ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered := by
  sorry

end IGBlueprint
