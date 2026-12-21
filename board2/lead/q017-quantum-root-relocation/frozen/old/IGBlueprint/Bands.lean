import IGBlueprint.Updates

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §§10–13. Width π normalization. Use log on the closed half-plane
minus the two ends. Height in the vertical strip becomes the real coordinate
in this chart. Thus the lower bank of the horizontal strip is the right ray.
Accesses are always in the source of a chart, before the physical map. -/

def Sopen : Set ℂ := {z | 0 < z.im ∧ z.im < π}
def Sclosed : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ π}
def SWin := win Sopen
def logPoint (z : ℂ) : Sph := pt (Complex.exp z)
def logImage (A : Region) := {z ∈ Sclosed | logPoint z ∈ A}
def level (z : Sph) : ℝ := Real.log ‖value z‖
def bankCoord (s : Side) : ℝ := s.select π 0

def high (h : ℝ) (p : Sph) : Prop := p = pole ∨ (p ≠ pt 0 ∧ h < level p)
def low (h : ℝ) (p : Sph) : Prop := p = pt 0 ∨ (p ≠ pole ∧ level p < h)
def atLevel (h : ℝ) : Region := {p | ¬ high h p ∧ ¬ low h p}
def band (h r : ℝ) : Region := {p | ¬ high (h+r) p ∧ ¬ low (h-r) p}
def inStrip (c : Curve) : Set ℂ := logImage c.trace

def enters (c : Curve) (T : Set ℂ) := (inStrip c ∩ T).Nonempty

def separation (A B : Set ℂ) (d : ℝ) : Prop := ∀ x ∈ A, ∀ y ∈ B, d ≤ ‖x-y‖

def compactCurves (K : Set Curve) : Prop :=
  MeasurableSet K ∧ ∀ f : ℕ → Curve, (∀ n, f n ∈ K) →
    ∃ c ∈ K, ∃ u : ℕ → ℕ, StrictMono u ∧ directedLimit atTop (f ∘ u) c

def Word.single (w : Word) (l r : ℝ) : Prop :=
  w.ordered ∧ (w.left = [] ∨ ∃ x, w.left = [(x,l)]) ∧
    (w.right = [] ∨ ∃ y, w.right = [(y,r)])

def Word.protects (w : Word) (k : ℝ) (s : Side) := ∀ z, 0 ≤ z → avoid k ≤ w.cum s z

def Word.hasWeights (w : Word) (l r : List ℝ) : Prop :=
  w.left.map Prod.snd = l ∧ w.right.map Prod.snd = r

def Word.two (l r x y : ℝ) : Word := ⟨[(-x,l)],[(y,r)]⟩

def nearUnit (s : Side) (h ε : ℝ) : Set Curve :=
  {c | ∃ z ∈ inStrip c, ∃ t ∈ Icc h (h+1),
    ‖z - ((t : ℂ) + (bankCoord s : ℂ)*Complex.I)‖ < ε}

def JordanSubstrip (f : SphereMap) : Prop :=
  ∃ U ⊆ half, StripChart f U (pt 0) pole

/-- One may also mark a simple slit from the other end. The source
chart of each cut distinguishes the two faces. -/
def SlitMap (a : Stage) (t : ℝ≥0) : Prop :=
  a.generated ∧ (t : ℝ≥0∞) < a.life ∧ 0 < t ∧ (a.segment t).Simple

def ContinuationChart (f : SphereMap) : Prop :=
  JordanSubstrip f ∨ ∃ (g : SphereMap) (a : Stage) (t : ℝ≥0),
    JordanSubstrip g ∧ SlitMap a t ∧ EqOn f (g ∘ a.zipChart t) (closure half)

/-- Physical closed bank images in log coordinates, with both endpoints
whenever finite in those coordinates. -/
def bankLog (f : SphereMap) (s : Side) := logImage (f '' closure s.physicalRay)

def CloseToBank (f : SphereMap) (s : Side) (h b d δ : ℝ) (c : Curve) : Prop :=
  ∃ z ∈ inStrip (c.map f), |z.re-h| ≤ b ∧
    (∃ x ∈ bankLog f s, ‖z-x‖ < δ) ∧ (∀ y ∈ bankLog f s.opp, d ≤ ‖z-y‖)

/-- Weak derivatives on the open strip. Classical a.e. pointwise
differentiation alone would not control the Sobolev energy. -/
def WeakPartial (U : Window) (f g : ℂ → ℝ) (v : ℂ) : Prop :=
  IntegrableOn (fun z => g z ^ 2) (points U) ∧
  ∀ φ : Test U, (∫ z, f z * (fderiv ℝ (⇑φ) z v)) = -(∫ z, g z * φ z)

def CutoffEnergy (U : Window) (f : ℂ → ℝ) (E : ℝ) : Prop :=
  ∃ g h, WeakPartial U f g 1 ∧ WeakPartial U f h Complex.I ∧
    (∫ z in points U, (g z)^2 + (h z)^2) ≤ E

structure StripTest where
  area : Set ℂ
  support : Set ℂ
  f : ℂ → ℝ
  cost : ℝ
  atBank : Side

namespace StripTest

def valid (R : StripTest) : Prop :=
  IsOpen R.support ∧ R.area ⊆ Sclosed ∧ IsClosed R.area ∧
  ContinuousOn R.f Sclosed ∧ (∀ z ∈ R.area, R.f z = 1) ∧
  (∀ z ∈ Sclosed, z.im = bankCoord R.atBank.opp → R.f z = 0) ∧
  (∀ z ∈ Sclosed, z ∉ R.support → R.f z = 0) ∧
  (∃ B : ℝ, ∀ z ∈ Sclosed, B < |z.re| → R.f z = 0) ∧
  (∀ z ∈ R.area, ∃ y ∈ R.area, y.im = bankCoord R.atBank ∧
    y ∈ connectedComponentIn R.area z) ∧
  0 ≤ R.cost ∧ CutoffEnergy SWin R.f R.cost

def disks (R : StripTest) (μ : Measure Curve) (C a : ℝ) : Prop :=
  ∀ x ∈ R.area, x.im = bankCoord R.atBank → ∀ h ∈ Ioo (0 : ℝ) 1,
    μ.real {c | enters c (Metric.ball x h)} ≤ C*h^a

end StripTest

end IGBlueprint
