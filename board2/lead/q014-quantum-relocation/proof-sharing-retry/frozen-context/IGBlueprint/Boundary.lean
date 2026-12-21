import IGBlueprint.Pockets

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Finite boundary heights and two paths in one field. -/

structure Steps where
  value : ℝ → ℝ
  changes : Finset ℝ

namespace Steps

def valid (b : Steps) := InteractingSLE.IsPiecewiseConstantBoundaryData b.value b.changes

def withHeight (b : Steps) (u : ℝ) : Steps := ⟨fun x => b.value x + u, b.changes⟩

def mean (b : Steps) :=
  Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension b.value (b.changes : Set ℝ))

def law (b : Steps) := gffLaw hWin b.mean

/-- The positions in the word are translated back to start at 0.
Pass θ = 0 after adding a height at variance four. -/
def word (b : Steps) (k x θ : ℝ) : Word :=
  ⟨List.ofFn fun i => (InteractingSLE.flowLineXL b.value b.changes x i,
    InteractingSLE.flowLineRhoL k b.value b.changes x θ i),
   List.ofFn fun i => (InteractingSLE.flowLineXR b.value b.changes x i,
    InteractingSLE.flowLineRhoR k b.value b.changes x θ i)⟩

def line (b : Steps) (k x θ : ℝ) (h : HField) : Curve :=
  let h' := pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h
  (graphPath k (b.word k x θ) h').map (translate x)

end Steps

def completedTrace (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : Curve :=
  Curve.ofFun fun t => if t < 1 then
    pt (η (min ζ (↑(t/(1-t)).toNNReal : ℝ≥0∞)).toNNReal)
    else if ζ = ⊤ then pole else pt (η ζ.toNNReal)

variable {Ω : Type} [MeasurableSpace Ω]

def BoundaryLine (k : ℝ) (b : Steps) (x θ : ℝ) (P : Measure Ω) (h : Ω → HField)
    (X : Ω → Curve) : Prop :=
  AEMeasurable X P ∧
  ∃ (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
    InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ ∧
    ∀ᵐ ω ∂P, X ω = completedTrace (η ω) (ζ ω)

def OpenReading (w : Word) (s : Side) (J : Set ℝ) (r : ℝ) : Prop :=
  IsOpen J ∧ IsConnected J ∧ J ⊆ s.ray ∧ ∀ x ∈ J, w.cum s |x| = r

def NoMeeting (a b : Curve) : Prop := Disjoint a.finiteTrace b.finiteTrace

def FirstJoin (a b : Curve) : Prop :=
  ∃ s t : ℝ, s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 ∧ a.run s ∈ half ∧
    Disjoint (a.run '' Ico 0 s) (b.run '' Ico 0 t) ∧ a.part s 1 = b.part t 1

def StrictBase (A : Curve) (p : Pocket) (u v : ℝ) (w : Word) : Prop :=
  p.ofChord (A.map (translate (-u))) ∧ p.last < 1 ∧
  realPt (v-u) ∈ p.base ∧
  ∀ s : Side, ∀ x ∈ s.ray, realPt (x+v-u) ∈ p.base → -2 < w.cum s |x|

def JoinsInside (A B : Curve) (p : Pocket) : Prop :=
  ∃ s t : ℝ, p.first < s ∧ s < p.last ∧ t ∈ Ioo 0 1 ∧
    A.run s ∈ half ∧ (A.part s 1).comparable (B.part t 1)

def DiffBy (k d : ℝ) (w v : Word) : Prop :=
  ∀ x, x ∉ w.marks ∪ v.marks → w.heights k x = v.heights k x + d

def Raywise (w : Word) : Prop := ∀ s r, 0 ≤ r → w.cum s r = w.cum s 0

def ReadsSecond (k : ℝ) (s : Side) (w : Word) (b : ℝ) (c : Curve)
    (μ : Measure (Curve × HField)) : Prop :=
  HolderLaw k w s b c (μ.map Prod.fst) ∧
  (∀ p : Pocket, p.ofChord c → p.side = s → ∃ v, p.readsWord w v b ∧
    PathOf k v μ (fun x => p.inPocket k x.2) (fun x => p.branch x.1) ∧
    Recovers μ (fun x => p.inPocket k x.2) (fun x => p.branch x.1)) ∧
  Across μ (fun p => p.ofChord c ∧ p.side = s) (fun p x => p.inPocket k x.2)

def ConfinedLanding (c : Curve) (J : Set ℝ) (T U : Region) (direct : Prop) : Prop :=
  ∃ t ∈ Ioc (0 : ℝ) 1, c.run t ∈ realPt '' J ∧ c.run '' Icc 0 t ⊆ T ∧
    (∀ a ∈ Ioo 0 t, c.run a ∉ half → c.run a ∈ U) ∧
    (direct → c.run '' Ioo 0 t ⊆ half)

end IGBlueprint
