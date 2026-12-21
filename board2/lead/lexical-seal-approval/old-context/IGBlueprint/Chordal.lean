import IGBlueprint.Geometry

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Ordered increments and the capacity experiment, in the chart from 0 to infinity.
Coordinates of a left mark are nonpositive. Arguments r of cum are distances
outwards, on *either* side. Positions at zero keep their side label. -/

def dual (q : ℝ) := 16 / q
abbrev lam := InteractingSLE.sleLambda
abbrev chi := QuantumZipper.chiC
def lp (k : ℝ) := lam (dual k)
def period (k : ℝ) := 2 * π * chi k
def avoid (q : ℝ) := q/2 - 2
def crit (q : ℝ) := q/2 - 4
def ordinary (k : ℝ) : Prop := 0 < k ∧ k ≤ 4
def flowing (k : ℝ) : Prop := 0 < k ∧ k < 4
def narrow (K : ℝ) : Prop := 4 < K ∧ K < 8

instance optionSigma {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom (insert {none} {B | ∃ A : Set α, MeasurableSet A ∧ B = some '' A})

instance listSigma {α : Type} [MeasurableSpace α] : MeasurableSpace (List α) :=
  MeasurableSpace.comap (fun l : List α => fun i : ℕ => l[i]?) inferInstance

abbrev Marks := List (ℝ × ℝ)

structure Word where
  left : Marks
  right : Marks
deriving Inhabited

namespace Word

instance : MeasurableSpace Word := observed fun w : Word => (w.left, w.right)

def atSide (w : Word) (s : Side) := s.select w.left w.right

def xL (w : Word) (i : Fin w.left.length) : ℝ := (w.left.get i).1
def xR (w : Word) (i : Fin w.right.length) : ℝ := (w.right.get i).1
def ρL (w : Word) (i : Fin w.left.length) : ℝ := (w.left.get i).2
def ρR (w : Word) (i : Fin w.right.length) : ℝ := (w.right.get i).2

def ordered (w : Word) := InteractingSLE.IsOrderedForceWord w.xL w.xR

def ready (w : Word) := w.ordered ∧
  ¬ InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR

def sites (w : Word) (s : Side) : Set ℝ := {x | ∃ b, (x,b) ∈ w.atSide s}

def cum (w : Word) (s : Side) (r : ℝ) : ℝ :=
  let l := w.atSide s
  ∑ i : Fin l.length, if |(l.get i).1| ≤ r then (l.get i).2 else 0

def total (w : Word) (s : Side) : ℝ :=
  let l := w.atSide s
  ∑ i : Fin l.length, (l.get i).2

def increment (w : Word) (s : Side) (x : ℝ) : ℝ :=
  let l := w.atSide s
  ∑ i : Fin l.length, if (l.get i).1 = x then (l.get i).2 else 0

def legal (w : Word) : Prop :=
  w.ordered ∧ ∀ s r, 0 ≤ r → -2 < w.cum s r

def nearerLegal (w : Word) (s : Side) (x : ℝ) : Prop :=
  ∀ r, 0 ≤ r → r < |x| → -2 < w.cum s r

def heights (w : Word) (q : ℝ) :=
  InteractingSLE.forceBoundaryData q w.ρL w.ρR w.xL w.xR

def marks (w : Word) := InteractingSLE.forceJumpSet w.xL w.xR

def swap (w : Word) : Word :=
  ⟨w.right.map (fun p => (-p.1,p.2)), w.left.map (fun p => (-p.1,p.2))⟩

def bare : Word := ⟨[], []⟩
def adjacent (l r : ℝ) : Word := ⟨[(0,l)],[(0,r)]⟩
def one (s : Side) (x ρ : ℝ) : Word := s.select ⟨[(x,ρ)],[]⟩ ⟨[],[(x,ρ)]⟩

end Word

/-- The infinite arrays are padded with zeros after the last mark.
Unobserved values at or beyond lifetime play no role until completion. -/
structure Drive where
  W : ℝ≥0 → ℝ
  V : Side → ℕ → ℝ≥0 → ℝ
  life : ℝ≥0∞
deriving Inhabited

namespace Drive

/-- On continuous paths the observation is exactly the usual Borel one.
Record continuity too, since preterminal variables can take arbitrary
values outside their lifetimes. This makes continuous support measurable
even on the ambient space of all functions. -/
instance : MeasurableSpace Drive := observed fun a : Drive =>
  (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)))

def left (a : Drive) (w : Word) (i : Fin w.left.length) := a.V .left i.val
def right (a : Drive) (w : Word) (i : Fin w.right.length) := a.V .right i.val

def killed (a : Drive) (w : Word) : Drive where
  W t := if (t : ℝ≥0∞) < a.life then a.W t else 0
  V s i t := if i < (w.atSide s).length ∧ (t : ℝ≥0∞) < a.life then a.V s i t else 0
  life := a.life

def frozen (a : Drive) (w : Word) : Prop :=
  Continuous a.W ∧ (∀ s i, Continuous (a.V s i)) ∧
  (∀ s i, (w.atSide s).length ≤ i → a.V s i = fun _ => 0) ∧
  ∀ t : ℝ≥0, a.life ≤ (t : ℝ≥0∞) →
    a.W t = a.W a.life.toNNReal ∧ ∀ s i, a.V s i t = a.V s i a.life.toNNReal

def stopW (a : Drive) (t : ℝ≥0) := fun u => a.W (min t u)

def transports (a : Drive) (w : Word) : Prop :=
  ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
    (∀ i, ∃ v, InteractingSLE.IsLeftForceImage (a.stopW t) (w.xL i) v ∧
      EqOn (a.left w i) v (Icc 0 t)) ∧
    (∀ i, ∃ v, InteractingSLE.IsRightForceImage (a.stopW t) (w.xR i) v ∧
      EqOn (a.right w i) v (Icc 0 t))

def reciprocal (a : Drive) (w : Word) : Prop :=
  ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → ∀ s i, i < (w.atSide s).length →
    IntervalIntegrable (fun u : ℝ => (a.W u.toNNReal - a.V s i u.toNNReal)⁻¹) volume 0 t

def realDriver (a : Drive) (s : ℝ) := a.W s.toNNReal
def hull (a : Drive) (t : ℝ≥0) := QuantumZipper.fwdHull a.realDriver t
def centered (a : Drive) (t : ℝ≥0) := QuantumZipper.fwdMap a.realDriver t
def exposed (a : Drive) (x : ℝ) (t : ℝ≥0) :=
  ∃ u, QuantumZipper.IsForwardSol a.realDriver (x : ℂ) t u

def swallows (a : Drive) (x : ℝ) (t : ℝ≥0) : Prop :=
  t ≠ 0 ∧ (t : ℝ≥0∞) ≤ a.life ∧ ¬ a.exposed x t ∧ ∀ v, v < t → a.exposed x v

def contact (a : Drive) (s : Side) (i : ℕ) (t : ℝ≥0) : Prop :=
  (t : ℝ≥0∞) ≤ a.life ∧ a.V s i t = a.W t ∧ ∀ v, v < t → a.V s i v ≠ a.W v

end Drive

structure Stage extends Drive where
  η : ℝ≥0 → ℂ
deriving Inhabited

namespace Stage
instance : MeasurableSpace Stage := observed fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))

def generated (a : Stage) : Prop :=
  InteractingSLE.IsGeneratingTrace a.W a.life a.η ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → 0 ≤ (a.η t).im) ∧
  (∀ t : ℝ≥0, a.life ≤ (t : ℝ≥0∞) → a.η t = a.η a.life.toNNReal) ∧
  (a.life = ⊤ → Tendsto (pt ∘ a.η) atTop (𝓝 pole))

def endPoint (a : Stage) := if a.life = ⊤ then pole else pt (a.η a.life.toNNReal)

def fromTime (a : Stage) (u : ℝ) :=
  if u < 1 then pt (a.η (u / (1-u)).toNNReal) else a.endPoint

def path (a : Stage) := Curve.ofFun a.fromTime

def segment (a : Stage) (t : ℝ≥0) : Curve :=
  Curve.ofFun fun u => pt (a.η ((t : ℝ) * u).toNNReal)

def track (a : Stage) (t : ℝ≥0) := a.η '' Icc 0 t

end Stage

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Exactly the IG I filtered integral equations including killing. -/
def Evolves (q : ℝ) (w : Word) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : Ω → Drive) (B : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ InteractingSLE.IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR
    P F (fun t ω => (X ω).W t) (fun i t ω => (X ω).left w i t)
    (fun i t ω => (X ω).right w i t) B (Drive.life ∘ X)

def Runs (q : ℝ) (w : Word) (P : Measure Ω) (X : Ω → Stage) : Prop :=
  Measurable X ∧ (∃ F B, Evolves q w P F (Stage.toDrive ∘ X) B) ∧
  ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated

def IsStageLaw (q : ℝ) (w : Word) (μ : Measure Stage) : Prop :=
  ∃ (e : Experiment) (X : e.space → Stage), Runs q w e.law X ∧ HasLawOn e.law X μ

def stageLaw (q : ℝ) (w : Word) : Measure Stage := Classical.epsilon (IsStageLaw q w)

def IsChordal (q : ℝ) (w : Word) (μ : Measure Curve) : Prop :=
  ∃ ν, IsStageLaw q w ν ∧ HasLawOn ν Stage.path μ

def chordal (q : ℝ) (w : Word) := (stageLaw q w).map Stage.path

def adjLaw (q l r : ℝ) := chordal q (.adjacent l r)

def inChart (f : SphereMap) (μ : Measure Curve) : Measure Curve := μ.map (fun c => c.map f)

def chordIn (f : SphereMap) (q : ℝ) (w : Word) := inChart f (chordal q w)

end IGBlueprint
