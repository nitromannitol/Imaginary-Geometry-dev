import IGBlueprint.S28ReturnsData
import IGBlueprint.S28Loops
import IGBlueprint.S27ArrivalData
import IGBlueprint.Lib.N28_2Defs
import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N27_3_Continuation
import IGBlueprint.Lib.N27_5CaptureDefs
import IGBlueprint.Lib.N28_2RideDefs

/-! Definitions for the bridge of node 28.2: the true strand, the reserved helpers over
one observation, and the countable family of observations. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5

/-! ### The true strand -/

def strand (p : Seed) (x : PlanePair p) (i j : ℤ) : Passage :=
  Passage.fromRay ⊤ 0 (x.1.addIndex i).sequence p 0 j

structure PlaneReg (p : Seed) (x : PlanePair p) : Prop where
  cont : Continuous x.1.η
  start : Tendsto x.1.η atBot (𝓝 0)
  ne : ∀ s, x.1.η s ≠ 0
  point : ∀ (i : ℤ) (s : ℝ), Ray.atPoint ⊤ 0 (x.1.addIndex i).sequence s = x.1.η s
  strand : ∀ i j : ℤ, (strand p x i j).I = univ ∧ (strand p x i j).pos = x.1.η ∧
    ∀ s, (strand p x i j).localArc s
  loop : ∀ u t, x.1.closes u t → ∀ y, t < y → x.1.η y ∈ x.1.η '' Iic t →
    x.1.η y ∈ x.1.η '' Icc u t
  marks : ∀ (i : ℤ) (O : Window) (l : Sheet), l.z = 0 → l.«over» O → ∀ v w, v ≤ w →
    MapsTo x.1.η (Icc v w) (points O) →
    ∃ j : ℤ, ∀ q ∈ Icc v w, l.marked ⊤ (x.1.addIndex i).sequence q j

/-! ### Reserved helpers over one observation -/

structure Frame where
  O : Window
  V : Window
  l : Sheet
  m : Fin 2 → ℤ
  z : List2
  Q : Kernel (Fld V) Draw

namespace Frame

variable (F : Frame) (p : Seed)

def θ (q : Fin 2) : ℝ := F.m q * p.r / p.σ

def law : Measure (Fld F.V × Draw) := (diskLaw0 F.V).compProd F.Q

def valid : Prop :=
  Disk F.V ∧ insideCompactly F.O F.V ∧ IsConnected (points F.O) ∧ F.l.z = 0 ∧
  (∃ N : Window, insideCompactly F.O N ∧ F.l.«over» N) ∧
  (∀ q, denseList F.V (F.z q)) ∧ Ensemble p.q F.V F.z (F.θ p) F.law F.Q

def ray (y : Draw) (i : Lab) : Passage := auxRay p.q F.V F.z (F.θ p) y i

def row (y : Draw) (q : Fin 2) : Set Passage := {b | ∃ i : Lab, i.1 = q ∧ b = F.ray p y i}

def Near (x : PlanePair p) (f : Fld F.V) : Prop :=
  restrictField F.O f = F.l.field F.O p x.2.rep

/-- An event for the true sample and the completion. The null set of draws may
depend on both samples. -/
def Works (Φ : PlanePair p → Fld F.V → Draw → Prop) : Prop :=
  ∃ A : Set (PlanePair p), (∀ᵐ x ∂entrance p, x ∈ A) ∧
    ∀ᵐ f ∂diskLaw0 F.V, ∀ x ∈ A, F.Near p x f → ∀ᵐ y ∂F.Q f, Φ x f y

def Copies (R : N27_5.Test) (x : PlanePair p) (y : Draw) : Prop :=
  ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep → ∀ (q : Fin 2) (D : Window) (s : ℝ),
    Listed D → insideCompactly D F.O →
    (∃ᶠ s' in 𝓝[<] s, (strand p x i (F.m q)).fresh s' ∧
      F.l.marked ⊤ (x.1.addIndex i).sequence s' (F.m q)) →
    Ray.atPoint ⊤ 0 (x.1.addIndex i).sequence s ∈ points D →
    IGBlueprint.Lib.N27_5.Visible R (F.l.field D p x.2.rep) (strand p x i (F.m q)) s →
    HitCopy p.q F.V F.z (F.θ p) y q (strand p x i (F.m q)) s

def Typical (B : HelperTest) (f : Fld F.V) (y : Draw) : Prop :=
  ∀ i : Lab, (y i, moveField (around F.V (F.z i.1 i.2.1)) (F.z i.1 i.2.1)
    (F.θ p i.1 * chi p.q) f) ∈ B F.V (F.z i.1 i.2.1) (F.θ p i.1)

def Regular (y : Draw) : Prop := ∀ i : Lab, N27_3.Arc (points F.V) (F.ray p y i) ∧
  Tendsto (F.ray p y i).pos atBot (𝓝 (F.z i.1 i.2.1))

/-- Continuation at the base of the loop `[u,t]` and at every later contact with
the part `(u,d)` of its boundary. -/
def Contact (x : PlanePair p) (y : Draw) (t : ℝ) : Prop :=
  ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep → ∀ c u d S : ℝ,
    Before x.1 c u t → x.1.intervalRule t → u < d → d < t → t < S →
    InjOn x.1.η (Icc t S) →
    (∀ v ∈ Ioc t S, x.1.η v ∈ x.1.η '' Icc u t → x.1.η v ∈ x.1.η '' Ioo u d) →
    ∀ b₀ ∈ F.row p y 0, ∀ b₁ ∈ F.row p y 1, ∀ (a b s : ℝ) (f₀ f₁ : ℝ → ℝ),
      a ∈ Ioo c u → b ∈ Ioo d t → s ∈ Ico t S →
      MapsTo x.1.η (Icc a d ∪ Icc b S) (points F.O) →
      (∀ v ∈ Icc a d, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 0)) →
      (∀ v ∈ Icc b S, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 1)) →
      Rides (strand p x i (F.m 0)) b₀ p.q a d f₀ →
      Rides (strand p x i (F.m 1)) b₁ p.q b s f₁ →
      Disjoint (b₀.earlier (f₀ a)) (x.1.η '' Icc b S) →
      Disjoint (b₁.earlier (f₁ b)) (x.1.η '' Icc a d) →
      Disjoint (b₀.earlier (f₀ a)) (b₁.earlier (f₁ b)) →
      (s = t ∨ x.1.η s ∈ x.1.η '' Ioo u d) →
      ∃ s' > s, ∃ f, Rides (strand p x i (F.m 1)) b₁ p.q b s' f

end Frame

/-! ### Countable observations -/

abbrev Code := Finset (ℚ × ℚ × ℚ)

def grid (c : Code) : Window :=
  win (⋃ t ∈ c, Metric.ball ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I) (t.2.2 : ℝ))

def Loggable (O : Window) : Prop :=
  IsConnected (points O) ∧ ∃ (N : Window) (l : Sheet), insideCompactly O N ∧ l.z = 0 ∧ l.«over» N

def turnSheet (n : ℤ) (l : Sheet) : Sheet := ⟨l.z, fun w => deck n (l.log w)⟩

end IGBlueprint.Lib.N28_2
