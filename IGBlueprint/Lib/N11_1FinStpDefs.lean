import IGBlueprint.Lib.N11_1FinDefs
import IGBlueprint.Lib.N4_6RestartActual

/-! # Node 11.1, `Step`: the parts

`Step` is an induction on the number of separators of a twin. The first phase is `PhaseOne` on the
component of zero. When the curves land on another component, at the same boundary point, the experiment is
restarted there (`Again`): the restarted experiments form a twin with fewer separators. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinStpDefs

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs

/-- The almost sure properties of a stage of the word `w`. -/
structure Nice (k : ℝ) (w : Word) (a : Stage) : Prop where
  gen : a ∈ N4_6Gen.Gen
  fr : a.toDrive.frozen w
  simple : N2_8.SimpleStage a
  path : ∃ B : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
    (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life

/-- The stages have the same history up to `t`. -/
def SameTo (t : ℝ≥0) (a b : Stage) : Prop := ∀ s ≤ t, a.W s = b.W s

/-- `b` is the stage `a` restarted at `t`. -/
structure RestartOf (a : Stage) (t : ℝ≥0) (b : Stage) : Prop where
  gen : b ∈ N4_6Gen.Gen
  life : b.life = a.life - t
  drv : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → b.W s = a.W (t + s) - a.W t

/-- The twin with the component of zero only. -/
def first (s : Twin) : Twin := { s with G := ordConnectedComponent s.G 0 }

/-- The two experiments exchanged. -/
def flip (s : Twin) : Twin where
  w := fun t => s.w (!t)
  f := fun t => s.f (!t)
  a := fun t => s.a (!t)
  b := fun t => s.b (!t)
  G := s.G
  M := s.M

/-- The second curve covers every part of the first curve which stays in the common domain. -/
def Covers (s : Twin) (t : Bool) (a b : Stage) : Prop :=
  ∀ S : ℝ≥0, (S : ℝ≥0∞) < a.life → a.track S ⊆ s.E t '' s.dom →
    ∃ r : ℝ≥0, (r : ℝ≥0∞) < b.life ∧ ∀ u ≤ S, ∃ z ∈ s.dom, s.E t z = a.η u ∧ s.E (!t) z ∈ b.track r

/-- The curve leaves the first phase at the time `τ`, at the boundary point `x` of another component. -/
structure Lands (s : Twin) (t : Bool) (a : Stage) (τ : ℝ≥0) (x : ℝ) : Prop where
  pos : 0 < τ
  lt : (τ : ℝ≥0∞) < a.life
  mem : x ∈ s.G
  far : x ∉ (first s).G
  hit : a.η τ = ((s.b t x : ℝ) : ℂ)
  before : ∀ u < τ, a.η u ∈ s.E t '' (first s).dom

/-- The two curves land at the same point and have the same traces in the common coordinate. -/
structure Meets (s : Twin) (a b : Stage) (τ σ : ℝ≥0) (x : ℝ) : Prop where
  one : Lands s false a τ x
  two : Lands s true b σ x
  same : ∀ z ∈ s.dom, s.E false z ∈ a.track τ ↔ s.E true z ∈ b.track σ

/-- (A) The curves which agree in the first phase land together. -/
def Landing : Prop := ∀ (k : ℝ) (s : Twin), ordinary k → s.Ok k → ∀ a b,
  Nice k (s.w false) a → Nice k (s.w true) b →
  Covers (first s) false a b → Covers (first s) true b a →
  ∀ S : ℝ≥0, (S : ℝ≥0∞) < a.life → a.track S ⊆ s.E false '' s.dom →
    ¬ a.track S ⊆ s.E false '' (first s).dom → ∃ τ σ x, Meets s a b τ σ x

/-- (B) The restarted experiments form a twin with fewer separators. -/
def Again : Prop := ∀ (k : ℝ) (s : Twin), ordinary k → s.Ok k → ∀ a b τ σ x,
  Nice k (s.w false) a → Nice k (s.w true) b → Meets s a b τ σ x →
  ∃ s' : Twin, s'.Ok k ∧ s'.M.card < s.M.card ∧
    ∀ a₁ b₁, Nice k (s.w false) a₁ → Nice k (s.w true) b₁ → Meets s a₁ b₁ τ σ x →
      SameTo τ a a₁ → SameTo σ b b₁ →
      s'.w false = a₁.reword (s.w false) τ ∧ s'.w true = b₁.reword (s.w true) σ ∧
      (∀ h h' : HField, s.read k false h = s.read k true h' →
        s'.read k false (a₁.active k h τ) = s'.read k true (b₁.active k h' σ)) ∧
      ∀ a' b', RestartOf a₁ τ a' → RestartOf b₁ σ b' → s'.follows false a' b' → s'.follows true b' a' →
        Covers s false a₁ b₁ ∧ Covers s true b₁ a₁

/-- (C) The history of one curve up to the landing determines the history of the other. -/
def Tied : Prop := ∀ (k : ℝ) (s : Twin), ordinary k → s.Ok k → ∀ a b a₁ b₁ τ σ σ₁ x x₁,
  Nice k (s.w false) a → Nice k (s.w true) b → Nice k (s.w false) a₁ → Nice k (s.w true) b₁ →
  Meets s a b τ σ x → Meets s a₁ b₁ τ σ₁ x₁ → SameTo τ a a₁ → σ = σ₁ ∧ SameTo σ b b₁

/-- The stop `T` at the first hit of `F` (capped at `N`), its history `g` and the law of the future given the
history. All pathwise statements hold on the set `A` of full measure. -/
structure Stopped {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty Ω] (k : ℝ) (w : Word) (X : Ω → Stage × HField) (F : Set ℂ) (N : ℕ)
    (T : Ω → ℝ≥0) (g : Ω → ℝ≥0 × (ℕ → ℝ)) (A : Set Ω) : Prop where
  meas : Measurable T
  cap : ∀ ω, T ω ≤ N
  hist : Measurable g
  full : ∀ᵐ ω ∂P, ω ∈ A
  first : ∀ ω ∈ A, ∀ τ : ℝ≥0, 0 < τ → τ ≤ N → (τ : ℝ≥0∞) < (X ω).1.life → (X ω).1.η τ ∈ F →
    (∀ u < τ, (X ω).1.η u ∉ F) → T ω = τ
  read : ∀ ω ∈ A, (T ω : ℝ≥0∞) < (X ω).1.life →
    g ω = (T ω, fun n => (X ω).1.W (min (N4_6.tq n) (T ω)))
  law : ∀ᵐ ω₀ ∂P, (T ω₀ : ℝ≥0∞) < (X ω₀).1.life → ∃ Z : Ω → Stage × HField, Measurable Z ∧
    (condDistrib id g P (g ω₀)).map Z = coupled k ((X ω₀).1.reword w (T ω₀)) ∧
    ∀ ω ∈ A, (T ω : ℝ≥0∞) < (X ω).1.life → RestartOf (X ω).1 (T ω) (Z ω).1 ∧
      (Z ω).2 = (X ω).1.active k (X ω).2 (T ω)

/-- (D) The Markov property of the coupling at the first hit of a closed set, on a standard space. -/
def Markov : Prop := ∀ (k : ℝ) (w : Word), ordinary k → w.ready → ∀ F : Set ℂ, IsClosed F →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (_ : Nonempty Ω) (X : Ω → Stage × HField),
    Measurable X ∧ P.map X = coupled k w ∧ (∀ᵐ ω ∂P, Nice k w (X ω).1) ∧
    ∀ N : ℕ, 0 < N → ∃ T g A, Stopped P k w X F N T g A

/-- (E) Covering is a measurable event of the two stages. -/
def CoverMeas : Prop := ∀ (k : ℝ) (s : Twin), s.Ok k → ∀ t : Bool, ∃ D : Set (Stage × Stage),
  MeasurableSet D ∧ ∀ a b : Stage, Continuous a.η → Continuous b.η → (∀ u, 0 ≤ (a.η u).im) →
    ((a, b) ∈ D ↔ Covers s t a b)

/-- The conditional laws `ν` of a coupling `J` given a record which each of the two sides determines. -/
structure Fibred {Ω₀ Ω₁ S : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [StandardBorelSpace Ω₀]
    [StandardBorelSpace Ω₁] [MeasurableSpace S] (P₀ : Measure Ω₀) (P₁ : Measure Ω₁) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] [Nonempty Ω₀] [Nonempty Ω₁]
    (J : Measure (Ω₀ × Ω₁)) (g₀ : Ω₀ → S) (g₁ : Ω₁ → S) (ν : Ω₀ × Ω₁ → Measure (Ω₀ × Ω₁)) : Prop where
  prob : ∀ x, IsProbabilityMeasure (ν x)
  same : ∀ᵐ x ∂J, ∀ᵐ y ∂ν x, g₀ y.1 = g₀ x.1 ∧ g₁ y.2 = g₁ x.2
  left : ∀ᵐ x ∂J, (ν x).map Prod.fst ≪ condDistrib id g₀ P₀ (g₀ x.1)
  right : ∀ᵐ x ∂J, (ν x).map Prod.snd ≪ condDistrib id g₁ P₁ (g₁ x.2)
  down : ∀ Q : Set (Ω₀ × Ω₁), (∀ᵐ x ∂J, x ∈ Q) → ∀ᵐ x ∂J, ∀ᵐ y ∂ν x, y ∈ Q
  up : ∀ D : Set (Ω₀ × Ω₁), MeasurableSet D → (∀ᵐ x ∂J, ∀ᵐ y ∂ν x, y ∈ D) → ∀ᵐ x ∂J, x ∈ D

/-- (F) A coupling whose sides determine the records of each other has conditional laws with absolutely
continuous sides. Pure measure theory. -/
def Fibres : Prop := ∀ {Ω₀ Ω₁ S : Type}
  [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [StandardBorelSpace Ω₀] [StandardBorelSpace Ω₁]
  [MeasurableSpace S] [StandardBorelSpace S] [Nonempty Ω₀] [Nonempty Ω₁]
  (P₀ : Measure Ω₀) (P₁ : Measure Ω₁) [IsProbabilityMeasure P₀]
  [IsProbabilityMeasure P₁] (J : Measure (Ω₀ × Ω₁)) [IsProbabilityMeasure J] (g₀ : Ω₀ → S) (g₁ : Ω₁ → S),
  Measurable g₀ → Measurable g₁ → J.map Prod.fst ≪ P₀ → J.map Prod.snd ≪ P₁ →
  (∃ Q : Set (Ω₀ × Ω₁), (∀ᵐ x ∂J, x ∈ Q) ∧ ∀ x ∈ Q, ∀ y ∈ Q, g₀ x.1 = g₀ y.1 ↔ g₁ x.2 = g₁ y.2) →
  ∃ ν, Fibred P₀ P₁ J g₀ g₁ ν

end IGBlueprint.Lib.N11_1FinStpDefs
