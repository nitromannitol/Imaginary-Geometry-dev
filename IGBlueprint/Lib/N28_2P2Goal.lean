import IGBlueprint.Lib.N28_2P2Geo
import IGBlueprint.Lib.N28_2P2World
import IGBlueprint.Lib.N28_2P2Def
import IGBlueprint.Lib.N27_4FinOrder

/-!
# Node 28.2, piece P2: the parts of `gate_strands`

`SceneGoal` (a): the plane geometry behind the first contact, for lines which may touch the real segment between
their roots. `StepGoal` (b): from the wedge at a contact to `Behind`. `FamilyGoal` (c): the countable family of
restarts of the strand behind the first contact. `GateGoal` (d): the two lines of a gate have legal words and touch
the real line only between the roots. `gate_strands` follows from the four in `N28_2P2Strands`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

/-- **(a) The plane geometry behind the first contact.** A contact which ends an excursion away from the first line is
the first contact or a landing of the strand after a rational time, and there the wedge and the future are known. -/
def SceneGoal : Prop :=
  ∀ (e : Side) (Γ Δ : ℝ≥0 → ℂ) (xa xb : ℝ) (ψ : ℂ → ℂ) (φ : ℂ → ℝ) (s₀ t₀ : ℝ≥0) (A B : Curve) (w : Word) (a : Stage),
    N27_4Fin.Raw e Γ Δ xa xb ψ φ s₀ t₀ A B w a → (∀ s > 0, Btw e xa xb (Γ s)) → (∀ t > 0, Btw e xa xb (Δ t)) →
    ∀ s t : ℝ≥0, Γ s = Δ t → (∃ r < t, ∀ v ∈ Ioo r t, Δ v ∉ range Γ) →
      (∃ (β : ℂ → ℝ) (s₁ : ℝ≥0) (κ : ℝ≥0 → ℝ≥0),
        N27_4Fin.View e Γ Δ xb (ψ ∘ N27_4Fin.markCoord e A) β a.η s₁ t κ) ∨
      ∃ q : ℚ, N27_4Fin.Lands e.opp (q : ℝ).toNNReal a.η ∧
        ∀ b : Stage, N27_4Fin.Later a (N27_4Fin.nextReal a.η (q : ℝ).toNNReal) b →
          ∃ (β : ℂ → ℝ) (s₁ : ℝ≥0) (κ : ℝ≥0 → ℝ≥0),
            N27_4Fin.View e Γ Δ xb ((ψ ∘ N27_4Fin.markCoord e A) ∘
              N27_4Fin.zipMap a (N27_4Fin.nextReal a.η (q : ℝ).toNNReal)) β b.η s₁ t κ

/-- **(b) From the wedge at a contact to `Behind`.** `A` and `B` are the passages of the first and of the second line,
`b` is the strand behind the contact at the time `t₁` of the second line. -/
def StepGoal : Prop :=
  ∀ (e : Side) (Γ Δ : ℝ≥0 → ℂ) (xb : ℝ) (W : ℂ → ℂ) (α : ℂ → ℝ) (s₁ t₁ : ℝ≥0) (κ : ℝ≥0 → ℝ≥0) (b : Stage)
    (A B : Passage) (τa τb : ℝ → ℝ≥0) (τ : ℝ),
    N27_4Fin.View e Γ Δ xb W α b.η s₁ t₁ κ → Δ 0 = xb → Tendsto (fun s => ‖Γ s‖) atTop atTop →
    b.generated → b.life = ⊤ → b.path.Simple → halfChord b.path →
    N27_4Fin.Rides A Γ ⊤ τa → N27_4Fin.Rides B Δ ⊤ τb → τ ∈ Ioo (0 : ℝ) 1 → τb τ = t₁ →
    Behind (A.earlier 1 ∪ B.earlier τ) B.pos τ W b.path

/-- **(c) The countable family of restarts.** From the strand `a` behind the first contact, independent of the past
`y`, one fresh strand for the first contact and one for every rational time whose first return is a landing. -/
def FamilyGoal : Prop :=
  ∀ (Ω Y : Type) [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P] (k θ m : ℝ)
    (e : Side) (h : Ω → HField) (E : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (a : Ω → Stage) (y : Ω → Y)
    (F : Y → ℂ → ℂ) (β : Y → ℂ → ℝ),
    flowing k → -2 < m → NullMeasurableSet E P → (∀ᵐ ω ∂P, ω ∈ E → N27_4Fin.Plate (W ω) (α ω)) →
    Past P k θ m e h E W α a y F β →
    ∃ (Z : Type) (_ : MeasurableSpace Z) (E' : ℕ → Set Ω) (z : ℕ → Ω → Z) (f : ℕ → Z → ℂ → ℂ) (γ : ℕ → Z → ℂ → ℝ)
      (x : ℕ → Ω → Curve × HField),
      (∀ i, Fresh P k m e.opp (θ * chi k) h (E' i) (z i) (f i) (γ i) (x i)) ∧
      ∀ᵐ ω ∂P, ω ∈ E →
        (∃ i, ω ∈ E' i ∧ EqOn (f i (z i ω)) (W ω) (closure H) ∧ (x i ω).1 = (a ω).path) ∧
        ∀ q : ℚ, N27_4Fin.Lands e.opp (q : ℝ).toNNReal (a ω).η →
          ∃ i, ω ∈ E' i ∧
            EqOn (f i (z i ω)) (W ω ∘ N27_4Fin.zipMap (a ω) (N27_4Fin.nextReal (a ω).η (q : ℝ).toNNReal)) (closure H) ∧
            (x i ω).1 = (a ω).liftedFuture (N27_4Fin.nextReal (a ω).η (q : ℝ).toNNReal)

/-- **(d) The lines of a gate.** Both words are legal, and the lines touch the real line only strictly between the
two roots. -/
def GateGoal : Prop :=
  ∀ (k α β : ℝ) (e : Side), flowing k → (gateOf k 0 e.sign α β).ordered k e →
    ((gateOf k 0 e.sign α β).steps.word k 0 α).legal ∧ ((gateOf k 0 e.sign α β).steps.word k e.sign β).legal ∧
    ∀ (Γ Δ : HField → ℝ≥0 → ℂ) (ζ ξ : HField → ℝ≥0∞),
      N27_4Fin.OrderedLines k e (gateOf k 0 e.sign α β) Γ Δ ζ ξ →
      ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
        (∀ s > 0, Btw e 0 e.sign (Γ h s)) ∧ ∀ t > 0, Btw e 0 e.sign (Δ h t)

end IGBlueprint.Lib.N28_2P2
