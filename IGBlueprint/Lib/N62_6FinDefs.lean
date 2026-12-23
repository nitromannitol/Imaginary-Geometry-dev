import IGBlueprint.Lib.Stm62_4
import IGBlueprint.S62TerminalData
import IGBlueprint.Lib.N62_7FinDefs
import IGBlueprint.Lib.N62_8FinDefs

/-!
# Node 62.6: the statement, and the main steps

As in `N62_7FinDefs`, the definitions which read the mirrored field `F` or the graph `G` are repeated with these two as parameters.
`Goal62_6` is the statement. The steps for the right side (`west` of the landing point `x` is where the probes start):

* `MergeStep`: from rational points `v` just west of `x` the boundary line with the angle of the ray itself runs into the ray, near `x`.
  So near `x` the ray is a piece of this line.
* `PairStep`: in the reference field with one constant height, the line `T` and the lower line `L` (angle less by `b / chi`): `L` passes
  through every point where `T` lands on the right, before it `L` is the graph of the field in the last pocket of `T`, and after it the
  graph of the field restarted at the landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint

/-! ### The definitions of 62.6 with a free mirrored field and a free graph -/

/-- `throughJoint`. -/
def throughJoint (A B Y : Curve) :=
  A.finish = B.start ∧
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      ((A.part t 1).join (B.part 0 v)).subarc Y

/-- `Arrival.probe`. -/
def probe (a : Arrival) (s : Side) (b y : ℝ) :=
  let c := a.cornerShift s - s.sign*b
  a.b.line a.k y (a.θ+c/chi a.k) a.h

/-- `Arrival.witness`. -/
def witness (a : Arrival) (s : Side) (b : ℝ) (A B : Curve) :=
  ∀ ε > 0, ∃ y : ℚ, s.sign*(a.x-y) ∈ Ioo 0 ε ∧ (y : ℝ) ∉ a.b.changes ∧
    throughJoint A B (probe a s b y)

section Param

variable (F : HField → HField) (G : (ℝ × Word) × HField → Curve)

/-- `Arrival.throughCopies`. -/
def throughCopies (a : Arrival) :=
  ∀ j, 1 ≤ j → j ≤ a.turns →
    let b := j*period a.k
    let e := a.forwardWeight a.chosen
    e-b/lam a.k ∈ Ioo (-2) (avoid a.k) ∧
    a.chosen.sign*a.cornerShift a.chosen-b = a.tilt j ∧
    witness a a.chosen b (N62_7Fin.copy F G a (j-1)) (N62_7Fin.copy F G a j) ∧
    (j = a.turns → a.cornerShift a.chosen-a.chosen.sign*b = 0)

/-- `Arrival.fitsJoint`. -/
def fitsJoint (a : Arrival) (s : Side) (b r : ℝ) (A B : HeldStage)
    (F' G' : EndChart) (Q : ℕ → ℝ) :=
  let g := a.forwardWeight s-b/lam a.k
  let h := shift (N62_7Fin.viewed F a s) (s.sign*a.cornerShift s-b)
  let y := -a.width
  a.regularHit ∧ a.jumpLaw ∧ 0 < b ∧ -2 < g ∧
    terminalWeights A .right g (b/lam a.k-2) ∧ A.X.life = ⊤ ∧
    B.w.cum .right 0 = g ∧ B.w.cum .left 0 = b/lam a.k ∧
    F'.sector r .left pole ∧ G'.sector r .right (pt 0) ∧
    F'.pull a.k r A.h = moveField (hCap r) y 0 h ∧
    G'.pull a.k r B.h = restrictField (hCap r) h ∧
    Ioo 0 r ⊆ closure {x | F'.available A .left r x ∧
      a.place s (realPt (y-x)) ∈ realPt '' range Q}

end Param

/-- `Arrival.localWitness`. -/
def localWitness (a : Arrival) (s : Side) (b r : ℝ) (A B : HeldStage)
    (F' G' : EndChart) :=
  ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
    let X := A.X.path.part t 1
    let Y := B.X.path.part 0 v
    F'.carries A r X ∧ G'.carries B r Y ∧
    witness a s b (X.map (a.place s ∘ translate (-a.width) ∘ F'.inv r))
      (Y.map (a.place s ∘ G'.inv r))

/-- `continuationRule`, for the sides in `D`. -/
def RuleOn (F : HField → HField) (k : ℝ) (D : Set Side) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (d : Steps) (z : ℂ) (θ b : ℝ)
    (h : Ω → HField) (A B : Ω → HeldStage) (Q : Ω → ℕ → ℝ), ∀ s ∈ D,
    let a := fun x => (⟨k,θ,d,z,h x⟩ : Arrival)
    IsProbabilityMeasure P → d.valid → z ∈ H → HasLawOn P h d.law →
      heldLaw k P A → heldLaw k P B → Recovers P (Arrival.record ∘ a) Q →
      ∀ᵐ x ∂P, ∀ r F' G', fitsJoint F (a x) s b r (A x) (B x) F' G' (Q x) →
        localWitness (a x) s b r (A x) (B x) F' G'

/-- `continuationRule`. -/
def continuationRule (F : HField → HField) (k : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (d : Steps) (z : ℂ) (θ b : ℝ)
    (h : Ω → HField) (A B : Ω → HeldStage) (Q : Ω → ℕ → ℝ) (s : Side),
    let a := fun x => (⟨k,θ,d,z,h x⟩ : Arrival)
    IsProbabilityMeasure P → d.valid → z ∈ H → HasLawOn P h d.law →
      heldLaw k P A → heldLaw k P B → Recovers P (Arrival.record ∘ a) Q →
      ∀ᵐ x ∂P, ∀ r F' G', fitsJoint F (a x) s b r (A x) (B x) F' G' (Q x) →
        localWitness (a x) s b r (A x) (B x) F' G'

/-- The text of 62.6. -/
def Statement (F : HField → HField) (G : (ℝ × Word) × HField → Curve) : Prop :=
  ∀ (K : ℝ) (_hK : narrow K),
    continuationRule F (dual K) ∧
    ∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ θ ∈ Icc (π/2) (3*π/2),
      ∀ᵐ g ∂w.field K, let a := outwardArrival K w u θ g
        a.regularHit → throughCopies F G a

/-- **Node 62.6**. -/
def Goal62_6 : Prop := Statement N43_3Fin.flip N47_2Fin.jointGraph

/-- The frozen statement of 62.4. It is proved in the other repository. -/
def Open62_4 : Prop := IGBlueprint.Lib.Stm.n62_4

theorem rule_of_sides {F : HField → HField} {k : ℝ} (h : RuleOn F k univ) : continuationRule F k := by
  intro Ω _ P d z θ b g A B Q s
  exact h P d z θ b g A B Q s (mem_univ s)

/-! ### The ray near its landing point is a piece of a boundary line -/

/-- The boundary line from `v` with the angle of the ray (up to a multiple of `2 * π`), for the right side. -/
def upper (a : Arrival) (v : ℝ) : Curve := probe a .right 0 v

/-- From the real point `v`, nearer than `ε` to `x` on its west side, the line `upper` runs, nearer than `ε` to `x`, into the ray, and
follows it to `x`. -/
structure Merged (a : Arrival) (ε v : ℝ) (σ τ t : ℝ) : Prop where
  near : v ∈ Ioo (a.x-ε) a.x
  start : 0 < σ
  lt : σ < τ
  stop : τ < 1
  time : t ∈ Ioo (0 : ℝ) 1
  inj : InjOn (upper a v).run (Icc 0 τ)
  tail : (upper a v).part σ τ = a.stem.part t 1
  off : Disjoint ((upper a v).run '' Ico 0 σ) a.stem.trace
  ball : ∀ u ∈ Icc 0 τ, ∃ y : ℂ, (upper a v).run u = pt y ∧ dist y a.x < ε

/-- **The ray runs along boundary lines just before it lands.** -/
def MergeStep (k : ℝ) : Prop :=
  ∀ (d : Steps) (z : ℂ) (θ : ℝ), d.valid → z ∈ H → ∀ᵐ h ∂d.law, let a : Arrival := ⟨k,θ,d,z,h⟩
    a.regularHit → a.jumpLaw → -2 < a.forwardWeight .right → ∀ ε > 0, ∃ v : ℚ, ∃ σ τ t, Merged a ε v σ τ t

end IGBlueprint.Lib.N62_6Fin
