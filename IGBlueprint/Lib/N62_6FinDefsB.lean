import IGBlueprint.Lib.N62_6FinDefs

/-!
# Node 62.6: the two sides of the landing point, as steps

All for the right side: the probes start west of the landing point `x`, and `L v` is the boundary line of 62.6 from the rational point `v`.

* `WestStep`: just west of `x` there are rational `v` such that `L v` runs to `x`, and near `x` this arc is the end of a held stage which
  reads the field of the slit near the western corner. So 62.4 compares it with every incoming stage.
* `EastStep`: such a line goes on beyond `x`, and there it is, near `x`, the start of every stage launched from the eastern corner.
* `MirrorStep`: the rule for the left side from the rule for the right side.
* `CopiesStep`: the second clause of the node (the copies of the chords of 62.5) from the first one.

The compiled assembly is `Lib/N62_6FinAsm.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint

/-- The field of the slit at the angle of the probes, seen from the eastern corner. -/
def slitF (a : Arrival) (b : ℝ) : HField :=
  shift (N62_7Fin.viewed N43_3Fin.flip a .right) (a.cornerShift .right-b)

/-- The weight of the probes on the genuine side. -/
def low (a : Arrival) (b : ℝ) : ℝ := a.forwardWeight .right-b/lam a.k

/-- The place in the half-plane of a point of the chart `E` of the western corner. -/
def fromWest (a : Arrival) (E : EndChart) (ρ : ℝ) : SphereMap :=
  a.place .right ∘ translate (-a.width) ∘ E.inv ρ

/-- The data of an arc of the line from `v` which ends at `x`: the arc runs from the time `t₁` to the time `τ`, and it is the part after
the time `t₀` of the path of the stage `D`, read in the chart `E` of radius `ρ` at the western corner. -/
structure West (a : Arrival) (b : ℝ) (q : ℕ → ℝ) (v : ℝ) (D : HeldStage) (E : EndChart) (ρ t₀ t₁ τ : ℝ) : Prop where
  lt : v < a.x
  off : v ∉ a.b.changes
  weights : terminalWeights D .right (low a b) (b/lam a.k-2)
  life : D.X.life = ⊤
  sector : E.sector ρ .left pole
  field : E.pull a.k ρ D.h = moveField (hCap ρ) (-a.width) 0 (slitF a b)
  probes : ∀ x ∈ Ioo 0 ρ, a.place .right (realPt (-a.width-x)) ∈ realPt '' range q → E.available D .left ρ x
  cont : ContinuousOn (a.place .right ∘ translate (-a.width)) (EndChart.base ρ)
  inj : InjOn (a.place .right ∘ translate (-a.width)) (EndChart.base ρ)
  simple : (probe a .right b v).Simple
  h₀ : t₀ ∈ Ioo (0 : ℝ) 1
  h₁ : 0 < t₁
  h₂ : t₁ < τ
  h₃ : τ < 1
  sub : (D.X.path.part t₀ 1).trace ⊆ E.f '' EndChart.base ρ
  arc : (D.X.path.part t₀ 1).map (fromWest a E ρ) = (probe a .right b v).part t₁ τ
  lands : (probe a .right b v).run τ = realPt a.x

/-- **The arrival from the west.** The stages `D v` are chosen before the sample. -/
def WestStep (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (d : Steps) (z : ℂ) (θ b : ℝ) (h : Ω → HField) (Q : Ω → ℕ → ℝ),
    let a := fun x => (⟨k,θ,d,z,h x⟩ : Arrival)
    IsProbabilityMeasure P → d.valid → z ∈ H → HasLawOn P h d.law → 0 < b → Recovers P (Arrival.record ∘ a) Q →
      ∃ D : ℚ → Ω → HeldStage, (∀ v, heldLaw k P (D v)) ∧
        ∀ᵐ x ∂P, (a x).regularHit → (a x).jumpLaw → -2 < low (a x) b →
          ∀ ε > 0, ∃ v : ℚ, (a x).x-ε < v ∧ ∃ E ρ t₀ t₁ τ, West (a x) b (Q x) v (D v x) E ρ t₀ t₁ τ

/-- **The departure to the east.** -/
def EastStep (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (d : Steps) (z : ℂ) (θ b : ℝ) (h : Ω → HField) (B : Ω → HeldStage),
    let a := fun x => (⟨k,θ,d,z,h x⟩ : Arrival)
    IsProbabilityMeasure P → d.valid → z ∈ H → HasLawOn P h d.law → 0 < b → heldLaw k P B →
      ∀ᵐ x ∂P, (a x).regularHit → (a x).jumpLaw → -2 < low (a x) b →
        (B x).w.cum .right 0 = low (a x) b → (B x).w.cum .left 0 = b/lam k →
        ∀ r (G' : EndChart), G'.sector r .right (pt 0) → G'.pull k r (B x).h = restrictField (hCap r) (slitF (a x) b) →
          ∀ (v : ℚ) q D E ρ t₀ t₁ τ, West (a x) b q v D E ρ t₀ t₁ τ →
            ∃ τ' ∈ Ioo τ 1, ∃ u ∈ Ioo (0 : ℝ) 1, ((B x).X.path.part 0 u).trace ⊆ G'.f '' EndChart.base r ∧
              ContinuousOn ((a x).place .right ∘ G'.inv r) ((B x).X.path.part 0 u).trace ∧
              InjOn ((a x).place .right ∘ G'.inv r) ((B x).X.path.part 0 u).trace ∧
              ((B x).X.path.part 0 u).map ((a x).place .right ∘ G'.inv r) = (probe (a x) .right b v).part τ τ'

/-- **Reflection.** -/
def MirrorStep : Prop :=
  ∀ k ∈ Ioo (2 : ℝ) 4, RuleOn N43_3Fin.flip k {Side.right} → RuleOn N43_3Fin.flip k {Side.left}

/-- **The copies of the chords.** -/
def CopiesStep : Prop :=
  ∀ K : ℝ, narrow K → continuationRule N43_3Fin.flip (dual K) →
    ∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ θ ∈ Icc (π/2) (3*π/2),
      ∀ᵐ g ∂w.field K, let a := outwardArrival K w u θ g
        a.regularHit → throughCopies N43_3Fin.flip N47_2Fin.jointGraph a

end IGBlueprint.Lib.N62_6Fin
