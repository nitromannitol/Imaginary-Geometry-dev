import IGBlueprint.Lib.N79_1FedPsdPts

/-!
# `RawDoor` of node 79.1: the repaired text

`N79_1FedPsd.RawDoor` is false. A door fixes the branch of the argument of `Θ'` only up to `2πn`, and the field read with a wrong branch has the constant
`v - 2πnχ` in place of `v`; its lines of angle 0 are not the line `L`. For `q ≤ 2` there is then no fine height at all, because `2πχ ≥ 2λ` and `|v| < λ`. Also the
line `L` of angle `θ₁ ≠ 0` is not a line of angle 0 of the field in the door.

Repair: `L` has the angle 0 (this is the only use), and some turn of the door is right. `RawTurn` is for all steps, `RawFlat` for steps with one constant.
In `RawFlat` every ready word is legal, so node 5.3 applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRwd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)

/-- The same chart with the branch of the argument which is `n` turns higher. -/
def turn (n : ℤ) (d : Door) : Door := { d with α := fun z => d.α z + n * (2 * π) }

/-- **For some branch of the argument, `L` is in the door near each contact with the wall a line of the field with constant data.** -/
def TurnGood (q : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (b : Steps) (x θ o ρ : ℝ) (d : Door) (h : HField) : Prop :=
  d.On (wallOf (b.line q x θ h) o ρ) o ρ → ∀ τ ∈ Ioo (0:ℝ) 1, d.At id (b.line q x 0 h) τ →
    ∃ n : ℤ, let g := (turn n d).read (chi q) h
      ∃ y : ℚ, d.Fine q (V d.c d.ε g) y ∧
        ∃ O ∈ 𝓝 ((b.line q x 0 h).run τ), ∀ w ∈ O, w ∈ (b.line q x 0 h).trace ↔ w ∈ (turn n d).trail q (V d.c d.ε g) y g

/-- The law of the line of angle 0 given the line of angle `θ`, for the steps `b`. -/
def RawFor (q : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (b : Steps) : Prop :=
  ∀ x θ : ℝ, θ ≠ 0 → (b.word q x 0).ready → (b.word q x θ).ready → ∀ (o ρ : ℚ), 0 < ρ → ∀ D : (ℕ → ℝ) → Door, ∀ [IsFiniteMeasure b.law],
    Wallwise b.law (fun h => code (wallOf (b.line q x θ h) o ρ)) fun κ h => TurnGood q V b x θ o ρ (D κ) h

/-- **The repaired part, for all steps.** -/
def RawTurn : Prop := ∀ q : ℝ, flowing q → ∀ V, Reader V → ∀ b : Steps, b.valid → RawFor q V b

/-- The steps have one constant. -/
def Const (b : Steps) : Prop := ∃ v : ℝ, ∀ x ∉ b.changes, b.value x = v

/-- **The repaired part, for steps with one constant.** -/
def RawFlat : Prop := ∀ q : ℝ, flowing q → ∀ V, Reader V → ∀ b : Steps, b.valid → Const b → RawFor q V b

theorem rawFlat_of_turn (h : RawTurn) : RawFlat := fun q hq V hV b hb _ => h q hq V hV b hb

/-- The turned door is a door. -/
theorem on_turn {d : Door} {K : Set ℂ} {o ρ : ℝ} (h : d.On K o ρ) (n : ℤ) : (turn n d).On K o ρ where
  pos := h.pos
  cont := h.cont
  inj := h.inj
  diff := h.diff
  lift := by
    refine ⟨h.lift.1.add continuousOn_const, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := h.lift.2 z hz
    refine ⟨h1, h2.trans ?_⟩
    congr 1
    show cis (d.α z) = cis (d.α z + n * (2 * π))
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩
  wall := h.wall
  room := h.room

end IGBlueprint.Lib.N79_1FedRwd
