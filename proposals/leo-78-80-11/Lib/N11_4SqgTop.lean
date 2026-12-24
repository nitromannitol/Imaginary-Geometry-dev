import IGBlueprint.Lib.N11_4SqgRoot
import IGBlueprint.Lib.N11_4SqgRef

/-! # Node 11.4, the middle of a walk: `GateStep` from the parts of `N11_4SqgDefs`

`GateStepP` has the words of `GateStep` with `Placed` in place of `Gates`; the two differ only in `recW`, which must contain `rayNear` (text change 5 in F114T5.md).
When `recW` in `N11_4ScwPar` is changed, `RayKnown` is `fun _ _ => Subset.rfl`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open Strand (Based)

/-- **W1 in the words of `Placed`.** -/
def GateStepP (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ δ H Dm : ℝ, 0 < δ ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ g, Placed Φ N₀ B₀ δ H g

/-- The records know the wall in the windows of the boxed ends. -/
def RayKnown : Prop := ∀ {A : Scheme} (Φ : Strand A) (z : Pt), (if Φ.i then wal Φ z.y else (Φ.seen z.y).1.trace) ∪ rayNear Φ ⊆ recW Φ z

theorem gateStep_of_placed {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hr : RayKnown) (h : GateStepP Adm i k p) :
    GateStep Adm i k p := by
  filter_upwards [h] with L h A hA J₀ J₁ b₀ b₁ s N₀ B₀
  obtain ⟨δ, H, Dm, hd, h⟩ := h A hA J₀ J₁ b₀ b₁ s N₀ B₀
  refine ⟨δ, H, Dm, hd, fun C D D₀ D₁ ok => ?_⟩
  obtain ⟨g, X⟩ := h C D D₀ D₁ ok
  exact ⟨g, { meas := X.meas, fit := X.fit, apart := X.apart, sealed := X.sealed, moved := X.moved, way := X.way, known := X.known,
              onRec := fun z hz hi j ha p hp h => ⟨(X.recs z hz hi j ha p hp h).x, (X.recs z hz hi j ha p hp h).p,
                fun q => ((X.recs z hz hi j ha p hp h).w q).imp (fun w => hr _ z w) id⟩ }⟩

/-- **The three gates from the eleven parts.** -/
theorem gateStepP_parts {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (r1 : ChartStep) (r2 : CoverStep) (r3 : RoomStep) (r4 : PickStep)
    (s1 : SetStepA Adm i k p) (s2 : SetStepB Adm i k p) (t0 : WindowStep) (t1 : CrossStep) (t2 : FitStep) (t3 : ApartStep) (t4 : SealStep) :
    GateStepP Adm i k p :=
  placed_of (refStep_of r1 r2 r3 r4) t0 s1 s2 t1 t2 t3 t4

/-- **`GateStep` from the eleven parts.** -/
theorem gateStep_parts {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hr : RayKnown) (r1 : ChartStep) (r2 : CoverStep) (r3 : RoomStep)
    (r4 : PickStep) (s1 : SetStepA Adm i k p) (s2 : SetStepB Adm i k p) (t0 : WindowStep) (t1 : CrossStep) (t2 : FitStep) (t3 : ApartStep) (t4 : SealStep) :
    GateStep Adm i k p :=
  gateStep_of_placed hr (gateStepP_parts r1 r2 r3 r4 s1 s2 t0 t1 t2 t3 t4)

end IGBlueprint.Lib.N11_4Sqg
