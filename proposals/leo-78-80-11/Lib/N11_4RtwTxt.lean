import IGBlueprint.Lib.N11_4Rdm2DefsA

/-! # Node 11.4: `TwinPart` with the path between the shields (text change)

`OkAtA` asks of the path `u` only that it is a front of the box (`BoxData.front`). Its last patch holds everything near the end, so `u` may run
along the real line there. At an end where a wall has the value 0 the flank runs along the real line too. On a common interval of the path and the flank `MidChord.OK`
says nothing of the reading (`readings₀`), and `clean₀` allows the mark anywhere in it. So two admissible data can have different
readings at one access, and `TwinPartA` fails. The path of a departure never does this: it is a simple path between the shields.

`PathIn` says so. `TwinPartB` has it as a hypothesis, `OkPartB` gives it for the states. `N11_4RtwTop` has the assembly. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rtw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N11_4Rgd (mcd)

variable (k : ℝ) (p : Profile)

/-- The path `u`, read in the strip, is the image of a simple path from `0` into the half plane, by the chart between the shields of `w`. These are
clauses of `Rdm.Departed`. -/
def PathIn (J₀ : Junction) (D₀ : ℝ) (w : Walks) (u : Curve) : Prop :=
  ∃ y : Curve, Stub y ∧ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace = betweenChart (shields w).1 (shields w).2 '' y.trace ∧
    (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish = betweenChart (shields w).1 (shields w).2 y.finish

/-- **P3**: `OkPartA`, and the paths of the states lie between the shields. -/
def OkPartB (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ → ∃ Dm : ℝ,
    ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      ∃ (V : Set (Rec × Curve)) (W : Rec → Walks) (X : Rec × Curve → ChordData), StatesA k p C L D J₀ J₁ D₀ D₁ V W X ∧
        ∀ z ∈ V, PathIn J₀ D₀ (W z.1) z.2

/-- `TwinsA` for paths between the shields. -/
def TwinsB {A : Scheme} (C : Copy A) (L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ a R : ℝ) : Prop :=
  ∀ w ∈ C.wTest p L D, ∀ w' ∈ C.wTest p L D, (recEnds C p L D w).2 = (recEnds C p L D w').2 →
    ∀ (d d' : ChordData) (u m m' : Curve), PathIn J₀ D₀ w u → PathIn J₀ D₀ w' u →
    OkAtA k p J₀ J₁ D₀ D₁ w d u → OkAtA k p J₀ J₁ D₀ D₁ w' d' u →
    (mcd J₀ D₀ D₁ w u d).Arc J₀ J₁ .redraw m → (mcd J₀ D₀ D₁ w' u d').Arc J₀ J₁ .redraw m' →
    C.matchEnds p L D R ((recEnds C p L D w).1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m))
      ((recEnds C p L D w').1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m')) →
    (mcd J₀ D₀ D₁ w u d).key J₀ J₁ .redraw = (mcd J₀ D₀ D₁ w' u d').key J₀ J₁ .redraw ∧
    SameNear J₀ (D₀ - a) (mcd J₀ D₀ D₁ w u d) (mcd J₀ D₀ D₁ w' u d') m m' ∧
    SameNear J₁ (D₁ - a) (mcd J₀ D₀ D₁ w u d) (mcd J₀ D₀ D₁ w' u d') m m'

/-- **P4**: `TwinPartA` for paths between the shields. Deterministic. -/
def TwinPartB (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ → ∃ Dm : ℝ, ∀ a : ℝ, ∀ᶠ R : ℝ in atTop,
    ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → p.clearEnds (D - 2*R) → TwinsB k p C L D J₀ J₁ D₀ D₁ a R

/-- The path of a departure lies between the shields. -/
theorem PathIn.of_departed {J₀ : Junction} {D₀ : ℝ} {w : Walks} {u : Curve} {d : ChordData}
    (h : Rdm.Departed J₀ (redrawData k p (shields w)) D₀ u d) : PathIn J₀ D₀ w u := by
  obtain ⟨-, -, -, -, -, c, t, -, -, -, hs, -, e, e'⟩ := h
  exact ⟨c.segment t, hs, e, e'⟩

end IGBlueprint.Lib.N11_4Rtw
