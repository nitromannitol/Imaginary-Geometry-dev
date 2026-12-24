import IGBlueprint.Lib.S2_N11_4MiddleCut
import IGBlueprint.Lib.N11_4BorelChart

/-!
# Node 11.4: the chart of the alternative chord of the middle comparison

The chart is taken in the coordinates of the box at the other end.  Its region is the component of
the complement of `midCut` at the point `1` of that box; it sends `0` to the recorded tip, `1` to the
first end on one side of the completion, and infinity to the other end.  Both ends are fixed by the
dilations, so only the tip depends on the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4

local instance : BorelSpace Sph := ⟨rfl⟩

/-- What the alternative chord may depend on, as in `MidChord.record`. -/
abbrev MidRec := (ℝ × ℝ) × Key

/-- The height which moves the physical picture to the box at the other end. -/
def midS (J₁ : Junction) (κ : Shape) (z : MidRec) : ℝ :=
  -(J₁.e.sign * (z.1.2 + (J₁.box κ).off))

/-- The height which moves the first box picture to the box at the other end. -/
def midT (J₀ J₁ : Junction) (κ : Shape) (z : MidRec) : ℝ :=
  J₀.e.sign * (z.1.1 + (J₀.box κ).off) + midS J₁ κ z

/-- The set cut out for the record, seen from the box at the other end. -/
def midK (J₀ J₁ : Junction) (κ : Shape) (R : Curve) (z : MidRec) : Set Sph :=
  midCut (J₀.box κ).F.box R (midS J₁ κ z) (midT J₀ J₁ κ z) z.2

/-- The recorded tip, seen from the box at the other end. -/
def midTip (J₀ J₁ : Junction) (κ : Shape) (z : MidRec) : Sph :=
  dilation (Real.exp (midT J₀ J₁ κ z)) z.2.2.finish

/-- The point at which the region is taken. -/
def midBasePoint (J₁ : Junction) (κ : Shape) : ℂ := value ((J₁.box κ).F.box.F 1)

theorem measurable_midS (J₁ : Junction) (κ : Shape) : Measurable (midS J₁ κ) :=
  (((measurable_snd.comp measurable_fst).add_const _).const_mul _).neg

theorem measurable_midT (J₀ J₁ : Junction) (κ : Shape) : Measurable (midT J₀ J₁ κ) :=
  (((measurable_fst.comp measurable_fst).add_const _).const_mul _).add (measurable_midS J₁ κ)

theorem measurable_midTip (J₀ J₁ : Junction) (κ : Shape) : Measurable (midTip J₀ J₁ κ) := by
  have h : Measurable fun z : MidRec => (midT J₀ J₁ κ z, z.2.2.finish) :=
    (measurable_midT J₀ J₁ κ).prodMk
      (N1_1.measurable_finish.comp (measurable_snd.comp measurable_snd))
  exact continuous_dilation_exp.measurable.comp h

/-- The chart of the alternative chord, seen from the box at the other end: it is Borel in the
record, and normal wherever a normal chart exists and is the only one. -/
theorem exists_midChart (J₀ J₁ : Junction) (κ : Shape) (R : Curve)
    (hB : (J₀.box κ).F.box.valid) :
    ∃ Φ : MidRec → SphereMap, (Measurable fun x : MidRec × Sph => Φ x.1 x.2) ∧
      ∀ z, let U := Lib.N11_4BorelChart.region (midK J₀ J₁ κ R z) (midBasePoint J₁ κ)
        let N := Lib.N11_4BorelChart.Normal U (midTip J₀ J₁ κ z) (J₀.e.turn (pt 0))
          (J₁.e.turn (pt 0))
        (∃ f, N f) → (∀ f g, N f → N g → EqOn f g (closure half)) → N (Φ z) := by
  exact Lib.N11_4BorelChart.exists_borel_chart (midK J₀ J₁ κ R)
    (fun z => isClosed_midCut hB _ _ _ _)
    (fun V hV => measurableSet_midCut_meets hB R (measurable_midS J₁ κ)
      (measurable_midT J₀ J₁ κ) measurable_snd hV)
    (midBasePoint J₁ κ) (midTip J₀ J₁ κ) (fun _ => J₀.e.turn (pt 0))
    (fun _ => J₁.e.turn (pt 0)) (measurable_midTip J₀ J₁ κ) measurable_const measurable_const

end Lib.N11_4F
end IGBlueprint
