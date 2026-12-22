import IGBlueprint.Lib.ExtWangWuLevelSeeds
import IGBlueprint.Lib.ExtWangWuLevelSides
import IGBlueprint.Lib.ExtWangWuLevelField

/-! # Three seed lines of one field

The middle line of three seed lines, read in the chart of the chamber of the outer two, with its
law and its pathwise description. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint
open QuantumZipper (Hbar chiC)
open InteractingSLE InteractingSLE.WangWu InteractingSLE.Sec7
open InteractingSLE.Sec7.Lemma71K InteractingSLE.Sec7.Lemma71O
open InteractingSLE.Sec7.Lemma71I (IsSimpleProper NoCommonArc realPath arcRange_realPath)
open InteractingSLE.Sec7.Lemma71E (shiftLift)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem flowField_eq_shift (u : ℝ) (h : HField) : Exist.flowField 0 u h = shift h u := by
  ext φ
  rw [Prop74B.flowField_zero_apply]
  exact (N25_2Pin.shift_apply h u φ).symm

omit [IsProbabilityMeasure P] in
theorem pathOf_congr {q : ℝ} {w : Word} {h h' : Ω → HField} {X X' : Ω → Curve}
    (hX : PathOf q w P h X) (hh : ∀ᵐ ω ∂P, h ω = h' ω) (hXX : ∀ᵐ ω ∂P, X ω = X' ω) :
    PathOf q w P h' X' := by
  have he : (fun ω => (X ω, h ω)) =ᵐ[P] fun ω => (X' ω, h' ω) := by
    filter_upwards [hh, hXX] with ω h1 h2
    rw [h1, h2]
  exact ⟨hX.1.congr he, by rw [← Measure.map_congr he]; exact hX.2⟩

/-- The wall pair of two seed lines. -/
def walls (ζβ ζα : Ω → ℝ≥0∞) (Wβ Wα : ℝ≥0 → Ω → ℝ) (ω : Ω) : WallPair :=
  toWallPair (seedCurve ζβ Wβ ω) (seedCurve ζα Wα ω)

/-- **The middle of three seed lines in the chamber chart.** -/
theorem chamber_of_triple {h : Ω → HField} {rL rR uα uγ uβ : ℝ} (hh : TwoSeed P h rL rR)
    (h1 : uα < uγ) (h2 : uγ < uβ) (hL : 0 ≤ rL - uβ / wwLambda) (hR : 0 ≤ rR + uα / wwLambda)
    {ζα ζγ ζβ : Ω → ℝ≥0∞} {Wα Wγ Wβ : ℝ≥0 → Ω → ℝ} (hα : SeedOf P h rL rR uα ζα Wα)
    (hγ : SeedOf P h rL rR uγ ζγ Wγ) (hβ : SeedOf P h rL rR uβ ζβ Wβ)
    {e : ℕ → ℂ} {Cw : WallPair → Set ℂ} {Np : WallPair → ℕ} {Nx Ny : ℕ → WallPair → ℕ}
    {cw : WallPair → Chart} (hW : IsWallPairChart e Cw Np Nx Ny cw) :
    ∃ η : Ω → ℝ≥0 → ℂ,
      PathOf 4 (Word.adjacent ((uβ - uγ) / wwLambda - 2) ((uγ - uα) / wwLambda - 2)) P
        (fun ω => shift (pull (land (cw (walls ζβ ζα Wβ Wα ω))) (h ω)) uγ)
        (fun ω => completedTrace (η ω) ⊤) ∧
      ∀ᵐ ω ∂P, ChamberAt (seedCurve ζβ Wβ ω) (seedCurve ζα Wα ω) (seedCurve ζγ Wγ ω)
          (Cw (walls ζβ ζα Wβ Wα ω)) (cw (walls ζβ ζα Wβ Wα ω)) (η ω) ∧
        LeftOf (seedCurve ζβ Wβ ω) (seedCurve ζγ Wγ ω) ∧
        LeftOf (seedCurve ζγ Wγ ω) (seedCurve ζα Wα ω) ∧
        NoCommonArc (seedCurve ζγ Wγ ω) (seedCurve ζα Wα ω) ∧
        NoCommonArc (seedCurve ζγ Wγ ω) (seedCurve ζβ Wβ ω) := by
  obtain ⟨u₀, β, α, γ, hS, hae⟩ := exists_triple hh h1 h2 hL hR hα hγ hβ
  obtain ⟨η, hη, hch⟩ := exists_chamberPath hS hW
  have hT : SeedThree.IsThreeLineSpace P (fun ω => Exist.flowField 0 uγ (h ω)) u₀ β α γ :=
    hS.2.2.2.2.2.2.1
  have hTae := hT.2.2.2.2.2.2
  have hconf : ∀ x, (cw x).IsConformal := hW.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨η, ?_, ?_⟩
  · have hw : Word.adjacent ((uβ - uγ) / wwLambda - 2) (-(uα - uγ) / wwLambda - 2) =
        Word.adjacent ((uβ - uγ) / wwLambda - 2) ((uγ - uα) / wwLambda - 2) := by rw [neg_sub]
    rw [hw] at hη
    refine pathOf_congr hη ?_ (Eventually.of_forall fun ω => rfl)
    filter_upwards [hch, hae] with ω h3 h4
    have hr := h3.reads.1
    obtain ⟨a, b, Ψ, γ', κ, e', hP, -⟩ := h3
    rw [chartField_eq_pull (hconf _) hP.frame, flowField_eq_shift,
      pull_shift hr.conf.1 hr.conf.2.injOn fun z hz => ?_]
    · rw [h4.1, h4.2.1]; rfl
    · have := hr.conf.2.mapsTo hz
      exact hP.frame.subset_H this
  · filter_upwards [hch, hae, hTae] with ω h3 h4 h5
    obtain ⟨-, -, -, -, hord, hn1, hn2⟩ := h5
    have o1 := hord.middle_left
    have o2 := hord.right_middle
    simp only [arcRange_realPath] at o1 o2
    rw [h4.1, h4.2.1, h4.2.2] at h3
    rw [h4.1, h4.2.2] at o1 hn2
    rw [h4.2.1, h4.2.2] at o2 hn1
    exact ⟨h3, o1, o2, hn1, hn2⟩

end IGBlueprint.Lib.ExtWangWuLevel
