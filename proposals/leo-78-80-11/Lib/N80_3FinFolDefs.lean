import IGBlueprint.Lib.GaLines79

/-!
# Node 80.3, `FollowStep`: the reference line of the other group as a named hypothesis

`TipLine` is the statement of `IGBlueprint.QLines.tip_lineBefore` (`Lines79`, line 4456), word for word, with all
variables quantified. Its definitions are those of `Lib/GaLines79`, which has the same words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Fol

open IGBlueprint IGBlueprint.QLines

/-- **The reference line at every time**, the statement of `tip_lineBefore`. -/
def TipLine : Prop := ∀ (p : PairParameters) (I : AnnularCut) (_hp : p.good) (_hI : I.marked)
    (_hs : I.separated) (_ht : TipRead I) (x : ℝ) (_hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (_hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L),
    ∀ᵐ y ∂L (refWord p I), ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧
      (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip y.1.W u)) ∧
      (∀ u ≤ τ, ‖radialTip y.1.W u‖ < 1 → 0 < (Pt u).re) ∧ (Pt τ).re = x ∧
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
        ∀ u ≤ τ, 0 < u → 0 < (Pt u).re →
          I.lineBefore p h false (Curve.ofFun fun s => pt (Pt (s.toNNReal * u))) ∧
            Driven I (Curve.ofFun fun s => pt (Pt (s.toNNReal * u)))

end IGBlueprint.Lib.N80_3Fin.Fol
