import IGBlueprint.Lib.N72_6FinRghB
import IGBlueprint.Lib.N72_6FinGraH

/-!
# Node 72.6, `RoughStep`: the turned path has no piece on a simple arc

`rest_radial`: at a fixed time the rest of the radial path of a legal word has no short early piece on a simple arc (Markov property and `rw_radial`).
`rough_radial`: so the path has no piece on a simple arc, and the path turned by `π` has none. `4 < K`, any drift, any legal word of total weight above `-2`.
`rough_cone`: the same for the marked law of the cone, for every total weight above `-2`; no upper bound is needed. `roughStep`: the part of `GraphStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N64_8Fin (RW Rough qt TT um_TT qt_iff meas_qt giv_um rw_rot rough_of_rest)
open IGBlueprint.Lib.N35_2Fin (exists_cls ae_good)

namespace Rgh

variable {K : ℝ} {a : CircleWord}

/-- **The rest of the path after a fixed time.** -/
theorem rest_radial (hK : 4 < K) (μ : ℝ) (ha : a.legal) (t : ℝ≥0) : ∀ᵐ r ∂radial K μ a, qt (r.rest t).W ∈ TT := by
  have hK0 : 0 < K := by linarith
  obtain ⟨ε, hε, hc⟩ := exists_cls ha
  have hgd := ae_good (μ := μ) hK0 hε hc
  have hP : IsProbabilityMeasure (radial K μ a) := N35_2Fin.isProb hK0 hc
  have hG := N21_1Pair.radialMarkov_given_all (μ := μ) hK0 ha.1 (fun _ => t) (N35_2Fin.recordStop_const t)
  rw [Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [hgd] with r hr
    show (t : ℝ≥0∞) < r.life
    rw [hr.1.life]; exact ENNReal.coe_lt_top)] at hG
  have e := hG.1.ae_eq_mk
  have : Nonempty Radial := ⟨⟨fun _ => 0, fun _ _ => 0, 0⟩⟩
  have h1 := giv_um (N27_1Fin.given_congr hG e) hG.1.measurable_mk MeasurableSet.univ meas_dr um_TT (by
    filter_upwards [e, hgd] with r h2 h3 _
    rw [← h2]
    exact rw_radial hK μ (N24_2Fin.legal_of_cls hε (h3.1.cut t)))
  exact h1.mono fun r h => h (mem_univ _)

/-- **No piece of the radial path of a legal word is on a simple arc**, and none of the path turned by `π`. -/
theorem rough_radial (hK : 4 < K) (μ : ℝ) (ha : a.legal) (ht : -2 < a.total) :
    ∀ᵐ r ∂radial K μ a, Whole r ∧ AllGen r.W ∧ Rough r ∧ Rough (Gra.tr r) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨ε, hε, hc⟩ := exists_cls ha
  filter_upwards [ae_good (μ := μ) hK0 hε hc, N21_1Pair.ae_radialValidityEvent (μ := μ) hK0 ha.1, N35_4FinRad.ae_fine (μ := μ) hK0 ha ht,
    ae_all_iff.2 fun s : ℚ => rest_radial hK μ ha (s : ℝ).toNNReal] with r ⟨h1, _⟩ h2 h3 h4
  have hA : AllGen r.W := N40_2Cor.allGen_of_event h1.life ⟨h1.contW, h1.contV⟩ h2
  have hw : Whole r := N72_2Fin.fine_whole h3
  have key : ∀ p q : ℝ≥0, p < q → ∃ T, p ≤ T ∧ T < q ∧ RW (RadSew.shiftW r.W T) := fun p q hpq => by
    obtain ⟨s, h5, h6⟩ := exists_rat_btwn (show (p:ℝ) < q from hpq)
    refine ⟨(s:ℝ).toNNReal, NNReal.le_toNNReal_of_coe_le h5.le, (Real.toNNReal_lt_iff_lt_coe (p.coe_nonneg.trans h5.le)).2 h6, ?_⟩
    have hB := N28_1Fin.allGen_shift hA (s:ℝ).toNNReal
    exact (qt_iff hB.cont hB.gen0 (hA.tip _)).1 (h4 s)
  refine ⟨hw, hA, rough_of_rest hw hA key, rough_of_rest (Gra.tr_whole hw hA) (Gra.tr_gen hA) fun p q hpq => ?_⟩
  obtain ⟨T, h5, h6, h7⟩ := key p q hpq
  exact ⟨T, h5, h6, rw_rot (N28_1Fin.allGen_shift hA T) (hA.tip T) π h7⟩

/-- **The marked law of the cone**, with no upper bound on the total weight: also for the case `avoid p.K ≤ p.c` of 72.1. -/
theorem rough_cone {p : ConeProfile} (hp : p.good) (hc : -2 < p.c) : ∀ᵐ x ∂markedLaw p, Rough x.1 ∧ Rough (Gra.tr x.1) :=
  (N72_2Fin.ae_of_radial hp (rough_radial hp.1 (N72_2Fin.drift p) (N72_2Fin.marked_legal hp hc) (by
    rw [N72_2Fin.marked_total]; exact hc))).mono fun _ h => h.2.2

end Rgh

/-- **`RoughStep`**: the turned path has no piece on a simple arc. -/
theorem Gra.roughStep : Gra.RoughStep := fun _ hp => (Rgh.rough_cone hp.1 (N72_3Fin.low hp)).mono fun _ h => h.2

end IGBlueprint.Lib.N72_6Fin
