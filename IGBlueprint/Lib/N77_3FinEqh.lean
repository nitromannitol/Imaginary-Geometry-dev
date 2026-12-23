import IGBlueprint.Lib.N77_3FinTos

/-!
# Node 77.3: equivalence of the two stopped laws

`eq_half`: step 3, `EqHalf`. The hypotheses of the third clause give those of `Hold.null_iff`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin.Sup
open IGBlueprint.Lib.N7_3Fin (realPt_not_half realPt_mem finish_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {q : ℝ} {B : Ribbon} {G U I : Region} {f : SphereMap} {w v : Word}

namespace Rcv

/-- The entry is not in the receiving set. -/
theorem entry_not (H : Rcv q B G U I f w v) : B.entry ∉ U := fun h => by
  have h1 : B.model.firstTime U = 1 := H.land.2.2
  have h2 : B.model.firstTime U ≤ 0 := N15_3G1Cut.firstTime_le ⟨le_rfl, zero_le_one⟩ (by
    rw [show B.model.run 0 = B.entry from H.val.2.2.2.2.2.1]; exact h)
  linarith

theorem meas (H : Rcv q B G U I f w v) : MeasurableSet I := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  obtain ⟨O, hO, e⟩ := H.rel
  rw [e]; exact (hO.measurableSet.inter H.shut.measurableSet).inter isClosed_frontier.measurableSet

/-- The factor and the agreement of the sums on the flanks. -/
theorem factor (H : Rcv q B G U I f w v) : ∃ φ, Hold B f G φ ∧ FlkEq B φ q w v := by
  obtain ⟨φ, h1, h2⟩ := hold_of H.val H.ends H.sits
  exact ⟨φ, h1, fun s r t hr ht h3 h4 => H.same s r t hr ht h3.2.2 ((h2 _ h3.1 _).2 h4)⟩

/-- The sums far out are above the critical weight. -/
theorem crit_far (H : Rcv q B G U I f w v) : ∃ R, ∀ (s : Side) (r : ℝ), R < r → crit q < w.cum s r := by
  obtain ⟨φ, h1, h2⟩ := H.factor
  obtain ⟨O, hO1, hO, hpO⟩ := _root_.eventually_nhds_iff.1 (flk_near H.val (eventually_sup.1 H.ends.2.1).2)
  obtain ⟨ρ, hρ, h3⟩ := far_small hO hpO
  refine ⟨ρ, fun s r hr => ?_⟩
  have hr0 : 0 < r := hρ.trans hr
  have h4 : realPt (s.sign * r) ∈ Flk B := hO1 _ (h3 (pt_far.2 (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sgn s hr0.le]; exact hr))) (realPt_mem _) (realPt_not_half _)
  obtain ⟨t, ht⟩ := h1.QQ_real (h1.flk_QQ h4)
  have h5 := h1.side H.ends h2 (h1.flk_QQ h4) hr0.le rfl ht
  exact (h2 s r |t| hr0.le (abs_nonneg t) h4 (by rw [← h5]; exact ht)).1

end Rcv

/-- **Step 3.** -/
theorem eq_half (hq : ordinary q) : EqHalf q := by
  intro B G U I f w v H
  obtain ⟨φ, h1, h2⟩ := H.factor
  have key := fun {N : Set Curve} (hN : MeasurableSet N) =>
    h1.null_iff H.ends h2 hq H.hw H.hv H.shut H.disj H.entry_not H.meas hN
  exact ⟨Measure.AbsolutelyContinuous.mk fun N hN h => (key hN).2 h, Measure.AbsolutelyContinuous.mk fun N hN h => (key hN).1 h⟩

end IGBlueprint.Lib.N77_3Fin
