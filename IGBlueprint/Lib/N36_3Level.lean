import IGBlueprint.Lib.N36_3CutMatch
import IGBlueprint.Lib.N36_3CutStop
import IGBlueprint.Lib.N35_3FinStoTop

/-!
# Node 36.3: levels of the gap at which no point is cut off

The branch to `z 0` may cut off a point `z q` while its gap is strictly inside the circle. For the
restart at the first time the gap reaches `b` one needs that this does not happen exactly at that
time. For a fixed point only countably many levels can have positive probability, since the gap at
the time the point leaves the domain is one random variable. So there are good levels arbitrarily
close to zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneStrong
open IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N35_3.Reb
open InteractingSLE.Sec2.Assembly (PCode enc)

/-- The times at which `a` is outside the domain of the driver read from `r`. -/
def outTimes (a : ℂ) (r : Radial) : Set ℝ≥0 :=
  {s | a ∉ radialDomain (decodeAngle (enc r.W)) s}

/-- The first time at which `a` is outside the domain. -/
def exitTime (a : ℂ) (r : Radial) : ℝ≥0 := (⨅ s ∈ outTimes a r, (s : ℝ≥0∞)).toNNReal

/-- The gap of mark `i` at the time `a` leaves the domain. -/
def exitGap (a : ℂ) (i : ℕ) (r : Radial) : ℝ :=
  decodeAngle (enc r.W) (exitTime a r) + fullTurn - decodeAngle (enc (r.V i)) (exitTime a r)

private theorem measurableSet_out (a : ℂ) (s : ℝ≥0) :
    MeasurableSet {r : Radial | s ∈ outTimes a r} := by
  have h : Measurable fun r : Radial => ((enc r.W, s, a) : DiskFlowInput) :=
    (measurable_enc.comp (Measurable.of_eval RadTransfer.measurable_W)).prodMk measurable_const
  exact (h measurableSet_diskSurvives).compl

private theorem out_mono {a : ℂ} {r : Radial} (hr : Continuous r.W) (hf : Full r) {s t : ℝ≥0}
    (hs : s ∈ outTimes a r) (hst : s ≤ t) : t ∈ outTimes a r := by
  unfold outTimes at hs ⊢
  simp only [decodeAngle_enc hr, mem_setOf_eq] at hs ⊢
  exact fun h => hs (dom_le h hst)

theorem measurable_exitGap (a : ℂ) (i : ℕ) (hm : Measurable fun r : Radial => exitTime a r) :
    Measurable (exitGap a i) := by
  have hW : Measurable fun r : Radial => enc r.W :=
    measurable_enc.comp (Measurable.of_eval RadTransfer.measurable_W)
  have hV : Measurable fun r : Radial => enc (r.V i) :=
    measurable_enc.comp (Measurable.of_eval (RadTransfer.measurable_V i))
  have h1 : Measurable fun r : Radial => decodeAngle (enc r.W) (exitTime a r) :=
    measurable_decodeAngle_eval.comp (hW.prodMk hm)
  have h2 : Measurable fun r : Radial => decodeAngle (enc (r.V i)) (exitTime a r) :=
    measurable_decodeAngle_eval.comp (hV.prodMk hm)
  exact (h1.add_const _).sub h2

/-- The exit time, read through rational times. -/
def exitTimeQ (a : ℂ) (r : Radial) : ℝ≥0 :=
  (⨅ q : ℚ, if (q : ℝ).toNNReal ∈ outTimes a r then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤).toNNReal

private theorem measurable_exitTimeQ (a : ℂ) : Measurable (exitTimeQ a) := by
  refine Measurable.ennreal_toNNReal (Measurable.iInf fun q => ?_)
  exact Measurable.ite (measurableSet_out a _) measurable_const measurable_const

private theorem exitTimeQ_eq {a : ℂ} {r : Radial} (hr : Continuous r.W) (hf : Full r) :
    exitTimeQ a r = exitTime a r := by
  unfold exitTimeQ exitTime
  congr 1
  refine le_antisymm (le_iInf₂ fun s hs => ?_) (le_iInf fun q => ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (s : ℝ) < s + ε by
      have : (0 : ℝ) < ε := hε
      linarith)
    have h0 : (0 : ℝ) ≤ q := s.coe_nonneg.trans hq1.le
    have hsq : s ≤ (q : ℝ).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]
      exact hq1.le
    refine (iInf_le _ q).trans ?_
    rw [if_pos (out_mono hr hf hs hsq), ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      Real.coe_toNNReal _ h0, NNReal.coe_add]
    exact hq2.le
  · split_ifs with h
    · exact iInf₂_le _ h
    · exact le_top

/-- If `a` is in the domain at all times before `τ` but not at `τ`, then `τ` is its exit time. -/
theorem exitTime_eq_of {a : ℂ} {r : Radial} (hr : Continuous r.W) (hf : Full r) {τ : ℝ≥0}
    (hbef : ∀ s < τ, a ∈ radialDomain r.W s) (hτ : a ∉ radialDomain r.W τ) : exitTime a r = τ := by
  have hmem : τ ∈ outTimes a r := by
    unfold outTimes
    simpa only [decodeAngle_enc hr, mem_setOf_eq] using hτ
  have h : (⨅ s ∈ outTimes a r, (s : ℝ≥0∞)) = (τ : ℝ≥0∞) := by
    refine le_antisymm (iInf₂_le _ hmem) (le_iInf₂ fun s hs => ?_)
    rw [ENNReal.coe_le_coe]
    by_contra h
    rw [not_le] at h
    unfold outTimes at hs
    simp only [decodeAngle_enc hr, mem_setOf_eq] at hs
    exact hs (hbef s h)
  unfold exitTime
  rw [h, ENNReal.toNNReal_coe]

/-- Arbitrarily small levels at which none of countably many points is cut off at the first visit
of the gap. -/
theorem exists_level (P : Measure Radial) [IsFiniteMeasure P] (hP : ∀ᵐ r ∂P, Full r ∧
    Continuous r.W) (i : ℕ) (hV : ∀ᵐ r ∂P, Continuous (r.V i)) (a : ℕ → ℂ) {l u : ℝ} (hlu : l < u) :
    ∃ b ∈ Ioo l u, ∀ q, ∀ᵐ r ∂P, ∀ τ : ℝ≥0, gapAt r i τ = b →
      (∀ s < τ, a q ∈ radialDomain r.W s) → a q ∈ radialDomain r.W τ := by
  set Y : ℕ → Radial → ℝ := fun q r => decodeAngle (enc r.W) (exitTimeQ (a q) r) + fullTurn -
    decodeAngle (enc (r.V i)) (exitTimeQ (a q) r) with hY
  have hYm (q : ℕ) : Measurable (Y q) := by
    have hW : Measurable fun r : Radial => enc r.W :=
      measurable_enc.comp (Measurable.of_eval RadTransfer.measurable_W)
    have hV' : Measurable fun r : Radial => enc (r.V i) :=
      measurable_enc.comp (Measurable.of_eval (RadTransfer.measurable_V i))
    have h1 : Measurable fun r : Radial => decodeAngle (enc r.W) (exitTimeQ (a q) r) :=
      measurable_decodeAngle_eval.comp (hW.prodMk (measurable_exitTimeQ _))
    have h2 : Measurable fun r : Radial => decodeAngle (enc (r.V i)) (exitTimeQ (a q) r) :=
      measurable_decodeAngle_eval.comp (hV'.prodMk (measurable_exitTimeQ _))
    exact (h1.add_const _).sub h2
  have hc : (⋃ q, {t : ℝ | 0 < P {r | Y q r = t}}).Countable :=
    countable_iUnion fun q => Measure.countable_meas_level_set_pos (hYm q)
  obtain ⟨b, hb, hbn⟩ : ∃ b ∈ Ioo l u, b ∉ ⋃ q, {t : ℝ | 0 < P {r | Y q r = t}} := by
    by_contra h
    push Not at h
    have h1 := hc.mono (show Ioo l u ⊆ _ from h)
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hlu)) h1
  refine ⟨b, hb, fun q => ?_⟩
  have h0 : P {r | Y q r = b} = 0 := by
    by_contra h
    exact hbn (mem_iUnion.2 ⟨q, pos_iff_ne_zero.2 h⟩)
  have h1 : ∀ᵐ r ∂P, Y q r ≠ b := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using h0
  filter_upwards [h1, hP, hV] with r hne hr hVr τ hτ hbef
  by_contra hout
  refine hne ?_
  have e := exitTime_eq_of hr.2 hr.1 hbef hout
  rw [hY]
  dsimp only
  rw [exitTimeQ_eq hr.2 hr.1, e, decodeAngle_enc hr.2, decodeAngle_enc hVr]
  exact hτ

end IGBlueprint.Lib.N36_3
