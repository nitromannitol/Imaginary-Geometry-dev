import IGBlueprint.Lib.N80_3FinPts
import IGBlueprint.Lib.N80_3FinJnt
import IGBlueprint.Lib.N24_2_StopObs
import IGBlueprint.Lib.N21_1ParamLawGraph

/-!
# Node 80.3: the radial event "the gap is away from both ends for a long time"

`radial_event`: under the one-force radial law this event has a probability bounded below, from `RadialGapStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

def gapRead (r : Radial) (t : ℝ) : ℝ := dens (fun (r : Radial) (q : ℚ) => r.oneGap (q : ℝ).toNNReal) r t

theorem measurable_oneGap (t : ℝ≥0) : Measurable fun r : Radial => r.oneGap t := by
  have h : Measurable fun r : Radial => (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) := comap_measurable _
  exact ((measurable_pi_apply t).comp ((measurable_pi_apply 0).comp h.snd.fst)).sub ((measurable_pi_apply t).comp h.fst)

theorem measurable_gapRead : Measurable fun z : Radial × ℝ => gapRead z.1 z.2 := measurable_dens fun q => measurable_oneGap _

theorem gapRead_eq {r : Radial} (hW : Continuous r.W) (hV : Continuous (r.V 0)) (t : ℝ) : gapRead r t = r.oneGap t.toNNReal := by
  have hc : Continuous fun t : ℝ => r.oneGap t.toNNReal :=
    (hV.comp continuous_real_toNNReal).sub (hW.comp continuous_real_toNNReal)
  exact dens_eq (g := fun t : ℝ => r.oneGap t.toNNReal) hc.continuousAt univ_mem fun q _ => rfl

/-- Times before 1 with the gap away from both ends. -/
def gapSet (δ : ℝ) (r : Radial) : Set ℝ := {t | t ∈ Ioo 0 1 ∧ -gapRead r t ∈ Icc δ (fullTurn - δ)}

theorem measurable_gapSet (δ : ℝ) : MeasurableSet {z : Radial × ℝ | z.2 ∈ gapSet δ z.1} :=
  (measurable_snd measurableSet_Ioo).inter (measurable_gapRead.neg measurableSet_Icc)

/-- The event: the times have length at least `l`. -/
def gapEvent (δ l : ℝ) : Set Radial := {r | ENNReal.ofReal l ≤ volume (gapSet δ r)}

theorem measurable_vol (δ : ℝ) : Measurable fun r => volume (gapSet δ r) := measurable_measure_prodMk_left (measurable_gapSet δ)

theorem measurableSet_gapEvent (δ l : ℝ) : MeasurableSet (gapEvent δ l) := measurableSet_le measurable_const (measurable_vol δ)

theorem gapEvent_same (δ l : ℝ) (r r' : Radial) (h : SameToOne r r') : r ∈ gapEvent δ l ↔ r' ∈ gapEvent δ l := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : gapSet δ r = gapSet δ r' := by
    ext t
    refine and_congr_right fun ht => ?_
    rw [gapRead_eq h1 h2, gapRead_eq h3 h4]
    obtain ⟨h6, h7⟩ := h5 t.toNNReal (Real.toNNReal_le_one.2 ht.2.le)
    unfold Radial.oneGap
    rw [h6, h7]
  show _ ≤ volume (gapSet δ r) ↔ _ ≤ volume (gapSet δ r')
  rw [e]

theorem reciprocal_legal {w x ρ : ℝ} (hx : x ∈ Icc 0 fullTurn) (hρ : -2 < ρ) : (CircleWord.reciprocal w (w - x) ρ).legal := by
  have hg : ∀ i : (CircleWord.reciprocal w (w - x) ρ).Idx, (CircleWord.reciprocal w (w - x) ρ).gap i = fullTurn - x := fun i => by
    have hi : i = (⟨0, by simp [CircleWord.reciprocal]⟩ : Fin _) := Fin.ext (by have := i.2; simp [CircleWord.reciprocal] at this; exact this)
    subst hi
    simp [CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, CircleWord.reciprocal, fullTurn]
    ring
  have hs : ∀ q : Prop, -2 < ∑ i : (CircleWord.reciprocal w (w - x) ρ).Idx, if q then (CircleWord.reciprocal w (w - x) ρ).ρ i else 0 := fun q => by
    have e : (∑ i : (CircleWord.reciprocal w (w - x) ρ).Idx, if q then (CircleWord.reciprocal w (w - x) ρ).ρ i else 0) =
        if q then ρ else 0 := by
      show (∑ i : Fin 1, _) = _
      rw [Fin.sum_univ_one]; rfl
    rw [e]; split_ifs <;> linarith
  refine ⟨⟨fun i j _ => by rw [hg, hg], fun i => ?_⟩, fun y _ => ⟨?_, ?_⟩⟩
  · rw [hg]
    show _ ∈ Icc 0 fullTurn
    constructor <;> linarith [hx.1, hx.2]
  · simp only [hg]; exact hs _
  · simp only [hg]; exact hs _

/-- **The radial event** has probability at least `c / 2` at the length `c / 2`. -/
theorem radial_event {q ρ δ c : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hc : 0 < c) {w x : ℝ} (hx : x ∈ Icc 0 fullTurn)
    (h : ENNReal.ofReal c ≤ ∫⁻ r, volume {t : ℝ | t ∈ Ioo 0 1 ∧ -r.oneGap t.toNNReal ∈ Icc δ (fullTurn - δ)}
      ∂radial q 0 (.reciprocal w (w - x) ρ)) :
    ENNReal.ofReal (c / 2) ≤ radial q 0 (.reciprocal w (w - x) ρ) (gapEvent δ (c / 2)) := by
  have hl := reciprocal_legal (w := w) hx hρ
  set ν := radial q 0 (.reciprocal w (w - x) ρ)
  have hν : IsProbabilityMeasure ν := (N21_1Pair.radial_probKernelOn q 0 hq).2 _ hl.1
  have h1 : ∫⁻ r, volume {t : ℝ | t ∈ Ioo 0 1 ∧ -r.oneGap t.toNNReal ∈ Icc δ (fullTurn - δ)} ∂ν = ∫⁻ r, volume (gapSet δ r) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [N24_2.ae_radial_cont (μ := 0) hq hl] with r hr
    congr 1
    ext t
    refine and_congr_right fun _ => ?_
    rw [gapRead_eq hr.1 (hr.2 0)]
  rw [h1] at h
  have h2 : ∫⁻ r, volume (gapSet δ r) ∂ν ≤ ν (gapEvent δ (c / 2)) + ENNReal.ofReal (c / 2) := by
    calc ∫⁻ r, volume (gapSet δ r) ∂ν ≤ ∫⁻ r, ((gapEvent δ (c / 2)).indicator 1 r + ENNReal.ofReal (c / 2)) ∂ν := by
          refine lintegral_mono fun r => ?_
          by_cases hr : r ∈ gapEvent δ (c / 2)
          · rw [indicator_of_mem hr]
            refine le_trans ?_ le_self_add
            refine (measure_mono fun t ht => ht.1).trans ?_
            rw [Real.volume_Ioo]; simp
          · rw [indicator_of_notMem hr, zero_add]
            exact (not_le.1 hr).le
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one (measurableSet_gapEvent _ _), lintegral_const,
            measure_univ, mul_one]
  have h3 := h.trans h2
  rw [show c = c / 2 + c / 2 by ring, ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  rw [show (c / 2 + c / 2) / 2 = c / 2 by ring] at h3
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3

end IGBlueprint.Lib.N80_3Fin
