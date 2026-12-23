import IGBlueprint.Lib.N78_MhqPnt
import IGBlueprint.Lib.N78_MhqDis
import IGBlueprint.Lib.N78_KmvOff

/-!
# Node 78.1: the square mean of the flow mean is bounded uniformly up to the boundary

`flowMean_sq_log` and `flowMean_sq` of `MeansFlowRoot.lean` of the other group, words unchanged.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N78_Mhq

open IGBlueprint IGBlueprint.E3

variable {q : ℝ} {w : Word} {S : Set Sph}

/-- The version of `flowMean - mean` which is `0` on the curve and off the half plane. -/
def dif (q : ℝ) (w : Word) (p : Curve × ℂ) : ℝ :=
  {p : Curve × ℂ | p.2 ∈ (N4_5K.offTr p.1 : Set ℂ)}.indicator (fun p => flowMean q w p.1 p.2 - H.indicator (w.mean q) p.2) p

theorem dif_eq {c : Curve} {z : ℂ} (hz : z ∈ H) (hc : z ∉ c.finiteTrace) : dif q w (c, z) = flowMean q w c z - w.mean q z := by
  have h : (c, z) ∈ {p : Curve × ℂ | p.2 ∈ (N4_5K.offTr p.1 : Set ℂ)} := ⟨hz, hc⟩
  rw [dif, indicator_of_mem h, indicator_of_mem hz]

theorem measurable_dif (hq : q ∈ Ioo (0 : ℝ) 4) : Measurable (dif q w) := by
  have hH : MeasurableSet H := QuantumZipper.isOpen_H.measurableSet
  have hm : Measurable (H.indicator (w.mean q)) := by
    have hc : ContinuousOn (w.mean q) H := fun z hz => ((N37_3.mean_spec q w).1 z hz).1.continuousAt.continuousWithinAt
    refine measurable_of_restrict_of_restrict_compl hH ?_ ?_
    · have e : H.domRestrict (H.indicator (w.mean q)) = H.domRestrict (w.mean q) := funext fun x => indicator_of_mem x.2 _
      rw [e]; exact hc.domRestrict.measurable
    · have e : Hᶜ.domRestrict (H.indicator (w.mean q)) = fun _ => 0 := funext fun x => indicator_of_notMem x.2 _
      rw [e]; exact measurable_const
  have hf : Measurable fun p : Curve × ℂ => flowMean q w p.1 p.2 :=
    (N78_Kme.flowMeas q hq.1 hq.2).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  exact (hf.sub (hm.comp measurable_snd)).indicator N78_Kmv.measurable_off

theorem off_swap (μ : Measure Curve) [SFinite μ] (ν : Measure ℂ) [SFinite ν] (h : ∀ᵐ z ∂ν, ∀ᵐ c ∂μ, z ∈ (N4_5K.offTr c : Set ℂ)) :
    ∀ᵐ c ∂μ, ∀ᵐ z ∂ν, z ∈ (N4_5K.offTr c : Set ℂ) := by
  have hm : MeasurableSet {p : Curve × ℂ | p.2 ∈ (N4_5K.offTr p.1 : Set ℂ)} := N78_Kmv.measurable_off
  exact (Measure.ae_ae_comm hm).2 h

theorem ae_ae_dif (hq : q ∈ Ioo (0 : ℝ) 4) (hw : w.ready) (hS : IsClosed S) :
    ∀ᵐ c ∂(paired q w).map (fun x => x.1.through S), ∀ᵐ z ∂volume.restrict QuantumZipper.H, dif q w (c, z) = flowMean q w c z - w.mean q z := by
  have hP : IsProbabilityMeasure (paired q w) := N4_1.isProbabilityMeasure_paired hq.1 hw.1
  have hT : Measurable fun x : Curve × HField => x.1.through S := (N37_3.measurable_through hS).comp measurable_fst
  have hP' : IsProbabilityMeasure ((paired q w).map fun x => x.1.through S) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hP
  have hH : MeasurableSet QuantumZipper.H := QuantumZipper.isOpen_H.measurableSet
  refine (off_swap _ _ ?_).mono fun c hc => hc.mono fun z hz => dif_eq hz.1 hz.2
  filter_upwards [ae_restrict_mem hH] with z hz
  have hms : MeasurableSet {c : Curve | z ∈ (N4_5K.offTr c : Set ℂ)} := (measurable_id.prodMk measurable_const) N78_Kmv.measurable_off
  rw [ae_map_iff hT.aemeasurable hms]
  exact (ae_off (S := S) hq hw hz).mono fun x hx => ⟨hz, hx⟩

end IGBlueprint.Lib.N78_Mhq

namespace IGBlueprint.E3

open Lib.N78_Mhq

/-- The square mean of the correction is at most a constant plus the mean fall of the log distance. -/
theorem flowMean_sq_log (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 4) (M : ℝ) : ∃ K : ℝ≥0, ∀ w : Word, w.ready →
    (∀ s r, |w.cum s r| ≤ M) → ∀ S : Set Sph, IsClosed S → ∃ N : Curve × ℂ → ℝ, Measurable N ∧
      (∀ᵐ c ∂(paired q w).map (fun x => x.1.through S), ∀ᵐ z ∂volume.restrict QuantumZipper.H,
        N (c, z) = flowMean q w c z - w.mean q z) ∧
      ∀ z ∈ QuantumZipper.H,
        ∫⁻ c, ENNReal.ofReal (N (c, z) ^ 2) ∂(paired q w).map (fun x => x.1.through S) ≤
          K + ∫⁻ c, ENNReal.ofReal (Real.log (z.im / Metric.infDist z (pt ⁻¹' c.trace)))
            ∂(paired q w).map (fun x => x.1.through S) := by
  refine ⟨(C1 + Real.log 2).toNNReal, fun w hw _ S hS => ⟨dif q w, measurable_dif hq, ae_ae_dif hq hw hS, fun z hz => ?_⟩⟩
  · have hT : Measurable fun x : Curve × HField => x.1.through S := (Lib.N37_3.measurable_through hS).comp measurable_fst
    have m1 : Measurable fun c : Curve => ENNReal.ofReal (dif q w (c, z) ^ 2) :=
      (((measurable_dif hq).comp (measurable_id.prodMk measurable_const)).pow_const 2).ennreal_ofReal
    have m2 : Measurable fun c : Curve => ENNReal.ofReal (Real.log (z.im / infDist z (pt ⁻¹' c.trace))) :=
      (Real.measurable_log.comp ((measurable_infDist z).const_div z.im)).ennreal_ofReal
    rw [lintegral_map m1 hT, lintegral_map m2 hT]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (point_le hq hw hS hz)
    filter_upwards [ae_off (S := S) hq hw hz] with x hx
    simp only [dif_eq hz hx]

/-- **The square mean of the correction is bounded uniformly up to the boundary, with the force points.** -/
theorem flowMean_sq (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 4) (M : ℝ) : ∃ K : ℝ≥0, ∀ w : Word, w.ready →
    (∀ s r, |w.cum s r| ≤ M) → ∀ S : Set Sph, IsClosed S → ∃ N : Curve × ℂ → ℝ, Measurable N ∧
      (∀ᵐ c ∂(paired q w).map (fun x => x.1.through S), ∀ᵐ z ∂volume.restrict QuantumZipper.H,
        N (c, z) = flowMean q w c z - w.mean q z) ∧
      ∀ z ∈ QuantumZipper.H,
        ∫⁻ c, ENNReal.ofReal (N (c, z) ^ 2) ∂(paired q w).map (fun x => x.1.through S) ≤ K := by
  obtain ⟨K1, h1⟩ := flowMean_sq_log q hq M
  obtain ⟨K2, h2⟩ := flowLine_one_point q hq M
  refine ⟨K1 + K2, fun w hw hM S hS => ?_⟩
  obtain ⟨N, hN, hae, hb⟩ := h1 w hw hM S hS
  refine ⟨N, hN, hae, fun z hz => (hb z hz).trans ?_⟩
  rw [ENNReal.coe_add]
  gcongr
  exact h2 w hw hM S hS z hz

end IGBlueprint.E3
