import IGBlueprint.Lib.N4_5MeanObserveCorrect

/-! The explicit mean can also be read at an arbitrary measurable time by approximating that
time with dyadic floors. This observation agrees with the stage mean as long as the point is
alive. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5MeanAtTime

open IGBlueprint IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5MeanObserveCorrect
open InteractingSLE.Sec2.Assembly InteractingSLE.Coupling InteractingSLE.Ito
open QuantumZipper

/-- A jointly measurable fixed-grid approximation to the mean at a varying time. -/
@[irreducible] def meanStepAt (k : ℝ) (w : Word) (n : ℕ) (p : (ℂ × Stage) × ℝ≥0) : ℝ :=
  stageMeanObs k w (dyad n (flr n p.2)) p.1

theorem meanStepAt_eq (k : ℝ) (w : Word) (n : ℕ) (p : (ℂ × Stage) × ℝ≥0) :
    meanStepAt k w n p = stageMeanObs k w (dyad n (flr n p.2)) p.1 := by unfold meanStepAt; rfl

theorem measurable_meanStepAt (k : ℝ) (w : Word) (n : ℕ) : Measurable (meanStepAt k w n) := by
  have h : Measurable (fun p : (ℂ × Stage) × ℕ => stageMeanObs k w (dyad n p.2) p.1) :=
    measurable_from_prod_countable_left (f := fun p : (ℂ × Stage) × ℕ =>
      stageMeanObs k w (dyad n p.2) p.1) (fun j => measurable_stageMeanObs k w (dyad n j))
  unfold meanStepAt
  exact h.comp (measurable_fst.prodMk ((measurable_flr n).comp measurable_snd))

@[irreducible] def meanAtTime (k : ℝ) (w : Word) (p : (ℂ × Stage) × ℝ≥0) : ℝ :=
  limsup (fun n => meanStepAt k w n p) atTop

theorem measurable_meanAtTime (k : ℝ) (w : Word) : Measurable (meanAtTime k w) := by
  unfold meanAtTime
  exact Measurable.limsup (f := fun n => meanStepAt k w n) (measurable_meanStepAt k w)

/-- Before swallowing, the mean at a varying time agrees with the analytic mean, by continuity
of the explicit mean in time on the protected interval. -/
theorem meanAtTime_eq {k : ℝ} {w : Word} {a : Stage} (hf : a.toDrive.frozen w)
    (htr : a.toDrive.transports w) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {z : ℂ}
    (hz : z ∈ QuantumZipper.H \ fwdHull (fun s : ℝ => a.W s.toNNReal) t) :
    meanAtTime k w ((z, a), t) = N4_5W.stageMean k w a t z := by
  have hW := hf.1.comp continuous_real_toNNReal
  let δ := (fwdMap (fun s : ℝ => a.W s.toNNReal) t z).im
  have hδ : 0 < δ := im_fwdMap_pos hW t.coe_nonneg hz ⟨t.coe_nonneg, le_rfl⟩
  have hsafe : IsSafeAt {z} δ t t a.life a.W t := by
    refine ⟨ht, le_rfl, le_rfl, fun y hy => ?_⟩
    obtain rfl := mem_singleton_iff.1 hy
    exact ⟨exists_isForwardSol_of_mem t.coe_nonneg hz, le_rfl⟩
  have hC := hsafe.continuousOn_meanCan_time (κ := k) (ρL := w.ρL) (ρR := w.ρR)
    hf.1.continuousOn (fun i => (hf.2.1 .left i).continuousOn)
    (fun i => (hf.2.1 .right i).continuousOn) (singleton_subset_iff.2 hz.1) hδ (mem_singleton z)
  have he (s : ℝ≥0) (hs : s ∈ Iic t) : N4_5W.stageMean k w a s z =
      meanCan k w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) s z := by
    have hm := mark_order htr ((ENNReal.coe_le_coe.2 hs).trans_lt ht)
    exact couplingMean_eq_meanCan hf.1.continuousOn (singleton_subset_iff.2 hz.1) hsafe hδ hs
      (mem_singleton z) hm.1 hm.2 (N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () s)
  have hc : ContinuousOn (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (Iic t) := hC.congr he
  have hseq : Tendsto (fun n => dyad n (flr n t)) atTop (𝓝[Iic t] t) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad_flr t, Eventually.of_forall fun n => dyad_flr_le n t⟩
  have hlim : Tendsto (fun n => N4_5W.stageMean k w a (dyad n (flr n t)) z) atTop
      (𝓝 (N4_5W.stageMean k w a t z)) := (hc t (mem_Iic.2 le_rfl)).tendsto.comp hseq
  have heq : (fun n => meanStepAt k w n ((z, a), t)) =
      (fun n => N4_5W.stageMean k w a (dyad n (flr n t)) z) := by
    funext n
    rw [meanStepAt_eq]
    have hl := (ENNReal.coe_le_coe.2 (dyad_flr_le n t)).trans_lt ht
    have ha : z ∈ QuantumZipper.H \ fwdHull (fun s : ℝ => a.W s.toNNReal) (dyad n (flr n t)) :=
      ⟨hz.1, fun h => hz.2 (N4_5ZP.fwdHull_mono (by exact_mod_cast dyad_flr_le n t) h)⟩
    exact stageMeanObs_eq hf.1 hl ha (mark_order htr hl).1 (mark_order htr hl).2
  unfold meanAtTime
  rw [heq, hlim.limsup_eq]

/-- The observed pairing of a fixed test with the mean at the specified time. -/
def pairAtTime (k : ℝ) (w : Word) (Φ : HTest) (p : Stage × ℝ≥0) : ℝ :=
  ∫ z, meanAtTime k w ((z, p.1), p.2) * Φ z

theorem measurable_pairAtTime (k : ℝ) (w : Word) (Φ : HTest) : Measurable (pairAtTime k w Φ) := by
  refine measurable_integral_param ?_
  exact ((measurable_meanAtTime k w).comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)).mul
      (Φ.continuous.measurable.comp measurable_fst)

theorem pairAtTime_eq {k : ℝ} {w : Word} {a : Stage} (hf : a.toDrive.frozen w)
    (htr : a.toDrive.transports w) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (Φ : HTest)
    (hΦ : Disjoint (tsupport Φ) (fwdHull (fun s : ℝ => a.W s.toNNReal) t)) :
    pairAtTime k w Φ (a, t) = ∫ z, N4_5W.stageMean k w a t z * Φ z := by
  unfold pairAtTime
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change meanAtTime k w ((z, a), t) * Φ z = N4_5W.stageMean k w a t z * Φ z
  by_cases hz : z ∈ tsupport Φ
  · rw [meanAtTime_eq hf htr ht ⟨Φ.tsupport_subset hz, fun h => Set.disjoint_left.1 hΦ hz h⟩]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

end IGBlueprint.Lib.N4_5MeanAtTime
