import IGBlueprint.Lib.N20_0PastRecord
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N20_0RestartCore

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS RMk RadTransfer

/-- A finite plane record stop bounded below by a deterministic cut is a
stopping time of the completed half-line phase filtration. -/
theorem isStoppingTime_entranceRecord {q ρ μ : ℝ} (hρ : -2 < ρ) {W : Measure CPath}
    [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W)
    {R : EntranceSample → PlaneRay} (hR : Measurable R) (hc : ∀ p, R p ∈ planeCont)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ)
    (hg : ∀ᵐ p ∂((W.prod W).prod circleAngleLaw), (R p).generated)
    {τ : PlaneRay → ℝ} (hτ : Measurable τ)
    (hstop : RecordStop (((W.prod W).prod circleAngleLaw).map R) PlaneRay.past τ)
    (s : ℝ) (hbound : ∀ a, s ≤ τ a) :
    IsStoppingTime (hullFilt (phaseFiltration q ρ μ s) ((W.prod W).prod circleAngleLaw))
      (fun p => ((τ (R p) - s).toNNReal : WithTop ℝ≥0)) := by
  let P := (W.prod W).prod circleAngleLaw
  intro t
  have hset : {p | ((τ (R p) - s).toNNReal : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      {p | τ (R p) ≤ s + (t : ℝ)} := by
    ext p
    rw [mem_setOf_eq, WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
    change τ (R p) - s ≤ (t : ℝ) ↔ _
    simp only [mem_setOf_eq]
    rw [sub_le_iff_le_add, add_comm]
  rw [hset]
  obtain ⟨A, hA, hAe⟩ := hstop.2 (s + (t : ℝ))
  obtain ⟨A', hA', rfl⟩ := hA
  refine MeasurableSpace.measurableSet_inf.2 ⟨measurableSet_le (hτ.comp hR) measurable_const, ?_⟩
  have hp := measurable_planePast_at_cut hρ hB hR (fun p => (hc p).2) he hg (s + (t : ℝ)) hA'
  obtain ⟨B, hBm, hBe⟩ := (MeasurableSpace.measurableSet_inf.1 hp).2
  refine ⟨B, hBm, ?_⟩
  have hEq : {p | τ (R p) ≤ s + (t : ℝ)} =ᵐ[P]
      (fun p => (R p).past (s + (t : ℝ))) ⁻¹' A' :=
    (ae_of_ae_map hR.aemeasurable hAe).mono fun _ hp' => propext hp'
  exact hEq.trans hBe

/-- All coordinates of the stopped record are measurable at the stopping
time. In particular its phase is read modulo one turn and the initial mark
uses the actual separator at the stopping time. -/
theorem measurable_entranceRecord_stopped {q ρ μ : ℝ} (hρ : -2 < ρ) {W : Measure CPath}
    [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W)
    {R : EntranceSample → PlaneRay} (hR : Measurable R) (hc : ∀ p, R p ∈ planeCont)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ)
    (hg : ∀ᵐ p ∂((W.prod W).prod circleAngleLaw), (R p).generated)
    {s : ℝ} {T : EntranceSample → ℝ≥0}
    (hT : IsStoppingTime (hullFilt (phaseFiltration q ρ μ s) ((W.prod W).prod circleAngleLaw))
      (fun p => (T p : WithTop ℝ≥0))) :
    Measurable[hT.measurableSpace] (fun p => (R p).record ρ (s + (T p : ℝ))) := by
  let P := (W.prod W).prod circleAngleLaw
  let F := hullFilt (phaseFiltration q ρ μ s) P
  have hPast (r : ℝ) (u : ℝ≥0) : Measurable[F u] (fun p => (R p).past (s + (u : ℝ)) r) :=
    (measurable_pi_apply r).comp
      (measurable_planePast_at_cut hρ hB hR (fun p => (hc p).2) he hg _)
  have hcC : Continuous cis := by unfold cis; fun_prop
  have hprog (r : ℝ) : IsStronglyProgressive F (fun u p => (R p).past (s + (u : ℝ)) r) := by
    refine StronglyAdapted.isStronglyProgressive_of_continuous (fun u => (hPast r u).stronglyMeasurable) (fun p => ?_)
    have hmin : Continuous (fun u : ℝ≥0 => min r (s + (u : ℝ))) := continuous_const.min (continuous_const.add NNReal.continuous_coe)
    exact ((hcC.comp ((hc p).1.1.comp hmin)).prodMk
      (((hc p).2.comp hmin).prodMk ((hc p).1.2.comp hmin)))
  have hPastStop (r : ℝ) : Measurable[hT.measurableSpace] (fun p => (R p).past (s + (T p : ℝ)) r) := by
    exact measurable_stoppedValue (hprog r) hT
  have hNow (u : ℝ≥0) : Measurable[F u] (fun p => (cis ((R p).U (s+(u : ℝ))), (R p).X (s+(u : ℝ)))) := by
    have hm := hPast (s + (u : ℝ)) u
    have heq : (fun p => (R p).past (s + (u : ℝ)) (s + (u : ℝ))) =
        fun p => (cis ((R p).U (s+(u : ℝ))), (R p).X (s+(u : ℝ)), (R p).η (s+(u : ℝ))) := by
      funext p; simp only [PlaneRay.past, min_self]
    rw [heq] at hm
    exact (measurable_fst.comp hm).prodMk (measurable_fst.comp (measurable_snd.comp hm))
  have hnowProg : IsStronglyProgressive F (fun u p => (cis ((R p).U (s+(u : ℝ))), (R p).X (s+(u : ℝ)))) := by
    refine StronglyAdapted.isStronglyProgressive_of_continuous (fun u => (hNow u).stronglyMeasurable) (fun p => ?_)
    have h := (continuous_const.add NNReal.continuous_coe : Continuous (fun u : ℝ≥0 => s + (u : ℝ)))
    exact (hcC.comp ((hc p).1.1.comp h)).prodMk ((hc p).2.comp h)
  have hN : Measurable[hT.measurableSpace] (fun p =>
      (cis ((R p).U (s+(T p : ℝ))), (R p).X (s+(T p : ℝ)))) := measurable_stoppedValue hnowProg hT
  have hTm : Measurable[hT.measurableSpace] T := measurable_T hT
  letI : MeasurableSpace EntranceSample := hT.measurableSpace
  have hs : Measurable (fun p => s + (T p : ℝ)) := measurable_const.add (NNReal.continuous_coe.measurable.comp hTm)
  have hw : Measurable (fun p => (R p).w (s + (T p : ℝ))) :=
    (Complex.measurable_arg.comp (measurable_fst.comp hN)).neg
  have hv : Measurable (fun p => (R p).v (s + (T p : ℝ))) := hw.sub (measurable_snd.comp hN)
  exact hs.prodMk ((Measurable.of_eval hPastStop).prodMk ((measurable_reciprocalWord ρ).comp (hw.prodMk hv)))

end IGBlueprint.Lib.N20_0
