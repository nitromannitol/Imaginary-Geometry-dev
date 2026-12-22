import IGBlueprint.S22
import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1RefSucc

/-! Node 27.1, pieces 14a and 14b: winning rays of the wall law, and the reference bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items
namespace Bound
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j n : ℕ} {e : Side} {r : Rc} {c : Frame d.b}
  {W : HField → Measure Ray} {S : Set WallSample} {B : Set Ray}

/-- The successful wall pairs have their rays in a measurable set of winning rays. -/
theorem wallRays (hk : flowing k) (hS : MeasurableSet S)
    (hs : S ⊆ wallSet k e (Ioo (-1) 1)) :
    ∃ B : Set Ray, MeasurableSet B ∧ (∀ w ∈ B, Transfer.won k e w) ∧
      ∀ᵐ u ∂wallLaw k e, u ∈ S → u.1 ∈ B := by
  have : IsProbabilityMeasure (wallLaw k e) :=
    isProb_maximal n22_1 (Lib.PlaneTurn.flow_good hk) (properData_aroundI _)
  set ρ := wallLaw k e with hρ
  set B : Set Ray := {w | ρ.condKernel w (Prod.mk w ⁻¹' S) ≠ 0} with hBdef
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hS) measurable_const).compl
  refine ⟨B, hB, fun w hw => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := nonempty_of_measure_ne_zero hw
    exact ⟨T, hs hT⟩
  have hS' : MeasurableSet (S ∩ Prod.fst ⁻¹' Bᶜ) := hS.inter (measurable_fst hB.compl)
  have h0 : ρ (S ∩ Prod.fst ⁻¹' Bᶜ) = 0 := by
    have h1 := Measure.compProd_apply (μ := ρ.fst) (κ := ρ.condKernel) hS'
    rw [ρ.disintegrate ρ.condKernel] at h1
    rw [h1, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS')]
    refine ae_of_all _ fun w => ?_
    show ρ.condKernel w (Prod.mk w ⁻¹' (S ∩ Prod.fst ⁻¹' Bᶜ)) = 0
    by_cases hw : w ∈ B
    · have : Prod.mk w ⁻¹' (S ∩ Prod.fst ⁻¹' Bᶜ) = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hy.2 hw
      rw [this, measure_empty]
    · exact measure_mono_null (preimage_mono inter_subset_left) (not_not.1 hw)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu huS
  by_contra h
  exact hu ⟨huS, h⟩

/-- Outside a null set of the near field, the reference success probability is at most the
conditional probability of any set carrying the successful rays. -/
theorem wallBound (hk : flowing k) (hw : refConditional k e W)
    (hS : MeasurableSet S) (hB : MeasurableSet B)
    (hr : ∀ᵐ u ∂wallLaw k e, u ∈ S → u.1 ∈ B) :
    ∃ A, MeasurableSet[nearFld trialDisk] A ∧
      (gffLaw hWin (fun _ => e.sign * lam k)) A = 0 ∧
      ∀ H ∉ A, refSucc k e S trialDisk H ≤ W H B := by
  obtain ⟨hm, h1, hint⟩ := refSucc_spec n22_1 hk e S trialDisk
  have hWm := (hw.2 B hB).1
  set A : Set (Fld hWin) := {H | W H B < refSucc k e S trialDisk H} with hAd
  have hA : MeasurableSet[nearFld trialDisk] A := measurableSet_lt hWm hm
  refine ⟨A, hA, ?_, fun H hH => not_lt.1 hH⟩
  have : IsProbabilityMeasure (gffLaw hWin fun _ => e.sign * lam k) :=
    N25_2.isProbabilityMeasure_gffLaw RefTail.hWin_adm (locallyIntegrableOn_const _)
  by_contra h0
  have hA' : MeasurableSet A := nearFld_le trialDisk _ hA
  have hle : ∫⁻ H in A, refSucc k e S trialDisk H ∂gffLaw hWin (fun _ => e.sign * lam k) ≤
      ∫⁻ H in A, W H B ∂gffLaw hWin (fun _ => e.sign * lam k) := by
    rw [hint A hA, (hw.2 B hB).2 A hA]
    refine measure_mono_ae ?_
    filter_upwards [hr] with u hu h
    exact ⟨h.1, hu h.2⟩
  have hfin : ∫⁻ H in A, W H B ∂gffLaw hWin (fun _ => e.sign * lam k) ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top (gffLaw hWin fun _ => e.sign * lam k) A)
      ((lintegral_mono fun H => ?_).trans_eq (setLIntegral_one A))
    have := hw.1 H
    exact prob_le_one
  exact absurd hle (not_le.2 (setLIntegral_strict_mono hA' h0
    (hm.mono (nearFld_le trialDisk) le_rfl) hfin (ae_of_all _ fun H hH => hH)))

end Bound
end Items
end IGBlueprint.Lib.N27_1.Q025
