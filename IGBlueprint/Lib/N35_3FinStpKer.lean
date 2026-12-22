import IGBlueprint.Lib.N35_3FinStpPath
import IGBlueprint.Lib.N35_3FinStpRead
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_1Sealed
import IGBlueprint.Lib.N21_1DiskMeanSew

/-!
# Node 35.3: the restart of a branch at a record stop

* `given_ae35`: an event which holds for almost every sample of the conditional law, for almost every condition, holds
  almost surely.
* `restart_ae35`: the same for a branch restarted at a record stop: what holds for almost every fresh branch from the
  word at the cut holds for the restarted branch, jointly with the record.
* `restart_read35`: the path of the restarted branch is read from the word at the cut and the recharted field.

No second target occurs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

theorem given_ae35 {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hG : Given P F G K)
    {S : Set (X × Y)} (hS : MeasurableSet S) (h : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), (F ω, y) ∈ S) :
    ∀ᵐ ω ∂P, (F ω, G ω) ∈ S := by
  obtain ⟨κ, hκ, hK, hj⟩ := N1_1.map_pair_eq_compProd hG
  have hFm : AEMeasurable F P := hG.1
  have hGm : AEMeasurable G P := hG.2.1
  have hN : MeasurableSet {x | κ x (Prod.mk x ⁻¹' Sᶜ) = 0} :=
    Kernel.measurable_kernel_prodMk_left hS.compl (measurableSet_singleton 0)
  have h1 : ∀ᵐ ω ∂P, F ω ∈ {x | κ x (Prod.mk x ⁻¹' Sᶜ) = 0} := by
    filter_upwards [h, ae_of_ae_map hFm hK] with ω h2 h3
    show κ (F ω) _ = 0
    rw [h3]
    exact h2
  have h2 : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, (x, y) ∈ S := by
    filter_upwards [(ae_map_iff hFm hN).2 h1] with x hx
    exact hx
  have h3 : ∀ᵐ z ∂(P.map F) ⊗ₘ κ, z ∈ S := (Measure.ae_compProd_iff hS).2 h2
  rw [← hj] at h3
  exact ae_of_ae_map (hFm.prodMk hGm) h3

variable {K C : ℝ} {a : CircleWord}

theorem spec_diskK35 (hK : 0 < K) (C : ℝ) : DiskKernels K 0 C (diskK K 0 C) :=
  Classical.epsilon_spec (N21_1Pair.exists_diskKernels_all K 0 C hK)

theorem prob_diskK35 (hK : 0 < K) (C : ℝ) (ha : a.legal) : IsProbabilityMeasure (diskK K 0 C a) :=
  (spec_diskK35 hK C).1.2 a ha.1

/-- The word at a cut of almost every branch is legal and has the same total. -/
theorem ae_cut35 (hK : 0 < K) (ha : a.legal) (C : ℝ) :
    ∀ᵐ x ∂diskK K 0 C a, ∀ s, (x.1.atCut a s).legal ∧ (x.1.atCut a s).total = a.total := by
  have h : ∀ᵐ r ∂radial K (0/Real.sqrt K) a, ∀ s, (r.atCut a s).legal ∧ (r.atCut a s).total = a.total := by
    filter_upwards [N24_2.ae_clean (μ := 0/Real.sqrt K) hK ha] with r h1 s
    exact ⟨N24_2.cut_legal ha h1 s, N21_1Pair.cutWord_total r a s⟩
  rw [← diskK_fst K hK a ha C] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- **What holds for almost every fresh branch from the cut holds for the restarted branch.** -/
theorem restart_ae35 (hK : 0 < K) (ha : a.legal) (ht : -2 < a.total) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial K (0/Real.sqrt K) a) Radial.past τ)
    {S : Set (RMk.Rec × DiskPair)} (hS : MeasurableSet S)
    (h : ∀ᵐ x ∂diskK K 0 C a, ∀ᵐ y ∂diskK K 0 C (x.1.atCut a (τ x.1)), (x.1.record a (τ x.1), y) ∈ S) :
    ∀ᵐ x ∂diskK K 0 C a, (x.1.record a (τ x.1),
      (x.1.rest (τ x.1), x.1.rechart (a.strength K) (chi K) 0 (τ x.1) x.2)) ∈ S := by
  have := prob_diskK35 hK C ha
  obtain ⟨-, -, M, -, hM⟩ := (spec_diskK35 hK C).2 a ha.1
  have hG := (hM τ hτ).2.2
  have hself : (diskK K 0 C a).restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life} = diskK K 0 C a := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [ae_fine35 hK ha ht C] with x hx
    show (τ x.1 : ℝ≥0∞) < x.1.life
    rw [hx.1.2.1]; exact ENNReal.coe_lt_top
  rw [hself] at hG
  have : Nonempty DiskPair := ⟨((default : Radial), (0 : DiskField))⟩
  exact given_ae35 hG hS h

theorem measurable_recWord35 : Measurable fun q : RMk.Rec × DiskPair => q.1.2.2 := measurable_fst.snd.snd

/-- **The path of the restarted branch is read from the word at the cut and the recharted field.** -/
theorem restart_read35 (hK : 0 < K) (ha : a.legal) (ht : -2 < a.total) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial K (0/Real.sqrt K) a) Radial.past τ) :
    ∀ᵐ x ∂diskK K 0 C a, pathM35 (x.1.rest (τ x.1)) =
      pathM35 (jointDisk K 0 ((C, x.1.atCut a (τ x.1)), x.1.rechart (a.strength K) (chi K) 0 (τ x.1) x.2)) := by
  obtain ⟨hJm, hJ⟩ := jointDisk_spec K hK
  have hS : MeasurableSet {q : RMk.Rec × DiskPair | pathM35 q.2.1 =
      pathM35 (jointDisk K 0 ((C, q.1.2.2), q.2.2))} :=
    measurableSet_curve_eq35 (measurable_pathM35.comp measurable_snd.fst)
      (measurable_pathM35.comp (hJm.comp ((measurable_const.prodMk measurable_recWord35).prodMk
        measurable_snd.snd)))
  refine restart_ae35 hK ha ht hτ hS ?_
  filter_upwards [ae_cut35 hK ha C] with x hx
  filter_upwards [(hJ C _ (hx (τ x.1)).1).2] with y hy
  show pathM35 y.1 = pathM35 (jointDisk K 0 ((C, x.1.atCut a (τ x.1)), y.2))
  rw [hy]

end IGBlueprint.Lib.N35_3
