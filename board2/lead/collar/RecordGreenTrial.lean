import IGBlueprint.Lib.N4_5O
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.RationalBallCover
import IGBlueprint.Lib.N4_1ConditionalTerminalGreen

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Metric LQGMetric QuantumZipper IGBlueprint Classical
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1
open N14_1 N4_5O QuantumZipper.K3 InteractingSLE.LocalSets

private theorem compact_ballsU (S : Finset (ℚ × ℚ × ℚ)) : IsCompact (closure (ballsU S)) := by
  let K := ⋃ b ∈ S, closedBall (ctr b) (b.2.2:ℝ)
  have hK : IsCompact K := S.isCompact_biUnion (fun b _ => isCompact_closedBall _ _)
  have hsub : ballsU S⊆K := fun z hz => by
    obtain ⟨b,hb,hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨b,hb,ball_subset_closedBall hz⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

private theorem compact_ball_cover {C D : Set ℂ} (hC : IsCompact C) (hD : IsOpen D) (hCD : C⊆D) :
    ∃ S : Finset (ℚ × ℚ × ℚ),C⊆ballsU S ∧ closure (ballsU S)⊆D := by
  let ι := {b : ℚ × ℚ × ℚ // closedBall (ctr b) (b.2.2:ℝ)⊆D}
  have hcov : C⊆⋃ i : ι,ball (ctr i.1) (i.1.2.2:ℝ) := by
    intro z hz
    obtain ⟨b,_,hb,hzb⟩ := exists_rat_ball hD (hCD hz)
    exact mem_iUnion.2 ⟨⟨b,hb⟩,hzb⟩
  obtain ⟨T,hT⟩ := hC.elim_finite_subcover (fun i : ι => ball (ctr i.1) (i.1.2.2:ℝ)) (fun _=>isOpen_ball) hcov
  let S := T.map (Function.Embedding.subtype _)
  have hC' : C⊆ballsU S := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.1 (hT hz)
    exact mem_iUnion₂.2 ⟨i.1,Finset.mem_map_of_mem _ hi,hzi⟩
  let K := ⋃ b∈S,closedBall (ctr b) (b.2.2:ℝ)
  have hK : IsCompact K := S.isCompact_biUnion (fun b _ => isCompact_closedBall _ _)
  have hsub : ballsU S⊆K := fun z hz => by
    obtain ⟨b,hb,hzb⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨b,hb,ball_subset_closedBall hzb⟩
  have hKD : K⊆D := fun z hz => by
    obtain ⟨b,hb,hzb⟩ := mem_iUnion₂.1 hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.1 hb
    exact i.2 hzb
  exact ⟨S,hC',(closure_minimal hsub hK.isClosed).trans hKD⟩

/-- The countable rational-domain variances recover the covariance
on the entire random open complement of a finite trace. -/
def recordSelfCov (φ : HTest) (d : Curve) : ℝ :=
  (⨆ S : Finset (ℚ × ℚ × ℚ), if closure (ballsU S)⊆H ∧
    Disjoint d.trace (pt '' closure (ballsU S)) then ENNReal.ofReal (greenCov (ballsU S) φ φ) else 0).toReal

theorem measurable_recordSelfCov (φ : HTest) : Measurable (recordSelfCov φ) := by
  unfold recordSelfCov
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iSup
  intro S
  by_cases hS : closure (ballsU S)⊆H
  · have hm := measurableSet_disjoint_trace ((compact_ballsU S).image continuous_pt)
    exact Measurable.ite (by simpa only [hS,true_and] using hm) measurable_const measurable_const
  · simp only [hS,false_and,if_false,measurable_const]

theorem recordSelfCov_read (φ : HTest) {d : Curve} {Γ : Set ℂ}
    (hΓ : IsCompact Γ) (he : d.trace=pt '' Γ) :
    recordSelfCov φ d=greenCov (H\Γ) φ φ := by
  let D := H\Γ
  have hDo : IsOpen D := QuantumZipper.isOpen_H.sdiff hΓ.isClosed
  have hDH : D⊆H := inter_subset_left
  let f (S : Finset (ℚ × ℚ × ℚ)) := if closure (ballsU S)⊆H ∧
      Disjoint d.trace (pt '' closure (ballsU S)) then ENNReal.ofReal (greenCov (ballsU S) φ φ) else 0
  let V := ⨆ S,f S
  have hcond (S : Finset (ℚ × ℚ × ℚ)) :
      (closure (ballsU S)⊆H ∧ Disjoint d.trace (pt '' closure (ballsU S))) ↔
      closure (ballsU S)⊆D := by
    rw [he]
    change (closure (ballsU S)⊆H ∧ Disjoint (OnePoint.some '' Γ) (OnePoint.some '' closure (ballsU S))) ↔ _
    rw [Set.disjoint_image_iff OnePoint.coe_injective]
    constructor
    · rintro ⟨hH,hdis⟩ z hz
      exact ⟨hH hz,fun hg => Set.disjoint_left.1 hdis hg hz⟩
    · intro h
      exact ⟨h.trans hDH,Set.disjoint_left.2 (fun z hz hz' => (h hz').2 hz)⟩
  have hUo (S : Finset (ℚ × ℚ × ℚ)) : IsOpen (ballsU S) := isOpen_biUnion fun _ _=>isOpen_ball
  have hvar : 0≤greenCov D φ φ := InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hDo hDH φ
  have hle : V≤ENNReal.ofReal (greenCov D φ φ) := by
    apply iSup_le
    intro S
    by_cases hS : closure (ballsU S)⊆D
    · have hsub := subset_closure.trans hS
      have h : greenCov (ballsU S) φ φ≤greenCov D φ φ :=
        cov_le_of (hUo S) (hsub.trans hDH) φ hvar
          (fun u hu hE => sup_le_cov hDo hDH φ ⟨hu.1,hu.2.1,hu.2.2.trans hsub⟩ hE)
      simpa only [f,if_pos ((hcond S).2 hS)] using ENNReal.ofReal_le_ofReal h
    · simp only [f,if_neg (fun h => hS ((hcond S).1 h)),zero_le]
  have hfin : V≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hge : greenCov D φ φ≤V.toReal := by
    apply cov_le_of hDo hDH φ ENNReal.toReal_nonneg
    intro u hu hE
    obtain ⟨S,hsub,hS⟩ := compact_ball_cover hu.2.1 hDo hu.2.2
    have hu' : u∈zeroSpace (ballsU S) := ⟨hu.1,hu.2.1,hsub⟩
    have hU := sup_le_cov (hUo S) (subset_closure.trans (hS.trans hDH)) φ hu' hE
    have hF : ENNReal.ofReal (greenCov (ballsU S) φ φ)≤V := by
      rw [←show f S= _ from if_pos ((hcond S).2 hS)]
      exact le_iSup f S
    have hnonneg : 0≤greenCov (ballsU S) φ φ :=
      InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg (hUo S) (subset_closure.trans (hS.trans hDH)) φ
    exact hU.trans (by simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono hfin hF)
  have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hvar] at hle'
  exact le_antisymm hle' hge

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.recordSelfCov_read
#print axioms IGBlueprint.Lib.N4_1.measurable_recordSelfCov
