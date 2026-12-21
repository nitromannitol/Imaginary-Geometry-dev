import IGBlueprint.Lib.N4_5O
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.RationalBallCover
import IGBlueprint.Lib.N4_1ConditionalTerminalGreen
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_1OriginalStageRecord

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Metric LQGMetric QuantumZipper IGBlueprint Classical
open scoped ENNReal NNReal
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


/-- The Borel covariance read for any two original half-plane tests,
obtained by polarization of the countable self-variance reads. -/
def recordCov (φ ψ : HTest) (d : Curve) : ℝ :=
  (recordSelfCov (φ+ψ) d-recordSelfCov φ d-recordSelfCov ψ d)/2

theorem measurable_recordCov (φ ψ : HTest) : Measurable (recordCov φ ψ) := by
  exact (((measurable_recordSelfCov (φ+ψ)).sub (measurable_recordSelfCov φ)).sub
    (measurable_recordSelfCov ψ)).div_const 2

theorem recordCov_read (φ ψ : HTest) {d : Curve} {Γ : Set ℂ}
    (hΓ : IsCompact Γ) (he : d.trace=pt '' Γ) :
    recordCov φ ψ d=greenCov (H\Γ) φ ψ := by
  let D := H\Γ
  have hDo : IsOpen D := QuantumZipper.isOpen_H.sdiff hΓ.isClosed
  have hDH : D⊆H := inter_subset_left
  unfold recordCov
  rw [recordSelfCov_read _ hΓ he,recordSelfCov_read _ hΓ he,recordSelfCov_read _ hΓ he]
  change (QuantumZipper.zeroGFFTestCov D (⇑(φ+ψ : HTest)) (⇑(φ+ψ : HTest))-
    QuantumZipper.zeroGFFTestCov D φ φ-QuantumZipper.zeroGFFTestCov D ψ ψ)/2=QuantumZipper.zeroGFFTestCov D φ ψ
  rw [InteractingSLE.LocalExt.zeroGFFTestCov_add_left hDo hDH (φ+ψ) φ ψ,
    InteractingSLE.LocalExt.zeroGFFTestCov_add_right hDo hDH φ φ ψ,
    InteractingSLE.LocalExt.zeroGFFTestCov_add_right hDo hDH ψ φ ψ,
    InteractingSLE.LocalExt.zeroGFFTestCov_comm hDo hDH ψ φ]
  ring

theorem record_stage_cov_read {a : Stage} (hg : a.generated) {T : ℝ≥0} (hT : 0<T) (hl : a.life=T)
    (φ ψ : HTest) :
    recordCov φ ψ a.path=greenCov (H\(a.η '' Icc 0 T)) φ ψ := by
  have hc : IsCompact (a.η '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hg.1.2.1.mono (fun _ ht => hl.symm ▸ ENNReal.coe_le_coe.2 ht.2))
  exact recordCov_read φ ψ hc (finite_stage_trace hg hT hl)

/-- Transfer the actual conditional covariance identity to a Borel
physical-record equality, without any assumption on the underlying
sample space beyond measurability of the record. -/
theorem launch_record_covariance_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {X : Ω → Stage} {σ : Ω → ℝ≥0∞} {Z : Ω → Curve}
    (hZ : Measurable Z)
    (hgeom : ∀ᵐ ω ∂P, (X ω).generated ∧ Continuous (X ω).W ∧
      0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧ Z ω=A.segment N (X ω).path ∧
      (∀ t<(σ ω).toNNReal,pt ((X ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace))
    (φ ψ : HTest) {C : Curve → ℝ} (hC : Measurable C)
    (hcov : ∀ᵐ ω ∂P, C (Z ω)=greenCov (H\(H∩(X ω).track (σ ω).toNNReal)) φ ψ) :
    ∀ᵐ d ∂P.map Z, C d=recordCov φ ψ (launchRecordMap N A d) := by
  apply (ae_map_iff hZ.aemeasurable (measurableSet_eq_fun hC
    ((measurable_recordCov φ ψ).comp (measurable_launchRecordMap hA)))).2
  filter_upwards [hgeom,hcov] with ω h hcov
  obtain ⟨hg,hW,hpos,hfin,hle,hZ',hbefore,hterm⟩ := h
  let T := (σ ω).toNNReal
  have ht : 0<T := ENNReal.toNNReal_pos hpos.ne' hfin
  have he : (T:ℝ≥0∞)=σ ω := ENNReal.coe_toNNReal hfin
  have hTl : (T:ℝ≥0∞)≤(X ω).life := he.symm ▸ hle
  have hterminal : (T:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η T)∈A.embed '' N.inner.edge.trace := he.symm ▸ hterm
  let a := actualStoppedStage (X ω) T
  obtain ⟨ha,hap,_,_⟩ := actual_launch_record_stage hN hA hg hW ht hTl hbefore hterminal
  have hCov := record_stage_cov_read ha ht (show a.life=T from rfl) φ ψ
  rw [hap,←hZ'] at hCov
  have htrack : a.η '' Icc 0 T=(X ω).track T := by
    unfold Stage.track
    refine image_congr ?_
    intro t ht
    change (X ω).η (min T t)=(X ω).η t
    rw [min_eq_right ht.2]
  rw [htrack] at hCov
  change C (Z ω)=recordCov φ ψ (launchRecordMap N A (Z ω))
  rw [hcov, hCov,show H\(H∩(X ω).track T)=H\(X ω).track T by ext z; simp]

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.recordSelfCov_read
#print axioms IGBlueprint.Lib.N4_1.measurable_recordSelfCov
#print axioms IGBlueprint.Lib.N4_1.launch_record_covariance_ae
