import IGBlueprint.Lib.N3_2ExteriorCov
import IGBlueprint.Lib.N3_2MarkedPocketMean

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5K
open IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5KernelMean IGBlueprint.Lib.N4_5ZQ
open InteractingSLE LocalSets LQGMetric QuantumZipper
open InteractingSLE.Theorem14.WalkSide

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The full two-chord conditional mean equals the original holder mean
on every untouched component. The conditioning event is a Borel event
of the holder alone, so the Gaussian tower comparison is applicable. -/
theorem actual_untouched_mean {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    {C Y : Ω → Curve} {f g : Ω → HField} (hC : Measurable C) (hf : Measurable f)
    (hp : PathOf k w P f C) {s : Side}
    (hCY : ∀ᵐ ω ∂P,(C ω).Simple ∧ halfChord (C ω) ∧ Pasted (C ω) (Y ω) s)
    {𝒦 : MeasurableSpace Ω} (h𝒦 : 𝒦 ≤ mΩ) (hC𝒦 : Measurable[𝒦] C) (hg : Measurable[𝒦] g)
    (hG : @IsCondZeroBoundaryGFF Ω mΩ P 𝒦
      (fun ω=>QuantumZipper.H\((C ω).finiteTrace∪(Y ω).finiteTrace)) (fun ω=>f ω-g ω)) :
    ∀ᵐ ω ∂P,∀ m : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd m (QuantumZipper.H\((C ω).finiteTrace∪(Y ω).finiteTrace))  → 
      (∀ φ : HTest,tsupport φ⊆QuantumZipper.H\((C ω).finiteTrace∪(Y ω).finiteTrace)  → 
        g ω φ=∫ z,m z*φ z)  → 
      ∀ p : Pocket,p.eligible w (C ω)  →  p.side≠s  →  PointMean k w p m := by
  letI : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
  let 𝒢 := MeasurableSpace.comap C (inferInstance : MeasurableSpace Curve)
  letI : MeasurableSpace Ω := mΩ
  have hle : 𝒢≤𝒦 := hC𝒦.comap_le
  have hle' : 𝒢 ≤ mΩ := hle.trans h𝒦
  have hCm : Measurable[𝒢] C := Measurable.of_comap_le le_rfl
  obtain ⟨M,hMm,hMp,hmean,hχ⟩ := actual_observable_pocket_kernel hk hw
  have hClaw : P.map C=(paired k w).map Prod.fst := by
    rw [←hp.2,Measure.map_map measurable_fst (hC.prodMk hf)]
    rfl
  have hm := ae_of_ae_map hC.aemeasurable (hClaw.symm ▸ hMp)
  have hscale (a : ℝ) (c : Curve) (φ : HTest) : kernelMean k w (a • φ) c=a*kernelMean k w φ c := by
    unfold kernelMean
    simp only [map_smul,smul_eq_mul,integral_const_mul]
  have htest (φ : HTest) (n j : ℕ) : ∀ᵐ ω ∂P,untouchedTestEvent s n j φ (C ω)  → 
      g ω φ=kernelMean k w φ (C ω) := by
    let E := {ω : Ω | untouchedTestEvent s n j φ (C ω)}
    have hE : MeasurableSet[𝒢] E := (measurable_untouchedTestEvent s n j φ).preimage hCm
    have hcos (i : ℕ) : ∀ᵐ ω ∂P,ω∈E → 
        Real.cos (((i:ℝ)+1)⁻¹*(g ω φ-kernelMean k w φ (C ω)))=1 := by
      let a : ℝ := ((i:ℝ)+1)⁻¹
      have hMm' : Measurable[𝒢] (fun ω=>kernelMean k w (a • φ) (C ω)) :=
        (measurable_kernelMean (a • φ)).comp hCm
      have hco := center_actual_charFun hle' ((measurable_distOn_apply (a • φ)).comp hf) hMm'
        (actual_chord_charFun hk hw hC hf hp (a • φ))
      have hfi := hG (a • φ)
      simp only [sub_apply] at hfi
      have hcov : ∀ᵐ ω ∂P,ω∈E → 
          zeroGFFTestCov (offTr (C ω)) (a • φ) (a • φ)=
          zeroGFFTestCov (QuantumZipper.H\((C ω).finiteTrace∪(Y ω).finiteTrace)) (a • φ) (a • φ) := by
        filter_upwards [hCY] with ω hω hEω
        obtain ⟨p,hp,hs,hφ⟩ := untouchedTestEvent_spec ⟨hω.1,hω.2.1⟩ hEω
        apply untouched_covariance hω.2.2 hp hs
        exact (tsupport_smul_subset_right (fun _ : ℂ=>a) (⇑φ)).trans hφ
      have H := ae_cos_eq_one_of_condCharFun hle h𝒦 ((measurable_distOn_apply (a • φ)).comp hf)
        hMm' ((measurable_distOn_apply (a • φ)).comp hg) hco hfi hE hcov
      filter_upwards [H] with ω hω hEω
      simpa only [Function.comp_apply,map_smul,hscale,smul_eq_mul,←mul_sub,a] using hω hEω
    filter_upwards [ae_all_iff.2 hcos] with ω hω hEω
    exact sub_eq_zero.1 (eq_zero_of_forall_cos_eq_one fun i=>hω i hEω)
  have htest' : ∀ i : ℚ × ℚ × ℚ,∀ n j : ℕ,∀ᵐ ω ∂P,untouchedTestEvent s n j (ratBump i) (C ω)  → 
      g ω (ratBump i)=kernelMean k w (ratBump i) (C ω) := fun i n j=>htest (ratBump i) n j
  have hmean' : ∀ i : ℚ × ℚ × ℚ,∀ᵐ ω ∂P,∀ p : Pocket,p.eligible w (C ω)  → 
      tsupport (ratBump i)⊆points p.dom → kernelMean k w (ratBump i) (C ω)=∫ z,M (C ω) z*ratBump i z :=
    fun i=>ae_of_ae_map hC.aemeasurable (hClaw.symm ▸ hmean (ratBump i))
  filter_upwards [hm,hCY,ae_all_iff.2 fun i=>ae_all_iff.2 fun n=>ae_all_iff.2 (htest' i n),ae_all_iff.2 hmean'] with ω hM hpair ht hK m hmH hmD p hp hs
  have hsub : points p.dom⊆QuantumZipper.H\((C ω).finiteTrace∪(Y ω).finiteTrace) := by
    intro z hz
    have hz' := (untouched_cell hpair.2.2 hp.1 hs).1 (show pt z∈onSphere p.dom from ⟨z,hz,rfl⟩)
    exact ⟨(pocket_sub_offTr hp.1 hz).1,hz'.2⟩
  have hMP := hM.2 p hp
  have heq := eqOn_of_ratBump p.dom.isOpen (hsub.trans sdiff_subset) (hmH.mono hsub)
    (harmonicOnNhd_pointMean hp.1 hMP) (fun i hi=>by
      obtain ⟨n,j,hE⟩ := untouchedTestEvent_cover ⟨hpair.1,hpair.2.1⟩ hp.1 hs hi
      exact (hmD _ (hi.trans hsub)).symm.trans ((ht i n j hE).trans (hK i p hp hi)))
  obtain ⟨u,hu,he⟩ := hMP
  refine ⟨u,hu,fun z hz=>?_⟩
  have hzP : localCoord p.chart z∈points p.dom := by
    rw [←(IGBlueprint.Lib.N4_5J.pocket_facts hp.1).2.2.2.1]
    exact mem_image_of_mem _ hz
  exact (heq hzP).trans (he z hz)

end IGBlueprint.Lib.N3_2
