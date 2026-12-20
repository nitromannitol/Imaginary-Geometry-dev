import IGBlueprint.Lib.N21_2JointMeanRead
import IGBlueprint.Lib.N21_1DiskWeakMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric
open scoped NNReal ENNReal Real Classical Distributions
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr enc PCode)

def weakMeanCert (B : CoordJ→PCode) : Prop :=
  (∀ m k, (fun c=>decodeAngle (B c) (dyad m k))∈rangeSet dWin) ∧
  ∀ N n : ℕ,∃ k : ℕ,∀ i j,dyad i j≤(N:ℝ≥0)→∀ c : CoordJ,
    tsupport (comb dWin c : ℂ→ℝ)⊆exhaustK dWin n →
    |decodeAngle (B c) (dyad i j)|≤(k:ℝ)*diskCoordNorm n k c

theorem measurableSet_weakMeanCert : MeasurableSet {B : CoordJ→PCode|weakMeanCert B} := by
  unfold weakMeanCert
  change MeasurableSet ({B : CoordJ→PCode|∀ m k,(fun c=>decodeAngle (B c) (dyad m k))∈rangeSet dWin} ∩
    {B : CoordJ→PCode|∀ N n : ℕ,∃ k : ℕ,∀ i j,dyad i j≤(N:ℝ≥0)→∀ c : CoordJ,
    tsupport (comb dWin c : ℂ→ℝ)⊆exhaustK dWin n →
    |decodeAngle (B c) (dyad i j)|≤(k:ℝ)*diskCoordNorm n k c})
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun m=>MeasurableSet.iInter fun k=>
      (Measurable.of_eval fun c=>measurable_decodeAngle_eval.comp ((measurable_pi_apply c).prodMk measurable_const))
        (measurableSet_rangeSet dWin)
  · simp only [Set.setOf_forall,Set.setOf_exists]
    refine MeasurableSet.iInter fun N=>MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun k=>
      MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter fun ht=>
      MeasurableSet.iInter fun c=>MeasurableSet.iInter fun hc=>?_ 
    have hm : Measurable (fun B : CoordJ→PCode=>decodeAngle (B c) (dyad i j)) := by
      let g (B : CoordJ→PCode) := (B c,dyad i j)
      have hg : Measurable g := (measurable_pi_apply c).prodMk measurable_const
      exact measurable_decodeAngle_eval.comp hg
    exact measurableSet_le hm.abs measurable_const

theorem weakMeanCert_sound {B : CoordJ→PCode} (h : weakMeanCert B) :
    ∀ φ : DiskTest,Continuous (fun t=>pairJInv dWin (fun c=>decodeAngle (B c) t) φ) := by
  let f (t : ℝ≥0) : CoordJ→ℝ := fun c=>decodeAngle (B c) t
  have hf (c : CoordJ) : Continuous (fun t=>f t c) := continuous_decodeAngle _
  have hbound (N n : ℕ) : ∃ k : ℕ,∀ t≤(N:ℝ≥0),∀ c : CoordJ,
      tsupport (comb dWin c : ℂ→ℝ)⊆exhaustK dWin n →
      |f t c|≤(k:ℝ)*diskCoordNorm n k c := by
    obtain ⟨k,hk⟩ := h.2 N n
    refine ⟨k,fun t ht c hc=>?_⟩
    apply le_of_tendsto' (((hf c).abs.tendsto t).comp (tendsto_dyad_flr t))
    exact fun m=>hk m (flr m t) ((dyad_flr_le m t).trans ht) c hc
  have hrange (t : ℝ≥0) : f t∈rangeSet dWin := by
    have hD (m : ℕ) := h.1 m (flr m t)
    have hlim := tendsto_dyad_flr t
    refine ⟨⟨fun c c'=>?_,fun c c' he=>?_⟩,?_⟩
    · have h1 := ((hf (c+c')).tendsto t).comp hlim
      have h2 := (((hf c).add (hf c')).tendsto t).comp hlim
      exact tendsto_nhds_unique h1 (h2.congr fun m=>(hD m).1.1 c c' |>.symm)
    · exact tendsto_nhds_unique (((hf c).tendsto t).comp hlim)
        ((((hf c').tendsto t).comp hlim).congr fun m=>(hD m).1.2 c c' he |>.symm)
    · refine mem_iInter.2 fun n=>?_
      obtain ⟨N,hN⟩ := exists_nat_gt t
      obtain ⟨k,hk⟩ := hbound N n
      refine mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨k,fun c hc=>?_⟩⟩
      simpa [diskCoordNorm,hc] using hk t hN.le c hc
  let M (t : ℝ≥0) := pairJInv dWin (f t)
  have hEval (t : ℝ≥0) (c : CoordJ) : M t (comb dWin c)=f t c := by
    obtain ⟨g,hg⟩ := rangeSet_subset_range dWin (hrange t)
    change pairJ dWin g=f t at hg
    unfold M
    rw [← hg,pairJInv_pairJ]
    rfl
  intro φ
  apply continuous_iff_continuousAt.2 fun t=>?_
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hW := disk_mean_weakContinuous M (S:=Iic (N:ℝ≥0))
    (fun c=>(hf c).continuousOn.congr fun u _=>hEval u c) (fun n=>?_ ) φ
  · exact hW.continuousAt (Iic_mem_nhds hN)
  · obtain ⟨k,hk⟩ := hbound N n
    refine ⟨k,fun u hu c hc=>?_⟩
    rw [hEval]
    exact hk u hu c hc

end IGBlueprint.Lib.N21_2
