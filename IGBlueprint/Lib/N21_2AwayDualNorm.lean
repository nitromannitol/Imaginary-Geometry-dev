import IGBlueprint.Lib.N21_2ResidualCov
import IGBlueprint.Lib.N21_2NearZeroNorm

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric QuantumZipper QuantumZipper.K3 InteractingSLE.LocalSets
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- A smooth density supported away from zero has finite dual energy
on the entire physical residual, including all bounded components. -/
theorem away_zero_dualNorm_finite {e : PlaneRay} (he : e.generated) (t : ℝ)
    (φ : PlaneTest) (hφ : (0:ℂ)∉tsupport φ) :
    dualNormSq (e.outside t) (zeroSpace (e.outside t)) (testMeasPos φ)<⊤ := by
  obtain ⟨n,hn⟩ := compact_subset_entrance φ.hasCompactSupport.isCompact hφ
  obtain ⟨m,hm⟩ := exists_nat_gt (-t)
  let k := max n m
  let s : ℝ := -(k:ℝ)
  have hst : s≤t := by
    have h : (m:ℝ)≤k := by exact_mod_cast le_max_right n m
    dsimp [s]
    linarith
  let V := e.outside t
  let U := e.exterior s
  have hs := ((he s).2.2.2 s le_rfl).2.1.1
  have hV : IsOpen V := (isClosed_trace e t (he t).1 (he t).2.2.1).isOpen_compl
  have hU : IsOpen U := by rw [show U=points (physicalExterior e s) from (points_physicalExterior he s).symm];exact (physicalExterior e s).isOpen
  have hVC : IsOpen (V\U) := by
    have hO := isOpen_compl_diff_planePart (isClosed_trace e s (he s).1 (he s).2.2.1) hs.1.1.2.1.1
    have heq : V\U=V∩((e.trace s)ᶜ\U) := by
      ext z
      constructor
      · intro hz
        exact ⟨hz.1,fun h=>hz.1 (trace_mono e hst h),hz.2⟩
      · intro hz
        exact ⟨hz.1,hz.2.2⟩
    rw [heq]
    exact hV.inter hO
  have hSupp : tsupport φ⊆U := hn.trans ((show points (entranceWindow n)⊆points (entranceWindow k) from entranceWindow_mono (le_max_left n m)).trans (entranceWindow_subset_exterior he k))
  let C := V∩U
  have hC : IsOpen C := hV.inter hU
  have hCV : C⊆V := inter_subset_left
  have hdiff : V\C=V\U := by ext z;unfold C;simp only [Set.mem_sdiff,mem_inter_iff];tauto
  have hμ : testMeasPos φ (V\C)=0 := by
    rw [hdiff]
    exact measure_mono_null (fun z hz=>hz.2) (withDensity_ofReal_compl_eq_zero hU
      (fun z hz=>image_eq_zero_of_notMem_tsupport (fun h=>hz (hSupp h))))
  haveI : IsFiniteMeasure (testMeasPos φ) := (isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  rw [dualNormSq_eq_clopen_restrict hV hC hCV (hdiff.symm ▸ hVC) _ hμ]
  apply lt_of_le_of_lt (dualNormSq_zeroSpace_mono hC (show C⊆U from inter_subset_right))
  let ψ : Test (physicalExterior e s) := ⟨φ,φ.contDiff,φ.hasCompactSupport,by change tsupport φ⊆points (physicalExterior e s);rw [points_physicalExterior he];exact hSupp⟩
  have hJ := exterior_jCoord_bij he s
  have hpair (f : ℂ→ℝ) (hf : f∈zeroSpace puncDisc) :
      ∫ y,f y∂testMeasPos (confPushTest hJ ψ)=∫ y,f y∂((testMeasPos ψ).restrict (physicalExterior e s) |>.map (e.jCoord s)) :=
    integral_pos_transport_measure hJ ψ f hf.1.continuous
  have hEq := dualNormSq_transport hJ hpair
  rw [show U=points (physicalExterior e s) from (points_physicalExterior he s).symm]
  change dualNormSq (↑(physicalExterior e s)) (zeroSpace (↑(physicalExterior e s))) (testMeasPos ψ)<⊤
  rw [← hEq]
  have hsub : puncDisc≤dWin := by change (puncDisc:Set ℂ)⊆points dWin;rw [points_diskWin];exact fun _ hz=>hz.1
  have hD : (puncDisc:Set ℂ)⊆D := fun _ hz=>hz.1
  apply lt_of_le_of_lt (dualNormSq_zeroSpace_mono puncDisc.isOpen hD)
  let f := asTest dWin (confPushTest hJ ψ)
  have hF : (f:ℂ→ℝ)=confPushTest hJ ψ := funext (asTest_apply_of_le hsub _)
  rw [← hF,← points_diskWin]
  exact ((diskWin_admissible f).1).2.2

end IGBlueprint.Lib.N21_2
