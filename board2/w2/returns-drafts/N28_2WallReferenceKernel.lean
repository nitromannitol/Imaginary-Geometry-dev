import IGBlueprint.Lib.N28_2WallCode
import IGBlueprint.Lib.N28_2LocalCodeConsistency
import IGBlueprint.Lib.N28_2CenteredKernel
import IGBlueprint.Lib.N28_2AffineBankField
import LQGMetric.Field.ZeroBoundaryAffine
import IGBlueprint.S27Arrival

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal
open LQGMetric QuantumZipper InteractingSLE.GFF SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N22_1 N21_2 N20_0 PlaneTurn BankTest

/-- A constant-mean window centered at an interior half-plane seed
has proper data. For admissibility use the existing affine Dirichlet
transport to the original subset of the half-plane. -/
theorem centered_halfplane_data {V : Window} (hV : V≤hWin) (hConn : IsConnected (points V))
    {z : ℂ} (hz : z∈points V) (c : ℝ) :
    properData (around V z) (fun _=>c) ∧ points (around V z)=(fun u=>u+z) ⁻¹' points V := by
  have hTop : V≠⊤ := by
    intro he
    have h : (0:ℂ)∈points V := by rw [he];trivial
    have := hV h
    simp [hWin,QuantumZipper.H] at this
  let U := around V z
  have hpts : points U=(fun u=>u+z) ⁻¹' points V := by
    unfold U around
    rw [if_neg hTop]
    exact (V.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
  have hA : (LQGMetric.affOpens 1 z U : Set ℂ)⊆QuantumZipper.H := by
    intro u hu
    change LQGMetric.affMap 1 z u∈points U at hu
    rw [hpts] at hu
    apply hV
    simpa [LQGMetric.affMap] using hu
  have hadm := zbAdmissible_of_subset_H hA
  have hU : ZBAdmissible U := by
    intro φ
    have hK : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
    have hKU : tsupport φ⊆closure (U:Set ℂ) := φ.tsupport_subset.trans subset_closure
    have hpos := QuantumZipper.K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport |>.1
    have hneg := QuantumZipper.K3.isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg |>.1
    have fin : ∀ {μ' μ : Measure ℂ},LQGMetric.AffRel 1 z U μ' μ →
        QuantumZipper.dualNormSq (LQGMetric.affOpens 1 z U) (QuantumZipper.zeroSpace (LQGMetric.affOpens 1 z U)) μ'<⊤ →
        QuantumZipper.dualNormSq U (QuantumZipper.zeroSpace U) μ<⊤ := fun h hlt=>by
      rw [LQGMetric.dualNormSq_affine one_ne_zero h] at hlt
      simpa using hlt
    exact ⟨⟨hpos,⟨_,hK,hKU,testMeasPos_compl_tsupport φ⟩,
      fin (LQGMetric.affRel_testMeasPos one_ne_zero φ) (hadm (LQGMetric.zbPull 1 z one_ne_zero φ)).1.2.2⟩,
      ⟨hneg,⟨_,hK,hKU,testMeasNeg_compl_tsupport φ⟩,
      fin (LQGMetric.affRel_testMeasNeg one_ne_zero φ) (hadm (LQGMetric.zbPull 1 z one_ne_zero φ)).2.2.2⟩⟩
  have h0 : (0:ℂ)∈points U := by rw [hpts];simpa using hz
  have hUtop : U≠⊤ := by
    intro he
    have h : -z∈points U := by rw [he];trivial
    rw [hpts,mem_preimage,neg_add_cancel] at h
    have := hV h
    simp [hWin,QuantumZipper.H] at this
  exact ⟨⟨⟨⟨0,h0⟩,hU⟩,by rw [hpts];exact (Homeomorph.addRight z).isConnected_preimage.2 hConn,
    h0,hUtop,fun _ _=>InnerProductSpace.harmonicAt_const _⟩,hpts⟩

/-- The centered reference half-plane and centered radius-three
trial cap have proper data, with the literal trial cap coordinates. -/
theorem wall_trial_geometry (c : ℝ) :
    properData (around hWin Complex.I) (fun _=>c) ∧
    properData (around (hCap 3) Complex.I) (fun _=>0) ∧
    around (hCap 3) Complex.I≤around hWin Complex.I ∧
    points (around (hCap 3) Complex.I)={w|w+Complex.I∈ball (0:ℂ) 3}∩points (around hWin Complex.I) := by
  have hI : Complex.I∈points hWin := by simp [hWin,QuantumZipper.H]
  have hIc : Complex.I∈points (hCap 3) := by
    rw [points_hCap]
    exact ⟨by simp [QuantumZipper.H],by rw [mem_ball_zero_iff,Complex.norm_I];norm_num⟩
  have hCH : hCap 3≤hWin := fun _ hz=>(mem_of_points_hCap hz).1
  have hHconn : IsConnected (points hWin) := ⟨⟨_,hI⟩,(Complex.convex_halfSpace_im_gt 0).isPreconnected⟩
  have hCconn : IsConnected (points (hCap 3)) := by
    refine ⟨⟨_,hIc⟩,?_⟩
    rw [points_hCap]
    exact ((Complex.convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  obtain ⟨hH,hHpts⟩ := centered_halfplane_data le_rfl hHconn hI c
  obtain ⟨hC,hCpts⟩ := centered_halfplane_data hCH hCconn hIc 0
  refine ⟨hH,hC,?_,?_⟩
  · change points (around (hCap 3) Complex.I)⊆points (around hWin Complex.I)
    rw [hCpts,hHpts]
    exact preimage_mono hCH
  · rw [hCpts,hHpts,points_hCap]
    ext w
    simp [halfDisk,and_comm]

/-- The positive reference wall trial supplies one actual local
field kernel on radius three and a Borel set of full prelanding
normalized stopped codes. Every code in the success set has a
literal reference maximal witness with all original WallTrial tests. -/
theorem exists_wall_reference_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P) {k : ℝ} (hk : flowing k) (e : Side) (J : Set ℝ)
    (hJ : IsOpen J) (hJ0 : 0∈J)
    (hUnique : ∀ n,∀ S S' : Measure (PlaneRay×PlaneField),
      AbsoluteExitLaw (.flow k 0 0) (exhauster (around (hCap 3) Complex.I) n) S →
      AbsoluteExitLaw (.flow k 0 0) (exhauster (around (hCap 3) Complex.I) n) S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) →
      S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S') :
    let U := around hWin Complex.I
    let C := around (hCap 3) Complex.I
    let c := e.sign*lam k
    let μ := maximal (.flow k 0 0) U (fun _=>c)
    ∃ K : Kernel (Fld (hCap 3)) (ℕ→PlaneCode),∃ _ : IsMarkovKernel K,
      ∃ D : Set (ℕ→PlaneCode),MeasurableSet D ∧
        0<∫⁻ h,K h D∂(gffLaw hWin (fun _=>c)).map (restrictField (hCap 3)) ∧
        μ.map (fun x=>moveField (hCap 3) (-Complex.I) 0 x.2)=
          (gffLaw hWin (fun _=>c)).map (restrictField (hCap 3)) ∧
        Given μ (fun x=>moveField (hCap 3) (-Complex.I) 0 x.2) (fun x=>localTrialCode U C x.1) K ∧
        Given μ Prod.snd (fun x=>localTrialCode U C x.1)
          (fun g=>K (moveField (hCap 3) (-Complex.I) 0 g)) ∧
        ∀ d∈D,∃ b : Ray,Ray.consistent (exhauster U) b ∧
          (∀ n,(b n).geometricTo (Ray.endTime U b n)) ∧ (∀ n,b n∈planeCont) ∧
          Ray.rangeAt hWin Complex.I b⊆ball (0:ℂ) 2 ∧
          (∃ s,Ray.fresh hWin Complex.I b s) ∧
          (∃ t∈J,|t|<2 ∧ Ray.lands hWin Complex.I b (realPt t) ∧
            (Passage.ray hWin Complex.I b k 0).wallGap k t c e 0) ∧
          localTrialCode U C b=d := by
  intro U C c μ
  obtain ⟨hU,hC,hCU,hCpts⟩ := wall_trial_geometry c
  have hp := (ordinary_seed_calibration hk).1
  have hE : Exhausts C (exhauster C) := Classical.epsilon_spec (n22_1 (.flow k 0 0) C (fun _=>0) hp hC).2.1
  obtain ⟨D,hD,hPos,hWitness,_⟩ := wall_trial_local_code hk ((n27_1 k hk).1 e J hJ hJ0) hE hCU hCpts hU
  have hMax := maximal_reference_law hp hU
  letI : IsProbabilityMeasure μ := hMax.1.1
  let F := fun x : MaxPair U=>localTrialCode U C x.1
  let R := fun x : MaxPair U=>restrictDist C x.2
  let L := condDistrib F R μ
  have hR : Measurable R := (measurable_restrictDist C).comp measurable_snd
  have hFm : Measurable F := (measurable_localTrialCode U C).comp measurable_fst
  have hL : Given μ R F L := given_condDistrib hR.aemeasurable hFm.aemeasurable
  have hTop : hWin≠⊤ := by
    intro he
    have : (0:ℂ)∈points hWin := by rw [he];trivial
    simp [hWin,QuantumZipper.H] at this
  have hCTop : hCap 3≠⊤ := by
    intro he
    have : (0:ℂ)∈points (hCap 3) := by rw [he];trivial
    exact (lt_irrefl 0) (by simpa using (mem_of_points_hCap this).1)
  have hCH : hCap 3≤hWin := fun _ hz=>(mem_of_points_hCap hz).1
  obtain ⟨K,hK,hGiven,hFactor⟩ := centered_retained_kernel_factor hTop hCTop hCH Complex.I 0 F L hL
  letI := hK
  let G := fun x : MaxPair U=>moveField (hCap 3) (-Complex.I) 0 x.2
  have hMove : (moveField hWin (-Complex.I) 0 : Fld U→Fld hWin)=distPullback (around_translate_bij hTop Complex.I) := by
    funext h
    simpa [N25_2.regular_zero] using moveField_translate_formula hTop Complex.I 0 h
  have hMoveM : Measurable (moveField hWin (-Complex.I) 0 : Fld U→Fld hWin) := hMove.symm ▸ measurable_distPullback _
  have hGcomp : G=(restrictField (hCap 3))∘(moveField hWin (-Complex.I) 0)∘Prod.snd := by
    funext h
    simpa only [neg_zero] using (restrict_helper_move hTop hCH Complex.I 0 h.2).symm
  have hGm : Measurable G := hGcomp.symm ▸ (N25_2.measurable_restrictField hCH).comp (hMoveM.comp measurable_snd)
  have hLaw : μ.map G=(gffLaw hWin (fun _=>c)).map (restrictField (hCap 3)) := by
    rw [hGcomp,←Measure.map_map (N25_2.measurable_restrictField hCH) (hMoveM.comp measurable_snd),
      ←Measure.map_map hMoveM measurable_snd,hMax.2.1,hMove]
    rw [conformal_gffLaw_to_half (around_translate_bij hTop Complex.I) hU.1.2 continuousOn_const]
  have hFull := maximal_trial_code_locality hh hp hk.2 hE hCU hU hUnique
  have hFullK : Given μ Prod.snd F (fun g=>K (moveField (hCap 3) (-Complex.I) 0 g)) :=
    N20_0.given_kernel_congr hFull (ae_of_all _ fun g=>by
      rw [Kernel.comap_apply]
      exact (hFactor g).symm)
  refine ⟨K,hK,D,hD,?_,hLaw,hGiven,hFullK,?_⟩
  · rw [←hLaw]
    letI : IsProbabilityMeasure (μ.map G) := Measure.isProbabilityMeasure_map hGm.aemeasurable
    have h := given_sigmaFinite_pair hGm hFm hGiven
    have hMass := congrArg (fun M : Measure (Fld (hCap 3)×(ℕ→PlaneCode))=>M (univ×ˢD)) h
    rw [Measure.map_apply (hGm.prodMk hFm) (MeasurableSet.univ.prod hD),Measure.compProd_apply_prod MeasurableSet.univ hD,setLIntegral_univ] at hMass
    exact hMass ▸ hPos
  · intro d hd
    obtain ⟨b,hb,hg,hc,hA,hEq⟩ := hWitness d hd
    exact ⟨b,hb,hg,hc,hA.1,hA.2.1,hA.2.2,hEq⟩

end IGBlueprint.Lib.N28_2
