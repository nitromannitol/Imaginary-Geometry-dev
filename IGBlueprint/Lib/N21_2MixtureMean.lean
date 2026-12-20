import IGBlueprint.Lib.N21_2WeakMeanLimits
import IGBlueprint.Lib.N21_2SealedCertSound
import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N21_2SurvivorRead

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric LQGMetric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 RadSew
open InteractingSLE.Sec2.Assembly (dyad enc PCode)
open InteractingSLE.GFF (bumpMass bumpTest coe_bumpTest tsupport_bumpFun_subset)
open QuantumZipper InteractingSLE LocalSets
open MarkovZB MarkovHarm
open InteractingSLE.WangWu (ratPt)

theorem disk_harmonicDist_dirTest_zero {M : DiskField} {O : Set ℂ} (hO : IsOpen O)
    (h : HarmonicDist M O) (φ : DiskTest) (hφ : tsupport φ⊆O) :
    M (dirTest φ)=0 := by
  obtain ⟨g,hg,hr⟩ := h
  rw [hr _ ((disk_dirTest_spec φ).2.trans hφ)]
  have hZ : (φ:ℂ→ℝ)∈zeroSpace O := ⟨φ.contDiff,φ.hasCompactSupport,hφ⟩
  have h := HarmLoc.integral_mul_cmTest_of_harmonic hO hg (zsTest hZ) hZ.2.2
  simp_rw [(disk_dirTest_spec φ).1,IGBlueprint.Lib.N2_2Integrand.negLap_eq (φ.contDiff.of_le (by simp))]
  exact h

/-- One measurable event and jointly Borel mean read work for every
reciprocal entrance word, allowing disintegration over the random word. -/
theorem exists_reciprocal_mean_certificate_common (p : Seed) (hp : p.good) :
    ∃ A : ((ℝ×ℝ)×Radial)×ℝ≥0→DiskField,Measurable A ∧
      (∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ {M : Radial×ℝ≥0→DiskField},Measurable M →
        (∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),
          ∀ φ : DiskTest,Continuous (fun t=>M (r,t) φ)) →
        (∀ (φ : DiskTest) (t : ℝ≥0),TendstoInMeasure
          (radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ))
          (fun n r=>diskPredRead (CircleWord.reciprocal w v p.ρ) p.q p.b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial r)) atTop
          (fun r=>against ((CircleWord.reciprocal w v p.ρ).harmonic p.q p.C) φ-M (r,t) φ)) →
        ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),∀ t,A (((w,v),r),t)=M (r,t)) ∧
      ∃ E : Set ((ℝ×ℝ)×Radial),MeasurableSet E ∧
      (∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),((w,v),r)∈E) ∧
      ∀ (u : ℝ×ℝ) (r : Radial), (u,r)∈E → r.valid → r.life=⊤ →
        Continuous r.W ∧ (∀ i,Continuous (r.V i)) →
        r.sealedMeans (CircleWord.reciprocal u.1 u.2 p.ρ) p.q p.b p.C (fun t=>A ((u,r),t)) ∧
        ∀ φ : DiskTest,Continuous (fun t=>A ((u,r),t) φ) := by
  obtain ⟨B,hB,A,hA,hAB,hRead⟩ := exists_joint_mean_read p hp
  let Z := (ℝ×ℝ)×Radial
  let a (u : ℝ×ℝ) := CircleWord.reciprocal u.1 u.2 p.ρ
  choose S hSm hS using fun (i : DiskBasisIndex) (j : ℕ×ℕ) (m k : ℕ)=>
    exists_measurable_sealedCert (tsupport (diskLocalTest i j)) (diskLocalTest i j).hasCompactSupport.isCompact (dyad m k)
  let I := {i : ℚ×ℚ×ℚ // 0<(i.2.2:ℝ)}
  letI : Countable I := inferInstance
  choose U hUm hU using fun (m k : ℕ) (i : I)=>
    exists_measurable_survivorBall (ratPt i.1.1 i.1.2.1) i.1.2.2 (dyad m k) i.2.le
  choose R hRm hR using fun (m k : ℕ) (i : I)=>exists_reciprocal_survivor_read p (dyad m k) (ratPt i.1.1 i.1.2.1)
  let W : Set Z := {z|weakMeanCert (fun c=>B c z)}
  let H : Set Z := {z|∀ (i : DiskBasisIndex) (j : ℕ×ℕ) (m k : ℕ),
    residualCert (tsupport (diskLocalTest i j)) (dyad m k) z.2 →
    A (z,dyad m k) (dirTest (diskLocalTest i j))=0}
  let T : Set Z := {z|∀ (m k : ℕ) (i : I),z.2∈U m k i →
    A (z,dyad m k) (diskRationalBump i.1)=R m k i z.2*((i.1.2.2:ℝ)^2*bumpMass)}
  let F : Set Z := {z|∀ (i : DiskBasisIndex) (j : ℕ×ℕ) (m k m' k' : ℕ),dyad m k<dyad m' k' →
    z.2∈S i j m k → A (z,dyad m k) (diskLocalTest i j)=A (z,dyad m' k') (diskLocalTest i j)}
  let E := W∩H∩T∩F
  have hWm : MeasurableSet W := (Measurable.of_eval hB) measurableSet_weakMeanCert
  have hEval (φ : DiskTest) (t : ℝ≥0) : Measurable (fun z : Z=>A (z,t) φ) :=
    (measurable_distOn_apply φ).comp (hA.comp (measurable_id.prodMk measurable_const))
  have hHm : MeasurableSet H := by
    unfold H
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter fun m=>MeasurableSet.iInter fun k=>?_ 
    rw [show {z : Z|residualCert (tsupport (diskLocalTest i j)) (dyad m k) z.2 → A (z,dyad m k) (dirTest (diskLocalTest i j))=0}= (Prod.snd ⁻¹' {r|residualCert (tsupport (diskLocalTest i j)) (dyad m k) r})ᶜ ∪ {z|A (z,dyad m k) (dirTest (diskLocalTest i j))=0} from by ext z; simp [imp_iff_not_or,Set.mem_setOf_eq] <;> rfl]
    exact ((measurable_snd (measurableSet_residualCert _ _)).compl).union
      (measurableSet_eq_fun (hEval _ _) measurable_const)
  have hTm : MeasurableSet T := by
    unfold T
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun m=>MeasurableSet.iInter fun k=>MeasurableSet.iInter fun i=>?_
    rw [show {z : Z|z.2∈U m k i → A (z,dyad m k) (diskRationalBump i.1)=R m k i z.2*((i.1.2.2:ℝ)^2*bumpMass)}=(Prod.snd ⁻¹' U m k i)ᶜ ∪ {z|A (z,dyad m k) (diskRationalBump i.1)=R m k i z.2*((i.1.2.2:ℝ)^2*bumpMass)} from by ext z; simp [imp_iff_not_or,Set.mem_setOf_eq] <;> rfl]
    exact (measurable_snd (hUm m k i)).compl.union
      (measurableSet_eq_fun (hEval _ _) ((hRm m k i).comp measurable_snd |>.mul_const _))
  have hFm : MeasurableSet F := by
    unfold F
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter fun m=>MeasurableSet.iInter fun k=>
      MeasurableSet.iInter fun m'=>MeasurableSet.iInter fun k'=>MeasurableSet.iInter fun _=>?_
    rw [show {z : Z|z.2∈S i j m k → A (z,dyad m k) (diskLocalTest i j)=A (z,dyad m' k') (diskLocalTest i j)}=(Prod.snd ⁻¹' S i j m k)ᶜ ∪ {z|A (z,dyad m k) (diskLocalTest i j)=A (z,dyad m' k') (diskLocalTest i j)} from by ext z; simp [imp_iff_not_or,Set.mem_setOf_eq] <;> rfl]
    exact (measurable_snd (hSm i j m k)).compl.union (measurableSet_eq_fun (hEval _ _) (hEval _ _))
  refine ⟨A,hA,?_,E,((hWm.inter hHm).inter hTm).inter hFm,?_ ,?_⟩
  · intro w v hw M hM hC hL
    exact (hRead hw hM hC hL).mono fun _ hr=>hr.1
  · intro w v hw
    obtain ⟨L,hL⟩ := exists_diskKernels_all p.q p.b p.C hp.1
    obtain ⟨M,hMm,hSeal,hLim⟩ := disk_kernel_mean_limits p hp hL hw
    have hCont := ae_reciprocal_cont_live p hp hw
    rw [neg_seed_μ] at hCont
    have hv := (ae_radial_valid_all (μ:=p.b/Real.sqrt p.q) hp.1 (reciprocal_ordered (ρ:=p.ρ) hw)).mono fun r hr=>hr.1
    filter_upwards [hSeal,hRead hw hMm (hSeal.mono fun r hr=>hr.2) hLim,hCont,hv] with r hr hEq hc hv
    have hl := hc.2
    have hcW := hc.1.1
    have hLive (t : ℝ≥0) : (t:ℝ≥0∞)<r.life := hl.symm ▸ ENNReal.coe_lt_top
    have hwCert := weakMeanCert_of_continuous (fun t=>M (r,t)) hr.2
    have heCode : (fun c=>B c ((w,v),r))=fun c=>enc (fun t=>M (r,t) (comb dWin c)) := funext hEq.2
    have hW' : ((w,v),r)∈W := by change weakMeanCert _;rw [heCode];exact hwCert
    refine ⟨⟨⟨hW',?_⟩,?_⟩,?_⟩
    · intro i j m k hRes
      have hres := (residualCert_iff (diskLocalTest i j).hasCompactSupport.isCompact _ hv hl hcW).1 hRes
      rw [hEq.1]
      exact disk_harmonicDist_dirTest_zero ((radial_residual_open hv (hLive _)).1) ((hr.1 _ (hLive _)).2.1) _ hres
    · intro m k i hU'
      have hball := (hU m k i r hv hl hcW).1 hU'
      have hz := hball (mem_closedBall_self i.2.le)
      rw [hEq.1,hR m k i r hcW hz w v]
      have hBD : closedBall (ratPt i.1.1 i.1.2.1) i.1.2.2⊆(dWin:Set ℂ) := hball.trans (by rw [show (dWin:Set ℂ)=D from points_diskWin];exact fun _ h=>radialDomain_subset_D h)
      have he : diskRationalBump i.1=bumpTest (ratPt i.1.1 i.1.2.1) i.2 hBD := dif_pos ⟨i.2,hBD⟩
      have hSupp : tsupport (bumpTest (ratPt i.1.1 i.1.2.1) i.2 hBD)⊆r.dom (dyad m k) := by
        rw [coe_bumpTest];exact (tsupport_bumpFun_subset i.2).trans hball
      rw [he,(hr.1 _ (hLive _)).1 _ hSupp,← against,
        radial_survivorMean_bump r hcW _ p.q p.b p.C _ i.2 hBD hball]
    · intro i j m k m' k' ht hS'
      rw [hEq.1,hEq.1]
      exact (hr.1 _ (hLive _)).2.2 _ ht _ ((hS i j m k r hv hl hcW).1 hS')
  · intro u r hE hv hl hc
    have hW : ∀ φ : DiskTest,Continuous (fun t=>A ((u,r),t) φ) := by
      intro φ
      have hh := weakMeanCert_sound hE.1.1.1 φ
      exact hh.congr fun t=>by rw [hAB]
    refine ⟨sealedMeans_of_dyadic hv hl hc (a u) p.q p.b p.C (fun t=>A ((u,r),t)) hW ?_ ?_ ?_,hW⟩
    · intro i j m k hres
      exact hE.1.1.2 i j m k ((residualCert_iff (diskLocalTest i j).hasCompactSupport.isCompact _ hv hl hc.1).2 hres)
    · intro m k i hi hball
      have hz := hball (mem_closedBall_self hi.le)
      have he := hE.1.2 m k ⟨i,hi⟩ ((hU m k ⟨i,hi⟩ r hv hl hc.1).2 hball)
      rw [hR m k ⟨i,hi⟩ r hc.1 hz u.1 u.2] at he
      exact he
    · intro i j m k m' k' ht hs
      exact hE.2 i j m k m' k' ht ((hS i j m k r hv hl hc.1).2 hs)

theorem exists_reciprocal_mean_certificate (p : Seed) (hp : p.good) :
    ∃ A : ((ℝ×ℝ)×Radial)×ℝ≥0→DiskField,Measurable A ∧
      ∃ E : Set ((ℝ×ℝ)×Radial),MeasurableSet E ∧
      (∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),((w,v),r)∈E) ∧
      ∀ (u : ℝ×ℝ) (r : Radial), (u,r)∈E → r.valid → r.life=⊤ →
        Continuous r.W ∧ (∀ i,Continuous (r.V i)) →
        r.sealedMeans (CircleWord.reciprocal u.1 u.2 p.ρ) p.q p.b p.C (fun t=>A ((u,r),t)) ∧
        ∀ φ : DiskTest,Continuous (fun t=>A ((u,r),t) φ) := by
  obtain ⟨A,hA,_,E,hE,hAE,hS⟩ := exists_reciprocal_mean_certificate_common p hp
  exact ⟨A,hA,E,hE,hAE,hS⟩

end IGBlueprint.Lib.N21_2
