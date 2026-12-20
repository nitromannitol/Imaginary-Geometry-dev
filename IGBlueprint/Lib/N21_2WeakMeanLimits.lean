import IGBlueprint.Lib.N21_2JointMeanRead
import IGBlueprint.Lib.N21_2WeakCompact
import IGBlueprint.Lib.N21_2WeakCert

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric
open InteractingSLE.Sec2.Assembly (enc PCode)

theorem disk_mean_limits_of_mart (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hK : DiskKernels p.q p.b p.C L)
    {w v : ℝ} (hw : w-v∈Icc 0 (2*π)) {M : Radial×ℝ≥0→DiskField} (hMm : Measurable M)
    (φ : DiskTest) (t : ℝ≥0)
    (h : let a := CircleWord.reciprocal w v p.ρ
      TendstoInMeasure (L a) (predictableSum (fun x u=>against (x.1.poisson u) φ)
        (fun u x=>x.1.innovation a p.q p.b u) (fun _=>(t:ℝ≥0∞))) atTop
        (fun x=>against (a.harmonic p.q p.C) φ-M (x.1,t) φ)) :
    let a := CircleWord.reciprocal w v p.ρ
    TendstoInMeasure (radial p.q (p.b/Real.sqrt p.q) a)
        (fun n r=>diskPredRead a p.q p.b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial r)) atTop
        (fun r=>against (a.harmonic p.q p.C) φ-M (r,t) φ) := by
  intro a
  have hQ : (L a).map Prod.fst=radial p.q (p.b/Real.sqrt p.q) a := (hK.2 _ (reciprocal_ordered hw)).1.1
  have hm : Measurable (fun r : Radial=>against (a.harmonic p.q p.C) φ-M (r,t) φ) :=
    measurable_const.sub ((measurable_distOn_apply φ).comp (hMm.comp (measurable_id.prodMk measurable_const)))
  have hC : ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) a,r∈RadTransfer.Cont ∧ r.life=⊤ := by
    rw [← neg_seed_μ];exact ae_reciprocal_cont_live p hp hw
  have hC' : ∀ᵐ x∂L a,x.1∈RadTransfer.Cont ∧ x.1.life=⊤ := ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hC)
  have hLim : TendstoInMeasure (L a) (fun n x=>diskPredRead a p.q p.b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial x.1)) atTop
      (fun x=>against (a.harmonic p.q p.C) φ-M (x.1,t) φ) := by
    apply h.congr
    · intro n
      filter_upwards [hC'] with x hx
      exact (diskPredRead_encode a p.q p.b (fun _=>(t:ℝ≥0∞)) φ n hx.1).symm
    · exact ae_of_all _ fun x=>rfl
  rw [← hQ]
  exact (disk_tendstoInMeasure_map_iff measurable_fst
    (fun n=>(measurable_diskPredReadAt a p.q p.b φ n).comp
      (measurable_encodeRadial.prodMk measurable_const)) hm).2 hLim

theorem disk_kernel_mean_limits (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hK : DiskKernels p.q p.b p.C L)
    {w v : ℝ} (hw : w-v∈Icc 0 (2*π)) :
    let a := CircleWord.reciprocal w v p.ρ
    ∃ M : Radial×ℝ≥0→DiskField,Measurable M ∧
      (∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) a,r.sealedMeans a p.q p.b p.C (fun t=>M (r,t)) ∧
        ∀ φ : DiskTest,Continuous (fun t=>M (r,t) φ)) ∧
      ∀ (φ : DiskTest) (t : ℝ≥0),TendstoInMeasure (radial p.q (p.b/Real.sqrt p.q) a)
        (fun n r=>diskPredRead a p.q p.b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial r)) atTop
        (fun r=>against (a.harmonic p.q p.C) φ-M (r,t) φ) := by
  intro a
  obtain ⟨M,hMm,hSeal,hStop⟩ := disk_kernel_weak_mean p hp hK hw
  refine ⟨M,hMm,hSeal,fun φ t=>?_⟩
  have hτ := radialRecordStop_const (radial p.q (p.b/Real.sqrt p.q) a) t
  have h := (hStop (fun _=>t) hτ).2.1 φ
  exact disk_mean_limits_of_mart p hp hK hw hMm φ t h

theorem weakMeanCert_of_continuous (M : ℝ≥0→DiskField)
    (hM : ∀ φ : DiskTest,Continuous (fun t=>M t φ)) :
    weakMeanCert (fun c=>enc (fun t=>M t (comb dWin c))) := by
  refine ⟨fun m k=>?_,fun N n=>?_⟩
  · have he : (fun c=>decodeAngle (enc (fun t=>M t (comb dWin c))) (InteractingSLE.Sec2.Assembly.dyad m k))=
        pairJ dWin (M (InteractingSLE.Sec2.Assembly.dyad m k)) := by
      funext c
      rw [decodeAngle_enc (hM _)]
      rfl
    rw [he]
    exact range_pairJ_subset dWin ⟨_,rfl⟩
  · obtain ⟨k,hk⟩ := weak_mean_compact_bound M hM N n
    refine ⟨k,fun i j ht c hc=>?_⟩
    rw [decodeAngle_enc (hM _)]
    exact hk _ ht c hc

end IGBlueprint.Lib.N21_2
