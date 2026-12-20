import IGBlueprint.Lib.N21_2MixtureMean
import IGBlueprint.Lib.N21_2RationalKernel

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric

/-- A single disk kernel and common Borel mean, with all rational-record
stopped Green laws and a measurable all-time sealed mean certificate. -/
theorem exists_common_stopped_mean (p : Seed) (hp : p.good) :
    ∃ L : CircleWord→Measure DiskPair,DiskKernels p.q p.b p.C L ∧
    (    ∀ a : CircleWord,a.ordered→¬a.killed→
      ∃ M : Radial×ℝ≥0→DiskField,Measurable M ∧
      (∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) a,r.sealedMeans a p.q p.b p.C (fun t=>M (r,t)) ∧
        ∀ φ : DiskTest,ContinuousOn (fun t=>M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) ∧
      ∀ τ : Radial→ℝ≥0,RationalRecordStop (radial p.q (p.b/Real.sqrt p.q) a) τ→
        let ν := (L a).restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        GreenGiven ν (readSigma ν (fun x : DiskPair=>x.1.record a (τ x.1))) Prod.snd (fun x=>M (x.1,τ x.1)) (fun x=>x.1.residual (τ x.1)) ∧
        Given ν (fun x : DiskPair=>x.1.record a (τ x.1)) (fun x=>(x.1.rest (τ x.1),x.1.rechart (a.strength p.q) (chi p.q) p.b (τ x.1) x.2)) (fun z=>L z.2.2) ) ∧
    ∃ A : ((ℝ×ℝ)×Radial)×ℝ≥0→DiskField,Measurable A ∧
      (∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ τ : Radial→ℝ≥0,RationalRecordStop (radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ)) τ →
        let a := CircleWord.reciprocal w v p.ρ
        GreenGiven (L a) (readSigma (L a) (fun x : DiskPair=>x.1.record a (τ x.1))) Prod.snd
          (fun x=>A (((w,v),x.1),τ x.1)) (fun x=>x.1.residual (τ x.1))) ∧
      ∃ E : Set ((ℝ×ℝ)×Radial),MeasurableSet E ∧
      (∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),((w,v),r)∈E) ∧
      ∀ (u : ℝ×ℝ) (r : Radial), (u,r)∈E → r.valid → r.life=⊤ →
        Continuous r.W ∧ (∀ i,Continuous (r.V i)) →
        r.sealedMeans (CircleWord.reciprocal u.1 u.2 p.ρ) p.q p.b p.C (fun t=>A ((u,r),t)) ∧
        ∀ φ : DiskTest,Continuous (fun t=>A ((u,r),t) φ) := by
  obtain ⟨L,hL,hRat⟩ := exists_diskKernels_rational_common p.q p.b p.C hp.1
  obtain ⟨A,hA,hRead,E,hE,hAE,hS⟩ := exists_reciprocal_mean_certificate_common p hp
  refine ⟨L,hL,?_,A,hA,?_,E,hE,hAE,hS⟩
  · intro a ha hk
    obtain ⟨M,hM,hSeal,_,hR⟩ := hRat a ha hk
    exact ⟨M,hM,hSeal,hR⟩
  · intro w v hw τ hτ a
    have ha : a.ordered := reciprocal_ordered hw
    have hk : ¬a.killed := N21_3.sw_not_killed (w:=w) (v:=v) (k:=1) p.ρ hp.2
    obtain ⟨M,hMm,hSeal,hStop,hR⟩ := hRat a ha hk
    have hQ : (L a).map Prod.fst=radial p.q (p.b/Real.sqrt p.q) a := (hL.2 a ha).1.1
    have hC := ae_reciprocal_cont_live p hp hw
    rw [neg_seed_μ] at hC
    have hC' := ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hC)
    have hRestrict (T : Radial→ℝ≥0) :
        (L a).restrict {x : DiskPair|(T x.1:ℝ≥0∞)<x.1.life}=L a := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [hC'] with x hx
      exact hx.2.symm ▸ ENNReal.coe_lt_top
    have hW : ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) a,∀ φ : DiskTest,Continuous (fun t=>M (r,t) φ) := by
      filter_upwards [hSeal,hC] with r hr hc φ
      simpa [hc.2,ENNReal.coe_lt_top,continuousOn_univ] using hr.2 φ
    have hLim (φ : DiskTest) (t : ℝ≥0) := by
      have h := hStop (fun _=>t) (radialRecordStop_const _ t)
      dsimp only at h
      rw [hRestrict (fun _=>t)] at h
      exact disk_mean_limits_of_mart p hp hL hw hMm φ t (h.2.1.1 φ)
    have hEq := ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hRead hw hMm hW hLim)
    have h := hR τ hτ
    dsimp only at h
    rw [hRestrict τ] at h
    apply disk_greenGiven_mean_congr h.1
    filter_upwards [hEq] with x hx
    exact (hx (τ x.1)).symm

end IGBlueprint.Lib.N21_2
