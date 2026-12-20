import IGBlueprint.Lib.N21_2BanksAll
import IGBlueprint.Lib.N20_2ColD
import InteractingSLE.Spec.Sec7.LocalExtLPre

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory Metric LQGMetric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair RadSew
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)
open InteractingSLE.GFF (bumpTest bumpMass)
open InteractingSLE.WangWu (ratPt)

theorem radial_sealed_mono {r : Radial} (hv : r.valid) (hl : r.life=⊤)
    {s t : ℝ≥0} (hst : s≤t) : r.residual s\r.dom s⊆r.residual t\r.dom t := by
  intro z hz
  refine ⟨⟨hz.1.1,?_⟩,fun h=>hz.2 (radial_dom_subset_before hst h)⟩
  rintro ⟨u,hu,he⟩
  by_cases h : u ≤ s
  · exact hz.1.2 ⟨u,⟨zero_le,h⟩,he⟩
  · have htip := N20_2.radialTip_mem_closure (hv.2 u (hl.symm ▸ ENNReal.coe_lt_top))
    have hclosed := closure_mono (radial_dom_subset_before (r:=r) (le_of_not_ge h))
    exact (Set.disjoint_left.1 (radial_residual_open hv (show (s:ℝ≥0∞)<r.life from hl.symm ▸ ENNReal.coe_lt_top)).2.2 hz)
      (he ▸ hclosed htip)

/-- Countably many dyadic local tests suffice for the sealed mean
prescription, provided the distribution path is weakly continuous. -/
theorem sealedMeans_of_dyadic {r : Radial} (hv : r.valid) (hl : r.life=⊤)
    (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (a : CircleWord) (q b C : ℝ) (M : ℝ≥0→DiskField)
    (hW : ∀ φ : DiskTest,Continuous (fun t=>M t φ))
    (hH : ∀ (i : DiskBasisIndex) (j : ℕ×ℕ) (m k : ℕ),
      tsupport (diskLocalTest i j)⊆r.residual (dyad m k) →
        M (dyad m k) (dirTest (diskLocalTest i j))=0)
    (hB : ∀ (m k : ℕ) (i : ℚ×ℚ×ℚ),0<(i.2.2:ℝ) →
      closedBall (ratPt i.1 i.2.1) i.2.2⊆r.dom (dyad m k) →
        M (dyad m k) (diskRationalBump i)=r.survivorMean a q b C (dyad m k) (ratPt i.1 i.2.1)*((i.2.2:ℝ)^2*bumpMass))
    (hS : ∀ (i : DiskBasisIndex) (j : ℕ×ℕ) (m k m' k' : ℕ),dyad m k<dyad m' k' →
      tsupport (diskLocalTest i j)⊆r.residual (dyad m k)\r.dom (dyad m k) →
      M (dyad m k) (diskLocalTest i j)=M (dyad m' k') (diskLocalTest i j)) :
    r.sealedMeans a q b C M := by
  have hLive (t : ℝ≥0) : (t:ℝ≥0∞)<r.life := hl.symm ▸ ENNReal.coe_lt_top
  have hH' (t : ℝ≥0) : HarmonicDist (M t) (r.residual t) := by
    refine disk_harmonicDist_of_localTests (radial_residual_open hv (hLive t)).1 sdiff_subset fun i hi j=>?_
    have hz (m : ℕ) : M (dyad m (flr m t)) (dirTest (diskLocalTest i j))=0 := by
      apply hH
      have hsub : r.residual t⊆r.residual (dyad m (flr m t)) := fun _ hz=>⟨hz.1,fun h=>hz.2 (image_mono (Icc_subset_Icc_right (dyad_flr_le m t)) h)⟩
      exact (diskLocalTest_support i j).trans (hi.trans hsub)
    exact tendsto_nhds_unique (((hW _).tendsto t).comp (tendsto_dyad_flr t)) (tendsto_const_nhds.congr (fun m=>(hz m).symm))
  have hB' (t : ℝ≥0) : Represents (M t) (r.dom t) (r.survivorMean a q b C t) := by
    have hO : IsOpen (r.dom t) := RadGen.isOpen_radialDomain (contW hc.1 t)
    have hOD : r.dom t⊆(dWin:Set ℂ) := by rw [show (dWin:Set ℂ)=D from points_diskWin];exact fun _ hz=>radialDomain_subset_D hz
    have hsub : r.dom t⊆r.residual t := by change radialDomain r.W t⊆D\r.trace t; rw [(hv.2 t (hLive t)).2.2.2.2.2];exact connectedComponentIn_subset _ _
    have hHd : HarmonicDist (M t) (r.dom t) := by
      obtain ⟨g,hg,hr⟩ := hH' t
      exact ⟨g,hg.mono hsub,fun φ hp=>hr φ (hp.trans hsub)⟩
    apply disk_represents_of_rationalBump hO hOD hHd (survivorMean_harmonic r hc.1 a q b C t)
    intro i hδ hi
    let z := ratPt i.1 i.2.1
    let δ : ℝ := i.2.2
    have hBD := hi.trans hOD
    have he : diskRationalBump i=bumpTest z hδ hBD := dif_pos ⟨hδ,hBD⟩
    have hz := hi (mem_closedBall_self hδ.le)
    rw [he,radial_survivorMean_bump r hc.1 a q b C t hδ hBD hi,← he]
    let ns (m : ℕ) := dyad m (flr m t)
    have hns : Tendsto ns atTop (𝓝 t) := tendsto_dyad_flr t
    have hnI (m : ℕ) : ns m∈Icc (0:ℝ≥0) t := ⟨zero_le,dyad_flr_le m t⟩
    have hnsI : Tendsto ns atTop (𝓝[Icc 0 t] t) := tendsto_nhdsWithin_iff.2 ⟨hns,Eventually.of_forall hnI⟩
    have hM : Tendsto (fun u=>r.survivorMean a q b C u z) (𝓝[Icc 0 t] t) (𝓝 (r.survivorMean a q b C t z)) :=
      radial_survivorMean_continuousOn r a q b C hc t hz t ⟨zero_le,le_rfl⟩
    apply tendsto_nhds_unique (((hW _).tendsto t).comp hns)
    apply ((hM.comp hnsI).mul_const (δ^2*bumpMass)).congr
    intro m
    exact (hB m (flr m t) i hδ (hi.trans (radial_dom_subset_before (dyad_flr_le m t)))).symm
  refine fun t ht=>⟨hB' t,hH' t,?_⟩
  intro s hst φ hφ
  let O := r.residual s\r.dom s
  have hO : IsOpen O := (radial_residual_open hv (hLive s)).2.1
  have hOD : O⊆D := fun _ h=>h.1.1
  obtain ⟨i,hi,hio⟩ := exists_diskLocalWindow φ.hasCompactSupport.isCompact hO hφ hOD
  let U := diskLocalWindow i
  let inc : Test U→L[ℝ] DiskTest := TestFunction.monoCLM ℝ
  have hEq (j : ℕ×ℕ) : M s (diskLocalTest i j)=M t (diskLocalTest i j) := by
    let ns (m : ℕ) := dyad m (⌈(2:ℝ≥0)^m*s⌉₊+1)
    let nt (m : ℕ) := dyad m (flr m t)
    have hns : Tendsto ns atTop (𝓝 s) := InteractingSLE.LocalExt.tendsto_dyadicTime_ceil_succ s
    have hnt : Tendsto nt atTop (𝓝 t) := tendsto_dyad_flr t
    have hsle (m : ℕ) : s≤ns m := (InteractingSLE.LocalExt.lt_dyadicTime_ceil_succ s m).le
    have hlt : ∀ᶠ m in atTop,ns m<nt m := hns.eventually_lt hnt hst
    apply tendsto_nhds_unique (((hW _).tendsto s).comp hns)
    apply (((hW _).tendsto t).comp hnt).congr'
    filter_upwards [hlt] with m hm
    exact (hS i j m _ m _ hm ((diskLocalTest_support i j).trans (hio.trans (radial_sealed_mono hv hl (hsle m))))).symm
  have he (ψ : Test U) : (inc ψ:ℂ→ℝ)=ψ := by
    unfold inc
    rw [TestFunction.monoCLM_apply,if_pos ⟨le_rfl,diskLocalWindow_le i⟩]
  have hdist : (M s).comp inc=(M t).comp inc := by
    apply injective_distOn_pairings U
    funext j
    exact hEq j
  let ψ : Test U := ⟨φ,φ.contDiff,φ.hasCompactSupport,hi⟩
  have hψ : inc ψ=φ := TestFunction.ext fun z=>congrFun (he ψ) z
  have hh := congrArg (fun T : Fld U=>T ψ) hdist
  change M s (inc ψ)=M t (inc ψ) at hh
  rwa [hψ] at hh

end IGBlueprint.Lib.N21_2
