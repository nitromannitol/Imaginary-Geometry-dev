import IGBlueprint.Lib.N22_1GroundSourceSupport
import IGBlueprint.Lib.N22_1AmbientLaplacian
import LQGMetric.Field.MarkovWeyl3
import LQGMetric.Field.HarmLocA

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2AmbientCov N30_2EnergyDistribution N30_2LocalEnergySpace

/-- The frozen grounded formula represents a genuine harmonic
function on the surviving domain. For each Laplacian test choose
the plateau disjoint from its compact potential support. -/
theorem grounded_represents_harmonic {e : PlaneRay} {U D : Window}
    (p : Seed) (s : ℝ) (hU : ZBAdmissible U) (hDU : D≤U)
    (hD : points D=points U\e.trace s)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (hK : IsCompact (e.trace s)) (hKU : e.trace s⊆points U)
    {M : Fld U} (hM : e.grounded p m s M) :
    ∃ g : ℂ→ℝ,Harmonic (points D) g ∧ Represents M (points D) g := by
  let T := restrictDist D M
  have hT (f : zsSub D) : T (cmTestOn f)=0 := by
    let φ := testIncl D U (cmTestOn f)
    have hφD : tsupport φ⊆points D := by rw [coe_testIncl hDU];exact (cmTestOn f).tsupport_subset
    have hφ : (φ:ℂ→ℝ)=negLap f.1 := by
      funext z
      rw [coe_testIncl hDU,cmTestOn_apply,cmTest_apply,N2_2Integrand.negLap_eq (f.2.1.of_le (by simp))]
      rfl
    let W : Window := ⟨points U\tsupport f.1,U.isOpen.sdiff (isClosed_tsupport f.1)⟩
    have hKW : e.trace s⊆points W := by
      intro z hz
      have hfD : tsupport f.1⊆points D := f.2.2.2
      rw [hD] at hfD
      exact ⟨hKU hz,fun hf=>(hfD hf).2 hz⟩
    obtain ⟨δ,hδ,hδW⟩ := hK.exists_cthickening_subset_open W.isOpen hKW
    obtain ⟨ψ,hψ,hOne⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=W)
      (hK.cthickening (r:=δ)) hδW
    have hPlateau : plateau (e.trace s) U ψ 1 :=
      ⟨ψ.contDiff,ψ.hasCompactSupport,ψ.tsupport_subset.trans sdiff_subset,
        thickening δ (e.trace s),isOpen_thickening,self_subset_thickening hδ _,
        fun z hz=>hOne (thickening_subset_cthickening _ _ hz)⟩
    obtain ⟨S,hS,hSsup⟩ := sourceTerm_test p s hm hM.1 hK.isClosed hKU hPlateau
    have hSψ := (ground_source_support p s hm hM.1 isOpen_thickening
      ((thickening_subset_cthickening _ _).trans (hδW.trans sdiff_subset))
      (fun z hz=>hOne (thickening_subset_cthickening _ _ hz))).1
    have hSdis : Disjoint (tsupport S) (tsupport f.1) := by
      apply Set.disjoint_left.2
      intro z hz hf
      have h := ψ.tsupport_subset (hSψ (by rw [←hS];exact hz))
      exact h.2 hf
    have hφsup : tsupport φ⊆tsupport f.1 := by
      rw [hφ]
      apply closure_minimal _ (isClosed_tsupport f.1)
      intro z hz
      by_contra hn
      have he : f.1=ᶠ[𝓝 z] 0 := by
        filter_upwards [isClosed_tsupport f.1 |>.isOpen_compl.mem_nhds hn] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hh : InnerProductSpace.HarmonicAt f.1 z :=
        (InnerProductSpace.harmonicAt_congr_nhds he).2 (InnerProductSpace.harmonicAt_const 0)
      apply hz
      rw [negLap_eq_at hh.1,hh.2.eq_of_nhds]
      simp
    have hAgainst : against (m+ψ*(e.mean p s-m)) φ=0 := by
      have he : (fun z=>(m+ψ*(e.mean p s-m)) z*φ z)=fun z=>m z*φ z := by
        funext z
        by_cases hz : z∈tsupport φ
        · have hψz := image_eq_zero_of_notMem_tsupport (fun h=> (ψ.tsupport_subset h).2 (hφsup hz))
          simp [hψz]
        · simp [image_eq_zero_of_notMem_tsupport hz]
      unfold against
      rw [he]
      let fP : TestC := ⟨f.1,f.2.1,f.2.2.1,subset_univ _⟩
      have hfP : (cmTest fP : ℂ→ℝ)=φ := by
        funext z
        rw [cmTest_apply,congrFun hφ z,negLap_eq_at (f.2.1.contDiffAt.of_le (by simp))]
        rfl
      rw [←hfP]
      exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hm fP (f.2.2.2.trans hDU)
    have hCov : greenCov (points D) S φ=0 := by
      have hSymm : greenCov (points D) S φ=greenCov (points D) φ S := by
        change zeroGFFTestCov D S φ=zeroGFFTestCov D φ S
        rw [ambient_cov_eq_inner hU hDU,ambient_cov_eq_inner hU hDU,real_inner_comm]
      rw [hSymm,hφ,ambient_green_laplacian hU hDU]
      exact integral_eq_zero_of_ae (ae_of_all _ fun z=>by
        change f.1 z*S z=0
        by_cases hz : z∈tsupport f.1
        · rw [image_eq_zero_of_notMem_tsupport (fun ht=>Set.disjoint_left.1 hSdis ht hz),mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul])
    change M φ=0
    rw [hM.2 ψ hPlateau φ (hD ▸ hφD),hAgainst,←hS,←hD,hCov,add_zero]
  obtain ⟨g,hg,hRep⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T hT
  refine ⟨g,hg,?_⟩
  intro φ hφ
  let ξ : Test D := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  have he : testIncl D U ξ=φ := by ext z;rw [coe_testIncl hDU];rfl
  have hh := hRep ξ
  change M (testIncl D U ξ)=_ at hh
  rwa [he] at hh

end IGBlueprint.Lib.N22_1
