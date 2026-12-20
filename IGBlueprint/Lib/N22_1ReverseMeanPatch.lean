import IGBlueprint.Lib.N22_1CutoffPatch
import IGBlueprint.Lib.N22_1GroundedMean

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2MultiplierRiesz

/-- The given compact cutoff can patch an arbitrary distribution on the
trace to its prescribed harmonic mean outside. The entire original
local distribution is retained, including any mass on the trace. -/
theorem exists_plane_mean_patch {U : Window} {K : Set ℂ} (hK : IsClosed K)
    (hKU : K⊆points U) {g χ : ℂ→ℝ} (hg : Harmonic Kᶜ g)
    (hχ : plateau K U χ 1) {N : Fld U} (hN : Represents N (points U\K) g) :
    ∃ M : PlaneField,Represents M Kᶜ g ∧ restrictField U M=N := by
  let A : Window := ⟨points U\K,U.isOpen.sdiff hK⟩
  let ψ : Test U := ⟨χ,hχ.1,hχ.2.1,hχ.2.2.1⟩
  let d (z : ℂ) := (1-χ z)*g z
  obtain ⟨O,hO,hKO,hOne⟩ := hχ.2.2.2
  have hd : Continuous d := by
    apply continuous_iff_continuousAt.2
    intro z
    by_cases hz : z∈K
    · have he : d=ᶠ[𝓝 z] 0 := by
        filter_upwards [hO.mem_nhds (hKO hz)] with w hw
        simp [d,hOne hw]
      exact continuousAt_const.congr he.symm
    · exact (continuousAt_const.sub hχ.1.continuous.continuousAt).mul ((hg z hz).1.continuousAt)
  have hdl : LocallyIntegrableOn d (points (⊤:Window)) := hd.locallyIntegrable.locallyIntegrableOn _
  let R : PlaneField := N.comp (cutoff_plane_to_window ψ)
  let M : PlaneField := R+regular ⊤ d
  have hM (φ : PlaneTest) : M φ=N (cutoff_plane_to_window ψ φ)+∫ z,d z*φ z := by
    change N (cutoff_plane_to_window ψ φ)+regular ⊤ d φ=_
    rw [regular_apply hdl]
  have hψF (φ : PlaneTest) : ((cutoff_plane_to_window ψ φ):ℂ→ℝ)=fun z=>φ z*χ z := rfl
  have hRep : Represents M Kᶜ g := by
    intro φ hφ
    have hcut : tsupport (cutoff_plane_to_window ψ φ)⊆points A := by
      refine subset_inter (cutoff_plane_to_window ψ φ).tsupport_subset ?_
      rw [hψF]
      exact tsupport_mul_subset_left.trans hφ
    rw [hM,hN _ hcut,hψF]
    let φ' : Test ⟨Kᶜ,hK.isOpen_compl⟩ := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
    have hi : Integrable (fun z=>g z*φ z) := integrable_mul_test ((show ContinuousOn g Kᶜ from fun z hz=>(hg z hz).1.continuousAt.continuousWithinAt)) φ'
    have hj : Integrable (fun z=>g z*(φ z*χ z)) := by
      let ξ : Test A := ⟨cutoff_plane_to_window ψ φ,(cutoff_plane_to_window ψ φ).contDiff,
        (cutoff_plane_to_window ψ φ).hasCompactSupport,hcut⟩
      have h := integrable_mul_test (((show ContinuousOn g Kᶜ from fun z hz=>(hg z hz).1.continuousAt.continuousWithinAt)).mono (sdiff_subset_compl _ _)) ξ
      simpa only [show (ξ:ℂ→ℝ)=fun z=>φ z*χ z from hψF φ] using h
    have hk : Integrable (fun z=>d z*φ z) := (hd.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    rw [←integral_add hj hk]
    exact integral_congr_ae (ae_of_all _ fun z=>by dsimp [d];ring)
  refine ⟨M,hRep,?_⟩
  apply N25_2.fld_ext
  intro φ
  let φP := testIncl U ⊤ φ
  let ξ := cutoff_plane_to_window ψ φP
  let ζ : Test U := φ-ξ
  have hξ : (ξ:ℂ→ℝ)=fun z=>φ z*χ z := by rw [hψF,coe_testIncl le_top]
  have hζ : (ζ:ℂ→ℝ)=fun z=>φ z*(1-χ z) := by
    funext z
    change φ z-ξ z=_
    rw [congrFun hξ z]
    ring
  have hζsup : tsupport ζ⊆points A := by
    refine subset_inter ζ.tsupport_subset ?_
    intro z hz hzK
    have hzero : (ζ:ℂ→ℝ)=ᶠ[𝓝 z] 0 := by
      filter_upwards [hO.mem_nhds (hKO hzK)] with w hw
      rw [hζ]
      change φ w*(1-χ w)=0
      rw [hOne hw,sub_self,mul_zero]
    exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hz
  rw [restrictField_eq le_top,restrictDist_apply,hM]
  change N ξ+(∫ z,d z*φP z)=N φ
  have hNφ : N φ=N ξ+N ζ := by rw [←map_add,show ξ+ζ=φ from by dsimp [ζ];abel]
  rw [hNφ,hN ζ hζsup]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by
    change d z*φP z=g z*ζ z
    rw [show φP z=φ z from congrFun (coe_testIncl le_top φ) z,congrFun hζ z]
    dsimp [d]
    ring

end IGBlueprint.Lib.N22_1
