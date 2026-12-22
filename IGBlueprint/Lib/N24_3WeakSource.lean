import IGBlueprint.Lib.N24_3GroundEnergy
import IGBlueprint.Lib.N22_1GroundSource
import LQGMetric.Papers.CONF.S3D127D1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace InnerProductSpace Laplacian
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- Green's second identity on an arbitrary surviving open window
for a function smooth only there. The cutoff is identically one
near the compact test's support, so no boundary regularity of
the physical hull is needed. -/
theorem local_negLap_pairing {D : Window} {δ : ℂ→ℝ}
    (hd : ContDiffOn ℝ 2 δ (points D)) (f : zsSub D) :
    (∫ z,δ z*cmTestOn f z)=∫ z,f.1 z*negLap δ z := by
  obtain ⟨χ,hχd,_,hχc,hχD,hχ1⟩ := QuantumZipper.FrozenMart.exists_cutoff_of_isCompact
    f.2.2.1 D.isOpen f.2.2.2
  let u : ℂ→ℝ := fun z=>χ z*δ z
  have hu : ContDiff ℝ 2 u := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases h : z∈points D
    · exact (hχd.contDiffAt.of_le (by norm_num)).mul (hd.contDiffAt (D.isOpen.mem_nhds h))
    · have hout : z∉tsupport χ := fun h'=>h (hχD h')
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with w hw
      simp [u,hw]
  have he (z : ℂ) (hz : z∈tsupport f.1) : u=ᶠ[𝓝 z] δ := by
    filter_upwards [hχ1 z hz] with w hw
    simp [u,hw]
  have htest : (cmTestOn f : ℂ→ℝ)=fun z=>-(2*Real.pi)⁻¹*Δ f.1 z := by
    funext z
    rw [cmTestOn_apply,cmTest_apply]
    rfl
  have hleft : (∫ z,δ z*cmTestOn f z)=∫ z,u z*cmTestOn f z := by
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      dsimp only
      by_cases hz : z∈tsupport f.1
      · rw [(he z hz).eq_of_nhds]
      · rw [congrFun htest z,laplacian_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero,mul_zero]
  have hright : (∫ z,f.1 z*negLap u z)=∫ z,f.1 z*negLap δ z := by
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      dsimp only
      by_cases hz : z∈tsupport f.1
      · rw [N22_1.negLap_eq_at hu.contDiffAt,
          N22_1.negLap_eq_at (hd.contDiffAt (D.isOpen.mem_nhds (f.2.2.2 hz)))]
        rw [(laplacian_congr_nhds (he z hz)).eq_of_nhds]
      · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]
  have hGreen := LQGMetric.CONF.ZBM.integral_mul_laplacian_comm hu
    (f.2.1.of_le (by norm_num)) f.2.2.1
  calc
    _=∫ z,u z*cmTestOn f z := hleft
    _=-(2*Real.pi)⁻¹*(∫ z,u z*Δ f.1 z) := by
      rw [htest,←integral_const_mul];congr 1;funext z;ring
    _=-(2*Real.pi)⁻¹*(∫ z,f.1 z*Δ u z) := by rw [hGreen]
    _=∫ z,f.1 z*negLap u z := by
      rw [←integral_const_mul]
      congr 1
      funext z
      rw [N22_1.negLap_eq_at hu.contDiffAt]
      ring
    _=_ := hright

end IGBlueprint.Lib.N24_3
