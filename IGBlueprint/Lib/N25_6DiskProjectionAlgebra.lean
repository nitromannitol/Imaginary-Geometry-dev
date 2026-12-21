import IGBlueprint.Lib.N21_1DiskCovLinear
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N22_1AmbientLaplacian
import IGBlueprint.Lib.N21_2MixtureMean

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric Complex
open scoped RealInnerProductSpace
open Laplacian
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_1Pair N2_2Integrand
open LQGMetric LQGMetric.MarkovZB QuantumZipper InteractingSLE

theorem disk_cov_dirTest_left {A : Set ℂ} (hA : IsOpen A) (hAD : A⊆D)
    {v : DiskTest} (hv : tsupport v⊆A) (φ : DiskTest) :
    greenCov A (dirTest v) φ=∫ z,v z*φ z := by
  let V : Window := ⟨A,hA⟩
  have hVU : V≤dWin := by
    intro z hz
    change z∈points dWin
    rw [points_diskWin]
    exact hAD hz
  have hU : ZBAdmissible dWin := zbAdmissible_of_isBounded (by
    change Bornology.IsBounded (points dWin)
    rw [points_diskWin]
    exact Metric.isBounded_ball)
  let f : zsSub V := ⟨v,v.contDiff,v.hasCompactSupport,hv⟩
  have he : (dirTest v:ℂ→ℝ)=negLap v := funext (disk_dirTest_spec v).1
  change greenCov (points V) (dirTest v) φ=_
  rw [he]
  exact N22_1.ambient_green_laplacian hU hVU f φ

/-- The Dirichlet inner product follows from the same normalized
Laplacian and the established Cameron--Martin energy identity. -/
theorem disk_cov_dirTest {A : Set ℂ} (hA : IsOpen A) (hAD : A⊆D)
    {v w : DiskTest} (hv : tsupport v⊆A) (_hw : tsupport w⊆A) :
    greenCov A (dirTest v) (dirTest w)=dirPair (points dWin) v w := by
  rw [disk_cov_dirTest_left hA hAD hv]
  let fv : zsSub dWin := ⟨v,v.contDiff,v.hasCompactSupport,v.tsupport_subset⟩
  let fw : zsSub dWin := ⟨w,w.contDiff,w.hasCompactSupport,w.tsupport_subset⟩
  obtain ⟨Ω,_,P,h,hP,hh⟩:=GFFExist.exists_wholePlaneGFF
  letI := hP
  have hi := LQGMetric.MarkovHarm.inner_gradLin hh fw fv
  have hread : (∫ z,v z*dirTest w z)=⟪gradLin dWin fv,gradLin dWin fw⟫ := by
    rw [real_inner_comm,hi]
    congr 1
    funext z
    rw [(disk_dirTest_spec w).1,negLap_eq (w.contDiff.of_le (by simp)),cmTest_apply]
    change v z * (-(2 * Real.pi)⁻¹ * Δ (⇑w) z) = (-(2 * Real.pi)⁻¹ * Δ (⇑w) z) * v z
    ring
  rw [hread,real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ←map_add,←sq,←sq,←sq,N30_2LocalEnergySpace.norm_gradLin_sq,
    N30_2LocalEnergySpace.norm_gradLin_sq,N30_2LocalEnergySpace.norm_gradLin_sq]
  rfl

/-- The actual harmonic representative annihilates every Dirichlet
direction supported in its surviving open set. -/
theorem disk_harmonic_dirTest_zero {A : Set ℂ} (hA : IsOpen A) {M : DiskField}
    (hM : HarmonicDist M A) {v : DiskTest} (hv : tsupport v⊆A) : M (dirTest v)=0 := by
  exact N21_2.disk_harmonicDist_dirTest_zero hA hM v hv

end IGBlueprint.Lib.N25_6
