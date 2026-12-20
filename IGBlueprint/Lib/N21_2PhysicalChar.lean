import IGBlueprint.Lib.N21_2EarlyCov
import IGBlueprint.Lib.N21_2Lift
import IGBlueprint.Lib.N21_1DiskGaussLaw
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 N21_1Pair LQGMetric
open SupercriticalConformalCovariance.TV QuantumZipper.K3

/-- The exact characteristic function of a disk GFF transported by
a conformal map into a physical observation window. -/
theorem disk_pull_char {V : Window} {f : ℂ→ℂ} {b : ℂ→ℝ} {a : CircleWord} {q C : ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) D) (hb : ContinuousOn b (points V)) (φ : Test V) :
    (∫ h,cis (pullAdd V f b h φ)∂gffLaw dWin (a.harmonic q C))=
      charGaussian (∫ z,(a.harmonic q C (f z)+b z)*φ z)
        (∫ x,φ x*(∫ y,φ y*green2 (f x) (f y))) := by
  obtain ⟨P,hPs,hRule,hInt,hJac⟩ := N4_6FieldCompose.pullAdd_rule (U:=dWin) hd hi (by simpa only [points_diskWin] using hm) hb
  let ψ := P φ
  have hH := (N21_1.harmonic_harmonic a q C).continuousOn
  have hμ := locallyIntegrable_diskHarmonic a q C
  rw [diskGffLaw_eq_map_add hμ]
  have hM : Measurable (fun h : DiskField=>cis (pullAdd V f b h φ)) := by
    have h : (fun h : DiskField=>cis (pullAdd V f b h φ))=
      fun h=>cis (h ψ+∫ z,b z*φ z) := funext fun h=>congrArg cis (hRule h φ)
    rw [h]
    exact ((show Measurable cis from by unfold cis;fun_prop).comp ((measurable_distOn_apply ψ).add_const _))
  rw [integral_map ((N25_2.measurable_add_fld _).aemeasurable) hM.aestronglyMeasurable]
  have hE (h : DiskField) : cis (pullAdd V f b (h+regular dWin (a.harmonic q C)) φ)=
      cis ((∫ z,(a.harmonic q C (f z)+b z)*φ z))*cis (h ψ) := by
    rw [hRule,ContinuousLinearMap.add_apply,N25_2.regular_apply hμ]
    have hI₁ := N4_6FieldCompose.integrable_mul_test (hH.comp hd.continuousOn hm) φ
    have hI₂ := N4_6FieldCompose.integrable_mul_test hb φ
    rw [hInt (a.harmonic q C) φ]
    have he : (fun z=>(a.harmonic q C (f z)+b z)*φ z) =
      (fun z=>a.harmonic q C (f z)*φ z)+(fun z=>b z*φ z) := by funext z;simp [add_mul]
    have hsum : (∫ z,((fun y=>a.harmonic q C (f y)*φ y)+(fun y=>b y*φ y)) z)=
      (∫ z,a.harmonic q C (f z)*φ z)+(∫ z,b z*φ z) := integral_add hI₁ hI₂
    rw [he,hsum,← cis_add]
    congr 1
    ring
  change (∫ h : DiskField,cis (pullAdd V f b (h+regular dWin (a.harmonic q C)) φ)∂gffLaw dWin (fun _=>0))=_
  simp_rw [hE,integral_const_mul]
  have hchar : ∫ h,cis (h ψ) ∂gffLaw dWin (fun _=>0)=charGaussian 0 (greenCov D ψ ψ) := by
    simpa only [cis,mul_comm Complex.I] using disk_initial_char ψ
  rw [hchar]
  have hCov : greenCov D ψ ψ=(∫ x,φ x*(∫ y,φ y*green2 (f x) (f y))) := by
    let ψD : Test ⟨D,RadGen.isOpen_D⟩ := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,by simpa [dWin,win,RadGen.isOpen_D.interior_eq] using ψ.tsupport_subset⟩
    have hc := zeroGFFTestCov_disk_eq_discG one_pos ψD ψD
    change greenCov D ψ ψ=∫ p : ℂ × ℂ,ψ p.1*ψ p.2*discG 0 1 p.1 p.2∂((volume:Measure ℂ).prod volume) at hc
    have hInt' : Integrable (fun p : ℂ × ℂ=>ψ p.1*ψ p.2*discG 0 1 p.1 p.2) ((volume:Measure ℂ).prod volume) := integrable_discG_test_mul one_pos ψD ψD
    rw [hc,integral_prod _ hInt']
    have hinner (x : ℂ) : (∫ y,ψ x*ψ y*discG 0 1 x y)= ψ x*(∫ y,φ y*green2 x (f y)) := by
      have he : (fun y=>ψ x*ψ y*discG 0 1 x y)=fun y=>ψ x*(green2 x y*ψ y) := by
        funext y;rw [green2_eq_discG];ring
      rw [he,integral_const_mul,hInt (green2 x) φ]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun y=>mul_comm _ _)
    simp_rw [hinner]
    have he : (fun x=>ψ x*(∫ y,φ y*green2 x (f y)))=fun x=>(∫ y,φ y*green2 x (f y))*ψ x := by funext x;ring
    rw [he,hInt (fun x=>∫ y,φ y*green2 x (f y)) φ]
    exact integral_congr_ae (ae_of_all _ fun x=>mul_comm _ _)
  rw [hCov]
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast;ring

end IGBlueprint.Lib.N21_2
