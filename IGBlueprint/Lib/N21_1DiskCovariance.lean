import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.N21_3Green2
import IGBlueprint.Lib.RadSewC
import SupercriticalConformalCovariance.TV.DiskCovariance
import SupercriticalConformalCovariance.ZBConformal.Pullback

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N21_3 (green2 hadK hadF integral_green2_radialMap)
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal SupercriticalConformalCovariance.TV
open LQGMetric QuantumZipper.K3

/-- The radial map is a conformal bijection of the actual survivor
component to the unit disk. -/
theorem radialMap_conformal {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T:ℝ))) :
    IsConformalBijection (radialMap W T) (radialDomain W T) D := by
  refine ⟨fun z hz => (radialMap_deriv_inverse hW hz).differentiableAt.differentiableWithinAt,?_⟩
  have h := RadGen.invOn_radial hW
  refine ⟨fun _ hz => radialMap_mem hz,fun z hz w hw he => ?_,fun v hv => ?_⟩
  · rw [← h.2 hz,← h.2 hw,he]
  · exact ⟨radialInv W T v,(RadGen.bijOn_radialInv hW).mapsTo hv,h.1 hv⟩

theorem green2_eq_discG (x y : ℂ) : green2 x y=discG 0 1 x y := by
  simp [green2,discG]

/-- The signed test covariance in any conformal disk chart, as an
iterated integral of the two-point disk Green kernel. -/
theorem diskCovariance_chart {U : TopologicalSpace.Opens ℂ} {g : ℂ → ℂ}
    (hg : IsConformalBijection g U D) (a b : Test U) :
    greenCov (points U) a b = ∫ x,a x*∫ y,b y*green2 (g x) (g y) := by
  let V : TopologicalSpace.Opens ℂ := ⟨D,RadGen.isOpen_D⟩
  have hg' : IsConformalBijection g U V := hg
  let a' := confPushTest hg' a
  let b' := confPushTest hg' b
  have hcov : greenCov (points U) a b=greenCov D a' b' := (zeroGFFTestCov_conformal hg' a b).symm
  have hGreen : greenCov (points U) a b=∫ p : ℂ × ℂ,a' p.1*b' p.2*discG 0 1 p.1 p.2 ∂((volume : Measure ℂ).prod volume) :=
    hcov.trans (zeroGFFTestCov_disk_eq_discG one_pos a' b')
  rw [hGreen]
  have hFubini : (∫ p : ℂ × ℂ,a' p.1*b' p.2*discG 0 1 p.1 p.2 ∂((volume : Measure ℂ).prod volume))=
      ∫ x,∫ y,a' x*b' y*discG 0 1 x y := integral_prod _ (integrable_discG_test_mul one_pos a' b')
  refine hFubini.trans ?_
  have hinner (x : ℂ) : (∫ y,a' x*b' y*discG 0 1 x y)=
      a' x*(∫ y,b y*green2 x (g y)) := by
    have he : (fun y => a' x*b' y*discG 0 1 x y)=fun y => a' x*(green2 x y*b' y) := by
      funext y
      rw [green2_eq_discG]
      ring
    rw [he,integral_const_mul,integral_mul_confPushTest hg' b (green2 x)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  simp_rw [hinner]
  have he : (fun x => a' x*(∫ y,b y*green2 x (g y)))=
      fun x => (∫ y,b y*green2 x (g y))*a' x := by funext x;ring
  rw [he,integral_mul_confPushTest hg' a (fun x => ∫ y,b y*green2 x (g y))]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- Before a compactly supported test is swallowed, the covariance
loss is exactly its radial Poisson bracket. This is the supported-test
part of the disk field martingale identity. -/
theorem radial_survivor_variance {r : Radial} (hc : Continuous r.W) (T : ℝ≥0) (a : DiskTest)
    (ha : tsupport a⊆r.dom T) :
    greenCov D a a-greenCov (r.dom T) a a=
      ∫ t in (0:ℝ)..T,(against (r.poisson t.toNNReal) a)^2 := by
  have hW := (hc.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (T:ℝ))
  let U : TopologicalSpace.Opens ℂ := ⟨r.dom T,RadGen.isOpen_radialDomain hW⟩
  let V : TopologicalSpace.Opens ℂ := ⟨D,RadGen.isOpen_D⟩
  have hsub : r.dom T⊆D := fun _ hz => IGBlueprint.Lib.RadSew.radialDomain_subset_D hz
  let aU : Test U := ⟨a,a.contDiff,a.hasCompactSupport,ha⟩
  let aV : Test V := ⟨a,a.contDiff,a.hasCompactSupport,ha.trans hsub⟩
  have hid : IsConformalBijection (id : ℂ → ℂ) V D := ⟨differentiableOn_id,bijOn_id _⟩
  have hD := diskCovariance_chart hid aV aV
  have hU := diskCovariance_chart (radialMap_conformal hW) aU aU
  change greenCov D a a=(∫ x,a x*∫ y,a y*green2 x y) at hD
  change greenCov (r.dom T) a a=(∫ x,a x*∫ y,a y*green2 (r.g T x) (r.g T y)) at hU
  have hI : ∀ u∈Icc (0:ℝ) T,InjOn (radialMap r.W u.toNNReal) (r.dom T) := by
    intro u hu x hx y hy he
    have huT : u.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hx' : x∈r.dom u.toNNReal := by
      obtain ⟨z,hz⟩ := hx
      exact ⟨z,IGBlueprint.Lib.N21_3.diskSol_restrict hz huT⟩
    have hy' : y∈r.dom u.toNNReal := by
      obtain ⟨z,hz⟩ := hy
      exact ⟨z,IGBlueprint.Lib.N21_3.diskSol_restrict hz huT⟩
    have hc' := (hc.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (u.toNNReal:ℝ))
    exact (radialMap_conformal hc').2.injOn hx' hy' he
  have hHad := integral_green2_radialMap hW (RadGen.isOpen_radialDomain hW) (RadGen.continuousOn_radialMap hW)
    a.continuous a.hasCompactSupport ha hI
  have hP (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : (∫ x,hadF r.W a (x,t))=against (r.poisson t.toNNReal) a := by
    unfold against
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x∈tsupport a
    · have hx' : x∈r.dom t.toNNReal := by
        obtain ⟨y,hy⟩ := ha hx
        exact ⟨y,IGBlueprint.Lib.N21_3.diskSol_restrict hy (Real.toNNReal_le_iff_le_coe.2 ht.2)⟩
      simp only [hadF,hadK,Radial.poisson,if_pos hx',Radial.g]
      ring
    · change hadF r.W a (x,t)=r.poisson t.toNNReal x*a x
      simp [hadF,image_eq_zero_of_notMem_tsupport hx]
  have hHad' : (∫ x,a x*∫ y,a y*(green2 x y-green2 (r.g T x) (r.g T y)))=
      ∫ t in (0:ℝ)..T,(against (r.poisson t.toNNReal) a)^2 := hHad.trans (intervalIntegral.integral_congr fun t ht => by
    rw [uIcc_of_le (show (0:ℝ)≤(T:ℝ) from T.2)] at ht
    rw [hP t ht])
  rw [hD,hU]
  let K (x y : ℂ) := green2 x y-green2 (r.g T x) (r.g T y)
  let F (p : (ℂ × ℂ) × ℝ) := hadF r.W a (p.1.1,p.2)*hadF r.W a (p.1.2,p.2)
  have hFcont := IGBlueprint.Lib.N21_3.continuousOn_hadF hW (RadGen.isOpen_radialDomain hW)
    (RadGen.continuousOn_radialMap hW) a.continuous ha
  have hFc : ContinuousOn F ((univ : Set (ℂ × ℂ)) ×ˢ Icc 0 (T:ℝ)) :=
    (hFcont.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn (fun p hp => ⟨mem_univ _,hp.2⟩)).mul
      (hFcont.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn (fun p hp => ⟨mem_univ _,hp.2⟩))
  have hFint : Integrable F (((volume : Measure ℂ).prod volume).prod (volume.restrict (Ioc 0 (T:ℝ)))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℂ).prod volume),Measure.prod_restrict]
    have hi := (hFc.mono (prod_mono (subset_univ (tsupport a ×ˢ tsupport a)) subset_rfl)).integrableOn_compact
      (μ := ((volume : Measure ℂ).prod volume).prod (volume : Measure ℝ))
      ((a.hasCompactSupport.isCompact.prod a.hasCompactSupport.isCompact).prod isCompact_Icc)
    refine hi.of_forall_diff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) ?_
    rintro ⟨⟨x,y⟩,t⟩ ⟨⟨_,ht⟩,hn⟩
    by_cases hx : x∈tsupport a
    · have hy : y∉tsupport a := fun hy => hn ⟨⟨hx,hy⟩,Ioc_subset_Icc_self ht⟩
      simp [F,hadF,image_eq_zero_of_notMem_tsupport hy]
    · simp [F,hadF,image_eq_zero_of_notMem_tsupport hx]
  have hpt (x y : ℂ) (hxy : x≠y) : a x*a y*K x y=∫ t in Ioc 0 (T:ℝ),F ((x,y),t) := by
    have he : (∫ t in (0:ℝ)..T,F ((x,y),t))=∫ t in Ioc 0 (T:ℝ),F ((x,y),t) := intervalIntegral.integral_of_le T.2
    rw [← he]
    by_cases hx : x∈tsupport a
    · by_cases hy : y∈tsupport a
      · obtain ⟨u,hu⟩ := ha hx
        obtain ⟨v,hv⟩ := ha hy
        have hn (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : u t≠v t := fun he => hxy (hI t ht (ha hx) (ha hy) (by
          rw [IGBlueprint.Lib.N21_3.radialMap_toNNReal hu ht,IGBlueprint.Lib.N21_3.radialMap_toNNReal hv ht,he]))
        unfold K Radial.g
        rw [radialMap_eq hu,radialMap_eq hv,IGBlueprint.Lib.N21_3.green2_diskSol_sub hu hv hn,
          ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (show (0:ℝ)≤(T:ℝ) from T.2)] at ht
        simp only [F,hadF,IGBlueprint.Lib.N21_3.radialMap_toNNReal hu ht,IGBlueprint.Lib.N21_3.radialMap_toNNReal hv ht]
        ring
      · simp [F,hadF,image_eq_zero_of_notMem_tsupport hy]
    · simp [F,hadF,image_eq_zero_of_notMem_tsupport hx]
  have hne : ∀ᵐ p ∂((volume : Measure ℂ).prod volume),p.1≠p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2
    exact ae_of_all _ fun x => (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure ℂ)) x)).mono fun y hy => by
        exact Ne.symm hy
  have hdiff : Integrable (fun p : ℂ × ℂ => a p.1*a p.2*K p.1 p.2) ((volume : Measure ℂ).prod volume) :=
    hFint.integral_prod_left.congr (hne.mono fun p hp => (hpt p.1 p.2 hp).symm)
  have hi₁ : Integrable (fun p : ℂ × ℂ => a p.1*a p.2*green2 p.1 p.2) ((volume : Measure ℂ).prod volume) := by
    rw [show (fun p : ℂ × ℂ => a p.1*a p.2*green2 p.1 p.2) =
      (fun p : ℂ × ℂ => aV p.1*aV p.2*discG 0 1 p.1 p.2) from funext fun p => by rw [green2_eq_discG];rfl]
    exact integrable_discG_test_mul one_pos aV aV
  have hi₂ : Integrable (fun p : ℂ × ℂ => a p.1*a p.2*green2 (r.g T p.1) (r.g T p.2)) ((volume : Measure ℂ).prod volume) :=
    (hi₁.sub hdiff).congr (ae_of_all _ fun p => by simp only [Pi.sub_apply,K];ring)
  have hdiff' := integral_sub hi₁ hi₂
  have he : (fun p : ℂ × ℂ => a p.1*a p.2*green2 p.1 p.2-a p.1*a p.2*green2 (r.g T p.1) (r.g T p.2))=
      fun p => a p.1*a p.2*K p.1 p.2 := by funext p;unfold K;ring
  rw [he,integral_prod _ hdiff,integral_prod _ hi₁,integral_prod _ hi₂] at hdiff'
  simp_rw [mul_assoc,integral_const_mul] at hdiff'
  exact hdiff'.symm.trans hHad'

end IGBlueprint.Lib.N21_1Pair
