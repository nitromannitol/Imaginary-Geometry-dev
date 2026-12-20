import IGBlueprint.Lib.N21_1DiskWindowCov
import IGBlueprint.Lib.N21_1DiskSewResidual

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew IGBlueprint.Lib.SW
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- The Poisson factor sews exactly through the active conformal map,
including points which are swallowed during the continuation. -/
theorem radial_poisson_sew {r : Radial} {s t : ℝ≥0} {z : ℂ} (hz : z∈r.dom s) :
    r.poisson (s+t) z=(r.rest s).poisson t (r.g s z) := by
  have hiff : z∈r.dom (s+t) ↔ r.g s z∈(r.rest s).dom t := by
    exact mem_radialDomain_add_iff.trans (and_iff_right hz)
  by_cases h : z∈r.dom (s+t)
  · have h' := hiff.1 h
    rw [Radial.poisson,Radial.poisson,if_pos h,if_pos h']
    have he : r.g (s+t) z=(r.rest s).g t (r.g s z) := radialMap_add h
    rw [he]
    rfl
  · rw [Radial.poisson,Radial.poisson,if_neg h,if_neg (fun h' => h (hiff.2 h'))]

/-- Outside the old active component all future Poisson factors vanish. -/
theorem radial_poisson_sew_zero {r : Radial} {s t : ℝ≥0} {z : ℂ} (hz : z∉r.dom s) :
    r.poisson (s+t) z=0 := by
  exact if_neg fun h => hz (mem_radialDomain_add_iff.1 h).1

/-- The Poisson factor is nonnegative throughout the plane for every
radial driver and time. -/
theorem radial_poisson_nonneg (r : Radial) (t : ℝ≥0) (z : ℂ) : 0≤r.poisson t z := by
  unfold Radial.poisson
  split_ifs with h
  · have hm := radialMap_mem h
    have hn : ‖r.g t z*cis (-r.W t)‖<1 := by
      rw [norm_mul,norm_cis,mul_one]
      simpa [D,Metric.mem_ball,dist_zero_right,Radial.g] using hm
    exact re_radQ_nonneg hn
  · exact le_rfl

/-- The complete residual of a continuation carries the correct old
ambient covariance through the active chart, for supported tests. -/
theorem radial_active_chart_cov {r : Radial} (hc : Continuous r.W) {s : ℝ≥0} (O : Window)
    (hOD : (O:Set ℂ)⊆D)
    (φ ψ : Test ⟨r.dom s,RadGen.isOpen_radialDomain (contW hc s)⟩) :
    greenCov (r.inv s '' (O:Set ℂ)) φ ψ = greenCov (O:Set ℂ)
      (confPushTest (show IsConformalBijection (r.g s) (⟨r.dom s,RadGen.isOpen_radialDomain (contW hc s)⟩ : Window) dWin from by
        rw [show (dWin:Set ℂ)=D from points_diskWin];exact radialMap_conformal (contW hc s)) φ)
      (confPushTest (show IsConformalBijection (r.g s) (⟨r.dom s,RadGen.isOpen_radialDomain (contW hc s)⟩ : Window) dWin from by
        rw [show (dWin:Set ℂ)=D from points_diskWin];exact radialMap_conformal (contW hc s)) ψ) := by
  let U : Window := ⟨r.dom s,RadGen.isOpen_radialDomain (contW hc s)⟩
  let V : Window := ⟨r.inv s '' (O:Set ℂ),RadGen.isOpen_image_radialInv (contW hc s) O.isOpen hOD⟩
  have hinv := RadGen.invOn_radial (contW hc s)
  have hbij := RadGen.bijOn_radialInv (contW hc s)
  have hVU : (V:Set ℂ)⊆U := image_subset_iff.2 fun _ h => hbij.mapsTo (hOD h)
  have hg : IsConformalBijection (r.g s) U dWin := by
    rw [show (dWin:Set ℂ)=D from points_diskWin];exact radialMap_conformal (contW hc s)
  have he : r.g s '' (V:Set ℂ)=(O:Set ℂ) := by
    change r.g s '' (r.inv s '' (O:Set ℂ))=(O:Set ℂ)
    rw [image_image]
    exact (Set.image_congr (fun z hz => hinv.1 (hOD hz))).trans (image_id' _)
  have hgo : IsConformalBijection (r.g s) V O := by
    refine ⟨hg.1.mono hVU,?_⟩
    rw [← he]
    exact (hg.2.injOn.mono hVU).bijOn_image
  exact (covariance_conformal_subdomain hg hVU hgo φ ψ).symm

/-- On a chart window of a continuation, the bracket identity holds for
every test compactly supported in the old active domain. -/
theorem window_sewn_green_supported {r : Radial} (hc : Continuous r.W) (hv : r.valid) {s t : ℝ≥0}
    (hs : (s:ℝ≥0∞)<r.life) (hst : ((s+t:ℝ≥0):ℝ≥0∞)<r.life) (hvr : (r.rest s).valid)
    {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow (r.rest s).W T θ A C u)
    (hc0 : chordDriver A C θ (r.rest s).W u T 0=0) {η : ℝ → ℂ}
    (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ (r.rest s).W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) (ht : (t:ℝ)<T) (φ ψ : DiskTest)
    (hφ : tsupport φ⊆r.dom s) (hψ : tsupport ψ⊆r.dom s) :
    IntervalIntegrable (fun v : ℝ => against (r.poisson (s+v.toNNReal)) φ * against (r.poisson (s+v.toNNReal)) ψ) volume 0 t ∧
      ∫ v in (0:ℝ)..t,against (r.poisson (s+v.toNNReal)) φ*against (r.poisson (s+v.toNNReal)) ψ =
        greenCov (r.residual s) φ ψ-greenCov (r.residual (s+t)) φ ψ := by
  let U : Window := ⟨r.dom s,RadGen.isOpen_radialDomain (contW hc s)⟩
  let φU : Test U := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  let ψU : Test U := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hψ⟩
  have hg : IsConformalBijection (r.g s) U dWin := by
    rw [show (dWin:Set ℂ)=D from points_diskWin];exact radialMap_conformal (contW hc s)
  let φ' := confPushTest hg φU
  let ψ' := confPushTest hg ψU
  have hP (v : ℝ≥0) (χ : DiskTest) (hχ : tsupport χ⊆r.dom s) :
      against (r.poisson (s+v)) χ = against ((r.rest s).poisson v)
        (confPushTest hg (⟨χ,χ.contDiff,χ.hasCompactSupport,hχ⟩ : Test U)) := by
    rw [against,against,integral_mul_confPushTest hg]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hz : z∈r.dom s
      · change r.poisson (s+v) z*χ z=(r.rest s).poisson v (r.g s z)*χ z
        rw [radial_poisson_sew hz]
      · have he : χ z=0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hχ h))
        simp [he]
  have hG := window_tested_green hw hc0 hη hηc ht φ' ψ'
  have hEq (v : ℝ) : against (r.poisson (s+v.toNNReal)) φ * against (r.poisson (s+v.toNNReal)) ψ=
      against ((r.rest s).poisson v.toNNReal) φ' * against ((r.rest s).poisson v.toNNReal) ψ' := by
    rw [hP _ φ hφ,hP _ ψ hψ]
  have ht' : (t:ℝ≥0∞)<(r.rest s).life := by
    change (t:ℝ≥0∞)<r.life-(s:ℝ≥0∞)
    rw [lt_tsub_iff_left,← ENNReal.coe_add];exact hst
  let O : Window := ⟨(r.rest s).residual t,(radial_residual_open hvr ht').1⟩
  have hcov0 : greenCov D φ' ψ'=greenCov (r.dom s) φ ψ := by
    have h := zeroGFFTestCov_conformal hg φU ψU
    change greenCov (points dWin) φ' ψ'=greenCov (r.dom s) φ ψ at h
    rwa [points_diskWin] at h
  have hcov1 : greenCov ((r.rest s).residual t) φ' ψ'=greenCov (r.inv s '' (r.rest s).residual t) φ ψ :=
    (radial_active_chart_cov hc O sdiff_subset φU ψU).symm
  refine ⟨hG.1.congr_ae (ae_of_all _ fun v => (hEq v).symm),?_⟩
  calc
    _ = ∫ v in (0:ℝ)..t,against ((r.rest s).poisson v.toNNReal) φ'*against ((r.rest s).poisson v.toNNReal) ψ' :=
      intervalIntegral.integral_congr (fun v _ => hEq v)
    _ = _ := by rw [hG.2,hcov0,hcov1,radial_covariance_sew hc hv hs hst hvr]

end IGBlueprint.Lib.N21_1Pair
