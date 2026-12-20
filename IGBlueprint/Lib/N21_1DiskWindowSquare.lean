import IGBlueprint.Lib.N21_1DiskWindowLIntegral
import IGBlueprint.Lib.N21_1DiskChordSquare

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.SW IGBlueprint.Lib.RadSew IGBlueprint.Lib.N2_2Green
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open QuantumZipper.K3

/-- Pointwise nonnegative radial Poisson factor in a chordal chart,
expressed using the Borel cut factor of any driver agreeing past the
chosen clock time. -/
theorem window_poisson_pkP {r : Radial} {T : ℝ} {θ A C u : ℝ → ℝ}
    (hw : IsWindow r.W T θ A C u) {W' : ℝ → ℝ} {b : ℝ}
    (heq : EqOn (chordDriver A C θ r.W u T) W' (Icc 0 b)) {t : ℝ≥0} (ht : (t:ℝ)≤T)
    (htb : u t<b) {z : ℂ} (hz : z∈D) :
    r.poisson t z=Real.sqrt (udot A θ r.W t)*(-pkP W' (u t) (mob (A 0) (C 0) (cis (θ 0)) z)) := by
  have hu0 := (hw.u_mem ⟨t.2,ht⟩).1
  have hH : mob (A 0) (C 0) (cis (θ 0)) z∈QuantumZipper.H := hw.im_mob0_pos hz
  have hh := fwdHull_congr hu0 htb heq
  have hp := window_poisson_factor hw ht hz
  simp only [InteractingSLE.Ito.fwdMap_congr_of_eqOn_of_le heq htb.le] at hp
  change r.poisson t z = _ at hp
  have hiff : mob (A 0) (C 0) (cis (θ 0)) z∉QuantumZipper.fwdHull (chordDriver A C θ r.W u T) (u t) ↔
      ENNReal.ofReal (u t)<QuantumZipper.swallowTime W' (mob (A 0) (C 0) (cis (θ 0)) z) := by
    have he : mob (A 0) (C 0) (cis (θ 0)) z∉QuantumZipper.fwdHull (chordDriver A C θ r.W u T) (u t) ↔
        mob (A 0) (C 0) (cis (θ 0)) z∉QuantumZipper.fwdHull W' (u t) :=
      Iff.of_eq (congrArg (fun S : Set ℂ => mob (A 0) (C 0) (cis (θ 0)) z∉S) hh)
    exact he.trans (by simp only [QuantumZipper.fwdHull,mem_setOf_eq,hH,true_and,not_le])
  have hpk : pkP W' (u t) (mob (A 0) (C 0) (cis (θ 0)) z)=pk W' (u t) (mob (A 0) (C 0) (cis (θ 0)) z) := pkP_eq hu0 hH
  refine (hp.trans ?_).trans (congrArg (fun x : ℝ => Real.sqrt (udot A θ r.W t)*(-x)) hpk).symm
  by_cases h : ENNReal.ofReal (u t)<QuantumZipper.swallowTime W' (mob (A 0) (C 0) (cis (θ 0)) z)
  · rw [if_pos (hiff.2 h),pk,if_pos h,im_two_div];ring
  · rw [if_neg (fun h' => h (hiff.1 h')),pk,if_neg h];ring

/-- For a test on the initial disk, the extended Poisson integral has
the exact square-root clock multiplier. -/
theorem window_poisson_lintegral {r : Radial} {T : ℝ} {θ A C u : ℝ → ℝ}
    (hw : IsWindow r.W T θ A C u) (hc0 : chordDriver A C θ r.W u T 0=0)
    {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ r.W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) {W' : ℝ → ℝ} {b : ℝ}
    (heq : EqOn (chordDriver A C θ r.W u T) W' (Icc 0 b)) {t : ℝ≥0} (ht : (t:ℝ)≤T)
    (htb : u t<b) (φ : DiskTest) :
    (∫⁻ z,ENNReal.ofReal (r.poisson t z*φ z))=ENNReal.ofReal (Real.sqrt (udot A θ r.W t))*
      ∫⁻ z,ENNReal.ofReal (-pkP W' (u t) z*confPushTest (window_initial_conformal hw hc0 hη hηc) φ z) := by
  rw [lintegral_ofReal_mul_confPushTest (window_initial_conformal hw hc0 hη hηc) φ (fun z => -pkP W' (u t) z),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  by_cases hz : z∈D
  · rw [window_poisson_pkP hw heq ht htb hz]
    rw [mul_assoc,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  · have he : φ z=0 := φ.zero_on_compl (by change z∉points dWin; rwa [points_diskWin])
    simp [he]

/-- The extended square of a tested radial Poisson factor has finite
original-time integral on an initial traced window. -/
theorem window_poisson_lintegral_square_lt_top {r : Radial} {T : ℝ} {θ A C u : ℝ → ℝ}
    (hw : IsWindow r.W T θ A C u) (hc0 : chordDriver A C θ r.W u T 0=0)
    {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ r.W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) {t : ℝ≥0} (ht : (t:ℝ)<T) (φ : DiskTest) (hφ : ∀ z,0≤φ z) :
    ∫⁻ v in Icc 0 (t:ℝ),(∫⁻ z,ENNReal.ofReal (r.poisson v.toNNReal z*φ z))^2 < ⊤ := by
  have ht0 : (0:ℝ)≤(t:ℝ) := t.2
  have htm : (t:ℝ)∈Icc 0 T := ⟨ht0,ht.le⟩
  have hu := hw.u_mem htm
  have hult : u t<u T := hw.strictMonoOn_u htm (right_mem_Icc.2 hw.nonneg) ht
  obtain ⟨b,hbt,hbT⟩ := exists_between hult
  have hb0 : 0≤b := hu.1.trans hbt.le
  let W' := InteractingSLE.YuanCorollary13.extDrive (chordDriver A C θ r.W u T) b
  let η' := InteractingSLE.YuanCorollary13.extTrace (chordDriver A C θ r.W u T) η b
  have hgen : GenTrace W' η' := (hη.isLoewnerTrace_ext hw.continuous_chordDriver hc0 hb0 hbT).genTrace
    (InteractingSLE.YuanCorollary13.continuous_extDrive hw.continuous_chordDriver)
    (InteractingSLE.YuanCorollary13.extDrive_zero hc0 hb0)
  have heq : EqOn (chordDriver A C θ r.W u T) W' (Icc 0 b) := fun s hs => (InteractingSLE.YuanCorollary13.extDrive_eq hs.2).symm
  let φ' := confPushTest (window_initial_conformal hw hc0 hη hηc) φ
  have hφ' := confPushTest_nonneg (window_initial_conformal hw hc0 hη hηc) φ hφ
  let F (v : ℝ) := (∫⁻ z,ENNReal.ofReal (-pkP W' v z*φ' z))^2
  have hF := chord_poisson_lintegral_square_lt_top hgen hu.1 φ' hφ'
  have hwt := hw.restrict htm
  have himg : u '' Icc 0 (t:ℝ)=Icc 0 (u t) := by
    rw [hwt.continuousOn_u.image_Icc_of_monotoneOn ht0 hwt.strictMonoOn_u.monotoneOn,hw.u_zero]
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hwt.u_deriv hwt.strictMonoOn_u.injOn F
  rw [himg] at hJ
  change ∫⁻ v in Icc 0 (u t),F v < ⊤ at hF
  rw [hJ] at hF
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Icc fun v hv => ?_) hF
  have hcoe := Real.coe_toNNReal v hv.1
  have hvT : ((v.toNNReal:ℝ≥0):ℝ)≤T := by rw [hcoe];exact hv.2.trans ht.le
  have hvb : u v.toNNReal<b := by
    rw [hcoe]
    exact (hwt.strictMonoOn_u.monotoneOn hv (right_mem_Icc.2 ht0) hv.2).trans_lt hbt
  rw [window_poisson_lintegral hw hc0 hη hηc heq hvT hvb φ,hcoe,mul_pow]
  have hp := hw.udot_pos ⟨hv.1,hv.2.trans ht.le⟩
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt hp.le,abs_of_pos hp]

/-- The extended square integral also transports exactly through the
old survivor map for supported tests on a restarted window. -/
theorem window_sewn_lintegral_square_lt_top {r : Radial} (hc : Continuous r.W) {s t : ℝ≥0}
    {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow (r.rest s).W T θ A C u)
    (hc0 : chordDriver A C θ (r.rest s).W u T 0=0) {η : ℝ → ℂ}
    (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ (r.rest s).W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) (ht : (t:ℝ)<T) (φ : DiskTest)
    (hφ : tsupport φ⊆r.dom s) (hφ0 : ∀ z,0≤φ z) :
    ∫⁻ v in Icc 0 (t:ℝ),(∫⁻ z,ENNReal.ofReal (r.poisson (s+v.toNNReal) z*φ z))^2 < ⊤ := by
  let U : Window := ⟨r.dom s,RadGen.isOpen_radialDomain (contW hc s)⟩
  let φU : Test U := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  have hg : IsConformalBijection (r.g s) U dWin := by
    rw [show (dWin:Set ℂ)=D from points_diskWin];exact radialMap_conformal (contW hc s)
  let φ' := confPushTest hg φU
  have hφ' := confPushTest_nonneg hg φU hφ0
  have hP (v : ℝ≥0) : (∫⁻ z,ENNReal.ofReal (r.poisson (s+v) z*φ z))=
      ∫⁻ z,ENNReal.ofReal ((r.rest s).poisson v z*φ' z) := by
    rw [show φ'=confPushTest hg φU from rfl,lintegral_ofReal_mul_confPushTest hg]
    apply lintegral_congr
    intro z
    by_cases hz : z∈r.dom s
    · change ENNReal.ofReal (r.poisson (s+v) z*φ z)=ENNReal.ofReal ((r.rest s).poisson v (r.g s z)*φ z)
      rw [radial_poisson_sew hz]
    · have he : φ z=0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hφ h))
      simp [he,φU]
  simp_rw [hP]
  exact window_poisson_lintegral_square_lt_top hw hc0 hη hηc ht φ' hφ'

end IGBlueprint.Lib.N21_1Pair
