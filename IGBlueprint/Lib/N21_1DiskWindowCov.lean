import IGBlueprint.Lib.N21_1DiskPoissonChart
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N2_2Green5
import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.SW
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open QuantumZipper.K3
open IGBlueprint.Lib.N2_2Green (pk)

variable {r : Radial} {T : ℝ} {θ A C u : ℝ → ℝ}
    (hw : IsWindow r.W T θ A C u)
    (hc0 : chordDriver A C θ r.W u T 0 = 0) {η : ℝ → ℂ}
    (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ r.W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T)))

include hw hc0 hη hηc

/-- The initial chart is a conformal bijection on the whole disk. -/
theorem window_initial_conformal : IsConformalBijection (mob (A 0) (C 0) (cis (θ 0))) dWin hWin := by
  have hA := hw.A0_pos hc0
  have hgf : ∀ z ∈ D, mobInv (A 0) (C 0) (cis (θ 0)) (mob (A 0) (C 0) (cis (θ 0)) z) = z :=
    fun z hz => mobInv_mob hA.ne' (cis_ne_zero _) (hw.mem_D_ne hz _)
  have hset : (dWin : Set ℂ) = D := points_diskWin
  rw [hset]
  refine ⟨?_, ?_⟩
  · intro z hz
    unfold mob
    exact (((differentiableAt_const _).mul (((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
      ((differentiableAt_const _).sub differentiableAt_id) (hw.mem_D_ne hz _))).add (differentiableAt_const _)).differentiableWithinAt
  · refine ⟨fun _ hz => hw.im_mob0_pos hz,fun z hz w hw' he => ?_,fun v hv => ?_⟩
    · rw [← hgf z hz,← hgf w hw',he]
    · exact ⟨mobInv (A 0) (C 0) (cis (θ 0)) v,hw.mobInv0_mem_D hc0 hη hηc hv,
        hw.mob0_mobInv0 hc0 hη hηc (QuantumZipper.H_subset_Hbar hv)⟩

/-- The initial chart sends the entire residual disk to the entire
residual half-plane, including all disconnected complementary pockets. -/
theorem window_residual_image {t : ℝ≥0} (ht : (t:ℝ)≤T) :
    mob (A 0) (C 0) (cis (θ 0)) '' r.residual t = QuantumZipper.H \ η '' Icc 0 (u t) := by
  have htm : (t:ℝ)∈Icc 0 T := ⟨t.2,ht⟩
  set f : ℂ → ℂ := mob (A 0) (C 0) (cis (θ 0))
  set g : ℂ → ℂ := mobInv (A 0) (C 0) (cis (θ 0))
  set K := η '' Icc 0 (u t)
  have hut := hw.u_mem htm
  have hKH : K⊆QuantumZipper.Hbar := by
    rintro _ ⟨s,hs,rfl⟩
    exact hw.trace_mem_Hbar hc0 hη hηc ⟨hs.1,hs.2.trans hut.2⟩
  have hwt := hw.restrict htm
  have htip : r.trace t = g '' K := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      have hsT : (s:ℝ)≤T := (NNReal.coe_le_coe.2 hs.2).trans ht
      refine ⟨η (u s),⟨u s,?_ ,rfl⟩,(hw.radialTip_eq hc0 hη hηc hsT).symm⟩
      exact clock_mem hwt.nonneg hwt.strictMonoOn_u hwt.u_zero ⟨s.2,hs.2⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      obtain ⟨hs,hus⟩ := invClock_spec hwt.nonneg hwt.continuousOn_u hwt.u_zero hv
      set s := invClock u t v
      refine ⟨s.toNNReal,⟨bot_le,?_⟩,?_⟩
      · rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hs.1];exact hs.2
      · have hsT : ((s.toNNReal:ℝ≥0):ℝ)≤T := by
          rw [Real.coe_toNNReal _ hs.1];exact hs.2.trans ht
        change radialTip r.W s.toNNReal = _
        rw [hw.radialTip_eq hc0 hη hηc hsT,Real.coe_toNNReal _ hs.1,hus]
  have hgf : ∀ z ∈ D, g (f z)=z := fun z hz =>
    mobInv_mob (hw.A0_pos hc0).ne' (cis_ne_zero _) (hw.mem_D_ne hz _)
  change f '' (D \ r.trace t) = _
  rw [htip]
  ext w
  constructor
  · rintro ⟨z,⟨hzD,hzK⟩,rfl⟩
    exact ⟨hw.im_mob0_pos hzD,fun hk => hzK ⟨f z,hk,hgf z hzD⟩⟩
  · rintro ⟨hwH,hwK⟩
    refine ⟨g w,⟨hw.mobInv0_mem_D hc0 hη hηc hwH,?_⟩,
      hw.mob0_mobInv0 hc0 hη hηc (QuantumZipper.H_subset_Hbar hwH)⟩
    rintro ⟨k,hk,hgk⟩
    apply hwK
    have hk' : f (g k)=k := hw.mob0_mobInv0 hc0 hη hηc (hKH hk)
    have hw' : f (g w)=w := hw.mob0_mobInv0 hc0 hη hηc (QuantumZipper.H_subset_Hbar hwH)
    rw [hgk,hw'] at hk'
    rwa [hk']

/-- The full residual covariance is carried by the initial Cayley chart. -/
theorem window_covariance_transport {t : ℝ≥0} (ht : (t:ℝ)≤T) (φ ψ : DiskTest) :
    greenCov (QuantumZipper.H \ η '' Icc 0 (u t))
      (confPushTest (window_initial_conformal hw hc0 hη hηc) φ)
      (confPushTest (window_initial_conformal hw hc0 hη hηc) ψ)=greenCov (r.residual t) φ ψ := by
  have hg := window_initial_conformal hw hc0 hη hηc
  have htη : ContinuousOn η (Icc 0 (u t)) := hηc.mono (Icc_subset_Icc_right (hw.u_mem ⟨t.2,ht⟩).2)
  have htip : ContinuousOn r.tip (Icc 0 t) := (hw.continuousOn_radialTip hc0 hη hηc).mono fun s hs =>
    (NNReal.coe_le_coe.2 hs.2).trans ht
  let O : Window := ⟨r.residual t,RadGen.isOpen_D.sdiff (isCompact_Icc.image_of_continuousOn htip).isClosed⟩
  let Q : Window := ⟨QuantumZipper.H \ η '' Icc 0 (u t),QuantumZipper.isOpen_H.sdiff
    (isCompact_Icc.image_of_continuousOn htη).isClosed⟩
  have hO : (O:Set ℂ)⊆dWin := by
    change r.residual t⊆points dWin
    rw [points_diskWin]
    exact sdiff_subset
  have himg : mob (A 0) (C 0) (cis (θ 0)) '' (O:Set ℂ)=(Q:Set ℂ) := window_residual_image hw hc0 hη hηc ht
  have hgo : IsConformalBijection (mob (A 0) (C 0) (cis (θ 0))) O Q := by
    refine ⟨hg.1.mono hO,?_⟩
    rw [← himg]
    exact (hg.2.injOn.mono hO).bijOn_image
  exact covariance_conformal_subdomain hg hO hgo φ ψ

/-- Change of variables for a tested Poisson factor on a radial window. -/
theorem window_against_poisson {W' : ℝ → ℝ} {b : ℝ} (heq : EqOn (chordDriver A C θ r.W u T) W' (Icc 0 b))
    {t : ℝ≥0} (ht : (t:ℝ)≤T) (htb : u t<b) (φ : DiskTest) :
    against (r.poisson t) φ = -Real.sqrt (udot A θ r.W t) *
      ∫ z,pk W' (u t) z * confPushTest (window_initial_conformal hw hc0 hη hηc) φ z := by
  have hf := window_initial_conformal hw hc0 hη hηc
  have hu0 := (hw.u_mem ⟨t.2,ht⟩).1
  have hh := IGBlueprint.Lib.N2_2Green.fwdHull_congr hu0 htb heq
  rw [integral_mul_confPushTest hf φ (pk W' (u t)),← integral_const_mul,against]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hz : z∈D
    · have hH : mob (A 0) (C 0) (cis (θ 0)) z∈QuantumZipper.H := hw.im_mob0_pos hz
      have hp := window_poisson_factor hw ht hz
      simp only [InteractingSLE.Ito.fwdMap_congr_of_eqOn_of_le heq htb.le] at hp
      change r.poisson t z = _ at hp
      change r.poisson t z * φ z = -Real.sqrt (udot A θ r.W t)*(pk W' (u t) (mob (A 0) (C 0) (cis (θ 0)) z)*φ z)
      rw [hp]
      have hiff : mob (A 0) (C 0) (cis (θ 0)) z∉QuantumZipper.fwdHull (chordDriver A C θ r.W u T) (u t) ↔
          ENNReal.ofReal (u t)<QuantumZipper.swallowTime W' (mob (A 0) (C 0) (cis (θ 0)) z) := by
        have he : mob (A 0) (C 0) (cis (θ 0)) z∉QuantumZipper.fwdHull (chordDriver A C θ r.W u T) (u t) ↔
            mob (A 0) (C 0) (cis (θ 0)) z∉QuantumZipper.fwdHull W' (u t) :=
          Iff.of_eq (congrArg (fun S : Set ℂ => mob (A 0) (C 0) (cis (θ 0)) z∉S) hh)
        refine he.trans ?_
        simp only [QuantumZipper.fwdHull,mem_setOf_eq,hH,true_and,not_le]
      by_cases h : ENNReal.ofReal (u t)<QuantumZipper.swallowTime W' (mob (A 0) (C 0) (cis (θ 0)) z)
      · rw [if_pos (hiff.2 h),pk,if_pos h,IGBlueprint.Lib.N2_2Green.im_two_div];ring
      · rw [if_neg (fun h' => h (hiff.1 h')),pk,if_neg h];ring
    · have hz' : z∉tsupport φ := fun h => hz (by have h' := φ.tsupport_subset h;change z∈points dWin at h';rwa [points_diskWin] at h')
      simp [image_eq_zero_of_notMem_tsupport hz']

set_option maxHeartbeats 1200000 in
/-- The exact radial covariance bracket, for arbitrary ambient disk tests
and traces with arbitrary area, on every initial traced window. -/
theorem window_tested_green {t : ℝ≥0} (ht : (t:ℝ)<T) (φ ψ : DiskTest) :
    IntervalIntegrable (fun s : ℝ => against (r.poisson s.toNNReal) φ * against (r.poisson s.toNNReal) ψ) volume 0 t ∧
      ∫ s in (0:ℝ)..t,against (r.poisson s.toNNReal) φ*against (r.poisson s.toNNReal) ψ =
        greenCov D φ ψ-greenCov (r.residual t) φ ψ := by
  have ht0 : (0:ℝ)≤(t:ℝ) := t.2
  have htm : (t:ℝ) ∈ Icc 0 T := ⟨ht0,ht.le⟩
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
  have hηeq : η' '' Icc 0 (u t)=η '' Icc 0 (u t) := image_congr fun s hs => InteractingSLE.YuanCorollary13.extTrace_eq (hs.2.trans hbt.le)
  have hg := window_initial_conformal hw hc0 hη hηc
  let φ' := confPushTest hg φ
  let ψ' := confPushTest hg ψ
  let F (s : ℝ) := (∫ z,pk W' s z*φ' z)*(∫ z,pk W' s z*ψ' z)
  have hG := IGBlueprint.Lib.N2_2Green.tested_green hgen hu.1 (IGBlueprint.Lib.N2_2Green.toTF φ') (IGBlueprint.Lib.N2_2Green.toTF ψ')
  change IntervalIntegrable F volume 0 (u t) ∧ _ at hG
  have hsT (s : ℝ) (hs : s∈Icc 0 (t:ℝ)) : s∈Icc 0 T := ⟨hs.1,hs.2.trans ht.le⟩
  have hwt := hw.restrict htm
  have himg : u '' Icc 0 (t:ℝ) = Icc 0 (u t) := by
    rw [hwt.continuousOn_u.image_Icc_of_monotoneOn ht0 hwt.strictMonoOn_u.monotoneOn,hw.u_zero]
  have hder : ∀ s∈Icc 0 (t:ℝ), HasDerivWithinAt u (udot A θ r.W s) (Icc 0 (t:ℝ)) s := hwt.u_deriv
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hder hwt.strictMonoOn_u.injOn F
  have hJ := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hder hwt.strictMonoOn_u.injOn F
  rw [himg] at hI hJ
  have hP (s : ℝ) (hs : s∈Icc 0 (t:ℝ)) :
      against (r.poisson s.toNNReal) φ*against (r.poisson s.toNNReal) ψ = |udot A θ r.W s| • F (u s) := by
    have hcoe := Real.coe_toNNReal s hs.1
    have hst : ((s.toNNReal:ℝ≥0):ℝ)≤T := by rw [hcoe];exact (hsT s hs).2
    have hsb : u s.toNNReal<b := by
      rw [hcoe]
      exact (hwt.strictMonoOn_u.monotoneOn hs (right_mem_Icc.2 ht0) hs.2).trans_lt hbt
    rw [window_against_poisson hw hc0 hη hηc heq hst hsb φ,
      window_against_poisson hw hc0 hη hηc heq hst hsb ψ,hcoe,
      smul_eq_mul,abs_of_pos (hw.udot_pos (hsT s hs))]
    change (-Real.sqrt (udot A θ r.W s)*(∫ z,pk W' (u s) z*φ' z)) *
      (-Real.sqrt (udot A θ r.W s)*(∫ z,pk W' (u s) z*ψ' z)) = _
    rw [show (-Real.sqrt (udot A θ r.W s)*(∫ z,pk W' (u s) z*φ' z)) *
      (-Real.sqrt (udot A θ r.W s)*(∫ z,pk W' (u s) z*ψ' z)) =
      (Real.sqrt (udot A θ r.W s))^2*F (u s) by unfold F;ring,
      Real.sq_sqrt (hw.udot_pos (hsT s hs)).le]
  refine ⟨?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    exact (hI.1 ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).1 hG.1)).congr_fun
      (fun s hs => (hP s hs).symm) measurableSet_Icc
  · have hcov0 : greenCov QuantumZipper.H φ' ψ'=greenCov D φ ψ := by
      have h := zeroGFFTestCov_conformal hg φ ψ
      change greenCov QuantumZipper.H φ' ψ'=greenCov (points dWin) φ ψ at h
      rwa [points_diskWin] at h
    have hcov1 := window_covariance_transport hw hc0 hη hηc ht.le φ ψ
    have hval : (∫ s in (0:ℝ)..u t,F s)=greenCov QuantumZipper.H φ' ψ'-greenCov (QuantumZipper.H \ η '' Icc 0 (u t)) φ' ψ' := by
      rw [← hηeq]
      exact hG.2
    rw [intervalIntegral.integral_of_le ht0,← integral_Icc_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Icc hP,← hJ,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hu.1,hval,hcov0,hcov1]

end IGBlueprint.Lib.N21_1Pair
