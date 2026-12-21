import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N22_1CutCore
import QuantumZipper.Proofs.GFF.K3.Conformal
import IGBlueprint.Lib.N22_1PlaneGermAnchor
import LQGMetric.Field.MarkovGermVer3F
import IGBlueprint.Lib.N22_1PlaneCollarRange
import IGBlueprint.Lib.N30_2EnergyHarmonic
import IGBlueprint.Lib.N30_2ExteriorCutoff
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N22_1GroundedMean
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import IGBlueprint.Lib.N22_1GivenRecodeSigma
import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import LQGMetric.Papers.GM.S2.SpatialIndepZB
import IGBlueprint.Lib.N22_1PlaneLocal

section

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real
open QuantumZipper QuantumZipper.K3
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- A smooth function agreeing outside a disk with a compactly supported
smooth reciprocal function has finite Dirichlet energy. The inversion
change of variables handles the full exterior at infinity. -/
theorem integrable_gradient_sq_of_reciprocal {f g : ℂ→ℝ} (hf : smooth f) (hg : smooth g)
    (hgK : HasCompactSupport g) {R : ℝ} (hR : 0<R)
    (he : ∀ z, R<‖z‖ → f z=g z⁻¹) :
    Integrable (fun z=>‖fderiv ℝ f z‖^2) := by
  let D : Set ℂ := (closedBall 0 R)ᶜ
  let H : Set ℂ := (fun z : ℂ=>z⁻¹) '' D
  have hDo : IsOpen D := isClosed_closedBall.isOpen_compl
  have hD0 : ∀ z∈D,z≠0 := fun z hz h0=>hz (by simp [h0,hR.le])
  have hconf : IsConformalOnto (fun z : ℂ=>z⁻¹) D H := by
    refine ⟨hDo,fun z hz=>(differentiableAt_inv (hD0 z hz)).differentiableWithinAt,
      fun x _ y _ h=>inv_injective h,rfl,?_⟩
    intro z hz
    rw [deriv_inv]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (hD0 z hz)))
  have hfD (z : ℂ) (hz : z∈D) :
      fderiv ℝ f z=fderiv ℝ (g ∘ fun w : ℂ=>w⁻¹) z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hDo.mem_nhds hz] with w hw
    exact he w (by simpa [D] using hw)
  have hEq : ∫⁻ z in D,ENNReal.ofReal (‖fderiv ℝ f z‖^2) =
      ∫⁻ z in H,ENNReal.ofReal (‖fderiv ℝ g z‖^2) := by
    rw [←lintegral_norm_fderiv_sq_comp hconf hg]
    apply setLIntegral_congr_fun hDo.measurableSet
    intro z hz
    simp only [hfD z hz]
  have hiG : Integrable (fun z=>‖fderiv ℝ g z‖^2) := N21_3.integrable_norm_fderiv_sq hg hgK
  have hmF : Continuous (fun z=>‖fderiv ℝ f z‖^2) :=
    (hf.continuous_fderiv (by norm_num : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow 2
  have hiD : IntegrableOn (fun z=>‖fderiv ℝ f z‖^2) D := by
    apply (lintegral_ofReal_ne_top_iff_integrable hmF.aestronglyMeasurable (ae_of_all _ fun _=>sq_nonneg _)).1
    rw [hEq]
    exact (lintegral_ofReal_ne_top_iff_integrable
      hiG.aestronglyMeasurable (ae_of_all _ fun _=>sq_nonneg _)).2 (hiG.integrableOn (s:=H))
  have hiB := hmF.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)
  have hi := hiB.union hiD
  simpa [D,integrableOn_univ] using hi

end IGBlueprint.Lib.N22_1


set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal Real
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGermVer
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Smooth bounded finite-energy functions are approximated in the
completed gradient space by their logarithmic compact cutoffs. -/
theorem exterior_energy_approx {D : Window} {f : ℂ→ℝ} (hf : smooth f)
    (hfD : tsupport f⊆points D)
    (hE : Integrable (fun z=>‖fderiv ℝ f z‖^2)) {K : ℝ} (hK : 0≤K)
    (hb : ∀ z,|f z|≤K) :
    ∃ cut : ℕ→ℂ→ℝ,(∀ n,cut n∈zeroSpace ((⊤ : Window):Set ℂ)) ∧
      (∀ n z,‖z‖≤(n:ℝ)→cut n z=1) ∧
      Tendsto (fun n=>gradFeat (points D) (fun z=>cut n z*f z)) atTop
        (𝓝 (gradFeat (points D) f)) := by
  let cut (n : ℕ) := logInf ((n:ℝ)+4) (((n:ℝ)+4)^2)
  have hr (n : ℕ) : 0<(n:ℝ)+4 := by positivity
  have h2r (n : ℕ) : 2*((n:ℝ)+4)<((n:ℝ)+4)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hcut (n : ℕ) : cut n∈zeroSpace ((⊤ : Window):Set ℂ) := logInf_mem_zeroSpace (hr n) (h2r n)
  have hcut1 (n : ℕ) (z : ℂ) (hz : ‖z‖≤n) : cut n z=1 :=
    logInf_eq_one (hr n) (h2r n) (by linarith)
  have hcutb (n : ℕ) (z : ℂ) : 0≤cut n z ∧ cut n z≤1 :=
    logInf_mem_Icc ((n:ℝ)+4) (((n:ℝ)+4)^2) z
  have hcutE : Tendsto (fun n=>∫ z,‖fderiv ℝ (cut n) z‖^2) atTop (𝓝 0) := by
    have hup (n : ℕ) : (∫ z,‖fderiv ℝ (cut n) z‖^2)≤
        2*Real.pi*logCutoffConst^2*(Real.log (((n:ℝ)+4)/2))⁻¹ := by
      have h := integral_norm_fderiv_logInf_sq_le (hr n) (h2r n)
      have he : ((n:ℝ)+4)^2/(2*((n:ℝ)+4))=((n:ℝ)+4)/2 := by have := (hr n).ne';field_simp
      rw [he,div_eq_mul_inv] at h
      exact h
    have hlog : Tendsto (fun n : ℕ=>Real.log (((n:ℝ)+4)/2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const two_pos (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop))
    have hl := hlog.inv_tendsto_atTop.const_mul (2*Real.pi*logCutoffConst^2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hl) ?_ hup
    intro n
    exact integral_nonneg fun z=>sq_nonneg _
  let A (n : ℕ) (z : ℂ) := (cut n z-1)^2*‖fderiv ℝ f z‖^2
  have hAmeas (n : ℕ) : AEStronglyMeasurable (A n) volume :=
    (((hcut n).1.continuous.sub continuous_const).pow 2 |>.mul
      ((hf.of_le (by simp : (1:WithTop ℕ∞)≤⊤)).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
  have hAb (n : ℕ) (z : ℂ) : ‖A n z‖≤‖fderiv ℝ f z‖^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [A];positivity)]
    apply mul_le_of_le_one_left (sq_nonneg _)
    have := hcutb n z
    dsimp [A]
    nlinarith
  have hAint (n : ℕ) : Integrable (A n) := hE.mono' (hAmeas n) (ae_of_all _ (hAb n))
  have hAL : Tendsto (fun n=>∫ z,A n z) atTop (𝓝 0) := by
    have hconv (z : ℂ) : Tendsto (fun n=>A n z) atTop (𝓝 0) := by
      obtain ⟨n,hn⟩ := exists_nat_ge ‖z‖
      apply tendsto_congr' _ |>.mpr tendsto_const_nhds
      filter_upwards [eventually_ge_atTop n] with m hm
      simp [A,hcut1 m z (hn.trans (Nat.cast_le.2 hm))]
    simpa using tendsto_integral_of_dominated_convergence (fun z=>‖fderiv ℝ f z‖^2)
      hAmeas hE (fun n=>ae_of_all _ (hAb n)) (ae_of_all _ hconv)
  let F (n : ℕ) (z : ℂ) := cut n z*f z
  let G (n : ℕ) (z : ℂ) := F n z-f z
  have hFs (n : ℕ) : smooth (F n) := (hcut n).1.mul hf
  have hGs (n : ℕ) : smooth (G n) := (hFs n).sub hf
  have hFi (n : ℕ) : Integrable (fun z=>‖fderiv ℝ (F n) z‖^2) :=
    integrable_norm_fderiv_sq ((hFs n).of_le (by simp)) (hcut n).2.1.mul_right
  have hcuti (n : ℕ) : Integrable (fun z=>‖fderiv ℝ (cut n) z‖^2) :=
    integrable_norm_fderiv_sq ((hcut n).1.of_le (by simp)) (hcut n).2.1
  have hGb (n : ℕ) (z : ℂ) : ‖fderiv ℝ (G n) z‖^2≤
      2*A n z+2*K^2*‖fderiv ℝ (cut n) z‖^2 := by
    have hcutd := ((hcut n).1.of_le (by simp : (1:WithTop ℕ∞)≤⊤)).differentiable one_ne_zero z
    have hfd := (hf.of_le (by simp : (1:WithTop ℕ∞)≤⊤)).differentiable one_ne_zero z
    have he : G n=fun z=>(cut n z-1)*f z := by funext z;dsimp [G,F];ring
    rw [he,fderiv_mul (hcutd.sub_const _) hfd,fderiv_sub_const]
    have hn := norm_add_le ((cut n z-1) • fderiv ℝ f z) (f z • fderiv ℝ (cut n) z)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hbb : |f z|^2≤K^2 := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    have hmul := mul_le_mul_of_nonneg_right hbb (sq_nonneg ‖fderiv ℝ (cut n) z‖)
    dsimp [A]
    nlinarith [sq_nonneg (|cut n z-1|*‖fderiv ℝ f z‖-|f z|*‖fderiv ℝ (cut n) z‖),
      sq_abs (cut n z-1)]
  have hGi (n : ℕ) : Integrable (fun z=>‖fderiv ℝ (G n) z‖^2) := by
    apply ((hAint n).const_mul 2 |>.add ((hcuti n).const_mul (2*K^2))).mono'
    · exact (((hGs n).of_le (by simp : (1:WithTop ℕ∞)≤⊤)).continuous_fderiv one_ne_zero).norm.pow 2 |>.aestronglyMeasurable
    · exact ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hGb n z
  have hGL : Tendsto (fun n=>∫ z,‖fderiv ℝ (G n) z‖^2) atTop (𝓝 0) := by
    have hbound (n : ℕ) := integral_mono (hGi n) (((hAint n).const_mul 2).add ((hcuti n).const_mul (2*K^2))) (hGb n)
    simp_rw [integral_add ((hAint _).const_mul 2) ((hcuti _).const_mul _),integral_const_mul] at hbound
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n=>integral_nonneg fun z=>sq_nonneg _) hbound
    simpa using (hAL.const_mul 2).add (hcutE.const_mul (2*K^2))
  have hDiff (n : ℕ) : gradFeat (points D) (G n)=gradFeat (points D) (F n)-gradFeat (points D) f := by
    let hL := memLp_gradVal (D:=points D) ((hGs n).of_le (by simp)) (hGi n).integrableOn
    let hLF := memLp_gradVal (D:=points D) ((hFs n).of_le (by simp)) (hFi n).integrableOn
    let hLf := memLp_gradVal (D:=points D) (hf.of_le (by simp)) hE.integrableOn
    rw [gradFeat,dif_pos hL,gradFeat,dif_pos hLF,gradFeat,dif_pos hLf,←MemLp.toLp_sub]
    apply MemLp.toLp_congr
    exact ae_of_all _ fun p=>by
      simp only [gradVal,G,Pi.sub_apply,fderiv_sub ((hFs n).of_le (by simp : (1:WithTop ℕ∞)≤⊤)).differentiable one_ne_zero p.1
        (hf.of_le (by simp : (1:WithTop ℕ∞)≤⊤)).differentiable one_ne_zero p.1,
        ContinuousLinearMap.sub_apply]
      ring
  refine ⟨cut,hcut,hcut1,?_⟩
  have hNorm (n : ℕ) : ‖gradFeat (points D) (G n)‖^2=
      (2*Real.pi)⁻¹*∫ z,‖fderiv ℝ (G n) z‖^2 := by
    rw [norm_gradFeat_sq ((hGs n).of_le (by simp)) (hGi n).integrableOn]
    unfold dirichletEnergyOn
    congr 1
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hGsup : tsupport (G n)⊆points D := by
      apply (tsupport_sub _ _).trans
      exact union_subset ((tsupport_mul_subset_right : tsupport (F n)⊆tsupport f).trans hfD) hfD
    rw [fderiv_of_notMem_tsupport ℝ (fun h=>hz (hGsup h)),norm_zero,zero_pow (by norm_num)]
  have hNL : Tendsto (fun n=>‖gradFeat (points D) (G n)‖^2) atTop (𝓝 0) := by
    simp_rw [hNorm]
    simpa using hGL.const_mul ((2*Real.pi)⁻¹)
  have hNL' := (Real.continuous_sqrt.tendsto 0).comp hNL
  simp only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at hNL'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [hDiff] using hNL'

end IGBlueprint.Lib.N22_1


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyTesting N30_2EnergyHarmonic N30_2EnergyDistribution N30_2MultiplierRiesz

/-- A bounded finite-energy smooth exterior function belongs to its
actual completed zero-boundary energy, with all ordinary and plane
mean-zero test pairings represented by that function. -/
theorem exterior_energy_rep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {D : Window} (hD : ZBAdmissible D) (hDne : (points D).Nonempty)
    {f : ℂ→ℝ} (hf : smooth f) (hfD : tsupport f⊆points D)
    (hE : Integrable (fun z=>‖fderiv ℝ f z‖^2)) {K : ℝ} (hK : 0≤K)
    (hb : ∀ z,|f z|≤K) :
    ∃ v : gradClosure D (zeroSpace D),EnergyRep v f ∧
      ∀ φ : TestC0,⟪(memLp_pair hh φ).toLp (pairProc h φ),cmIso hh D v⟫=∫ z,f z*φ.1 z := by
  obtain ⟨cut,hcut,hcut1,hLim⟩ := exterior_energy_approx hf hfD hE hK hb
  let F (n : ℕ) : zsSub D := ⟨fun z=>cut n z*f z,
    (hcut n).1.mul hf,(hcut n).2.1.mul_right,tsupport_mul_subset_right.trans hfD⟩
  have hmem : gradFeat (points D) f∈gradClosure D (zeroSpace D) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hLim
      (Eventually.of_forall fun n=>(gradLin D (F n)).2)
  let v : gradClosure D (zeroSpace D) := ⟨gradFeat (points D) f,hmem⟩
  have hV : Tendsto (fun n=>gradLin D (F n)) atTop (𝓝 v) :=
    tendsto_subtype_rng.2 hLim
  have hInt (φ : PlaneTest) : ∀ᶠ n : ℕ in atTop,(∫ z,F n z*φ z)=∫ z,f z*φ z := by
    obtain ⟨R,hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0:ℂ)
    obtain ⟨N,hN⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop N] with n hn
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      by_cases hz : z∈tsupport φ
      · have hz' := mem_closedBall_zero_iff.1 (hR hz)
        change cut n z*f z*φ z=f z*φ z
        rw [hcut1 n z (hz'.trans (hN.trans (Nat.cast_le.2 hn))),one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
  refine ⟨v,?_,?_⟩
  · intro φ
    have h := (tendsto_const_nhds.inner hV : Tendsto (fun n=>⟪testVector φ,gradLin D (F n)⟫) atTop
        (𝓝 ⟪testVector φ,v⟫))
    have he (n : ℕ) : ⟪testVector φ,gradLin D (F n)⟫=∫ z,F n z*φ z :=
      inner_zbRiesz_gradFeat hD (exists_pos_energy_zeroSpace_m7d D.isOpen hDne) φ (F n).2
    simp_rw [he] at h
    let ψ := testIncl D ⊤ φ
    have hInt' : ∀ᶠ n in atTop,(∫ z,F n z*φ z)=∫ z,f z*φ z := by
      simpa only [show (ψ:ℂ→ℝ)=φ from coe_testIncl le_top φ] using hInt ψ
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr' hInt'.symm)
  · intro φ
    have h := (tendsto_const_nhds.inner ((cmIso hh D).continuous.tendsto v |>.comp hV) :
      Tendsto (fun n=>⟪(memLp_pair hh φ).toLp _,cmIso hh D (gradLin D (F n))⟫) atTop
        (𝓝 ⟪(memLp_pair hh φ).toLp _,cmIso hh D v⟫))
    have he (n : ℕ) : ⟪(memLp_pair hh φ).toLp _,cmIso hh D (gradLin D (F n))⟫=∫ z,F n z*φ.1 z := by
      rw [real_inner_comm,inner_cmIso_gradLin]
      apply integral_congr_ae
      exact ae_of_all _ fun z=>mul_comm _ _
    simp_rw [he] at h
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (hInt φ.1).symm)

end IGBlueprint.Lib.N22_1


set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 N30_2ExteriorCutoff

/-- The actual whole-plane bank mean, cut off near its compact trace,
extends to a globally smooth bounded finite-energy function. It equals
the original mean on the entire exterior of the chosen neighborhood. -/
theorem exists_exterior_mean_energy {e : PlaneRay} {s : ℝ} (p : Seed)
    (hK : IsCompact (e.trace s)) (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hb : e.hasBanks p s) {O : Window} (hO : Bornology.IsBounded (points O))
    (hKO : e.trace s⊆points O) :
    ∃ f : ℂ→ℝ,smooth f ∧ tsupport f⊆e.outside s ∧
      EqOn f (e.mean p s) (points O)ᶜ ∧
      (∃ C : ℝ,0≤C ∧ ∀ z,|f z|≤C) ∧ Integrable (fun z=>‖fderiv ℝ f z‖^2) := by
  obtain ⟨χ⟩ := exists_exterior_cutoff hK O.isOpen hKO
  let f := fun z=>χ.ψ z*e.mean p s z
  have hfsup : tsupport f⊆e.outside s := by
    exact tsupport_mul_subset_left.trans (χ.supported.trans (compl_subset_compl.2 (χ.inside.trans interior_subset)))
  have hfs : smooth f := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hz : z∈tsupport χ.ψ
    · have hzo : z∈e.outside s := (χ.supported.trans (compl_subset_compl.2 (χ.inside.trans interior_subset))) hz
      exact χ.smooth.contDiffAt.mul ((_root_.HarmonicAt.analyticAt (hb.1 z hzo)).contDiffAt)
    · have he : f=ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport χ.ψ).isOpen_compl.mem_nhds hz] with w hw
        simp [f,image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hfo : EqOn f (e.mean p s) (points O)ᶜ := by
    intro z hz
    simp [f,χ.outside hz]
  obtain ⟨R0,hR0⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  let R1 := max R0 1
  have hR1 : 0<R1 := zero_lt_one.trans_le (le_max_right _ _)
  have hR1K : e.trace s⊆closedBall (0:ℂ) R1 := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  let V : Window := ⟨ball 0 (R1⁻¹/2),isOpen_ball⟩
  let W : Window := ⟨recipChart (e.inv s) '' ball 0 1,isOpen_recipImage hf⟩
  have hV : insideCompactly V W := by
    have he : closure (points V)=closedBall 0 (R1⁻¹/2) := closure_ball (by positivity : R1⁻¹/2≠0)
    rw [he]
    exact ⟨isCompact_closedBall _ _,(closedBall_subset_ball (by positivity : R1⁻¹/2<R1⁻¹)).trans (recipBall_of_trace_subset hR1 hR1K hf)⟩
  obtain ⟨g,hg,hgEq⟩ := N25_2.exists_cutoff hV.1 hV.2 (harmonicOnNhd_meanRecip hf p)
  obtain ⟨R2,hR2⟩ := hO.subset_closedBall (0:ℂ)
  let R := max (max R2 (2*R1)) 1
  have hR : 0<R := zero_lt_one.trans_le (le_max_right _ _)
  have hR2' : R2≤R := (le_max_left _ _).trans (le_max_left _ _)
  have hR1' : 2*R1≤R := (le_max_right _ _).trans (le_max_left _ _)
  have hG (z : ℂ) (hz : R<‖z‖) : f z=g z⁻¹ := by
    have hz0 : z≠0 := by intro h;rw [h,norm_zero] at hz;linarith
    have hzo : z∈(points O)ᶜ := fun h=>not_lt_of_ge ((mem_closedBall_zero_iff.1 (hR2 h)).trans hR2') hz
    have hzV : z⁻¹∈points V := by
      change z⁻¹∈ball 0 (R1⁻¹/2)
      rw [mem_ball_zero_iff,norm_inv,show R1⁻¹/2=(2*R1)⁻¹ by field_simp]
      exact inv_lt_inv₀ (by positivity) ((hR1').trans_lt hz)
    have hzW : z⁻¹∈points W := hV.2 (subset_closure hzV)
    have hx : z∈e.exterior s := by
      simpa only [inv_inv] using inv_mem_exterior hf hzW (inv_ne_zero hz0)
    rw [hfo hzo,hgEq _ hzV,PlaneRay.mean,if_pos hx]
    simpa [Function.comp_apply,inv_inv] using extMean_inv_eq hf p hzW (inv_ne_zero hz0)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hfs.continuous.continuousOn
  obtain ⟨A,hA⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  let C := max (max A B) 0
  refine ⟨f,hfs,hfsup,hfo,⟨C,le_max_right _ _,?_⟩,integrable_gradient_sq_of_reciprocal hfs hg.1 hg.2.1 hR hG⟩
  intro z
  rw [←Real.norm_eq_abs]
  by_cases hz : ‖z‖≤R
  · exact (hB z (mem_closedBall_zero_iff.2 hz)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [hG z (lt_of_not_ge hz)]
    exact (hA _).trans ((le_max_left _ _).trans (le_max_left _ _))

end IGBlueprint.Lib.N22_1


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace ProbabilityTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyTesting N30_2EnergyHarmonic N30_2CompletedMultiplier N30_2EnergyDistribution

/-- The cut exterior bank mean has the same limiting pairing along
the whole-plane collar predictor, since its harmonic energy pairing
with the residual on the exterior side is zero. -/
theorem plane_harmonic_predictor_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {D B : Window} (hD : ZBAdmissible D) (hBD : B≤D)
    {f : ℂ→ℝ} {v : gradClosure D (zeroSpace D)}
    (hRep : EnergyRep v f) (hH : Harmonic (points B) f)
    (hPair : ∀ φ : TestC0,⟪(memLp_pair hh φ).toLp (pairProc h φ),cmIso hh D v⟫=∫ z,f z*φ.1 z)
    (φ : TestC0) (χ : ℕ→TestC0) (w : gradClosure B (zeroSpace B))
    (hLim : Tendsto (fun n=>(memLp_pair hh (χ n)).toLp (pairProc h (χ n))) atTop
      (𝓝 ((memLp_pair hh φ).toLp (pairProc h φ)-cmIso hh B w))) :
    Tendsto (fun n=>∫ z,f z*(χ n).1 z) atTop (𝓝 (∫ z,f z*φ.1 z)) := by
  have hH' : Harmonic (points D∩points B) f := fun z hz=>hH z hz.2
  have hv := harmonic_energy_orthogonal hD hRep hH'
  have hw : inclEnergy hBD w∈supportedEnergy D (points B) := by
    change inclEnergy hBD w∈supportedEnergy D (B:Set ℂ)
    rw [supportedEnergy_eq_range hBD]
    exact ⟨w,rfl⟩
  have hZ : ⟪cmIso hh B w,cmIso hh D v⟫=0 := by
    rw [←cmIso_inclEnergy hh hBD,LinearIsometry.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 hv _ hw
  have h := hLim.inner (tendsto_const_nhds (x:=cmIso hh D v))
  rw [inner_sub_left,hZ,sub_zero] at h
  simp_rw [hPair] at h
  exact h

end IGBlueprint.Lib.N22_1


set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Distributions
open ContDiffMapSupportedIn ContinuousLinearMap Finset
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A fixed compact cutoff maps any compact test space continuously
into its own actual support space. This is Mathlib's bilinear
multiplication bound with the cutoff support as target compact. -/
def cutoff_compactCLM (K J : Compacts ℂ) {g : ℂ→ℝ} (hg : smooth g)
    (hgs : (K:Set ℂ)∩tsupport g⊆(J:Set ℂ)) :
    𝓓_{K}(ℂ,ℝ) →L[ℝ] 𝓓_{J}(ℂ,ℝ) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  refine ContDiffMapSupportedIn.mkCLM ℝ (fun φ x=>B (φ x) (g x)) ?_ ?_ ?_ ?_ ?_
  · intro φ ψ x
    simp [B]
  · intro c φ x
    simp [B,mul_assoc]
  · intro φ
    exact (B.bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.comp (φ.contDiff.prodMk hg)
  · intro φ x hx
    by_cases hxK : x∈(K:Set ℂ)
    · have hx' : x∉tsupport g := fun h=>hx (hgs ⟨hxK,h⟩)
      simp [B,image_eq_zero_of_notMem_tsupport hx']
    · simp [B,φ.zero_on_compl hxK]
  · intro k hk
    have hcont : Continuous fun x ↦ (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ‖iteratedFDeriv ℝ i g x‖) :=
      Continuous.finset_sup'_apply Finset.nonempty_range_add_one fun i hi ↦
        (hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.2
          (le_trans (WithTop.coe_le_coe.2 (mem_range_succ_iff.mp hi)) hk))).norm
    obtain ⟨C₀, hC₀⟩ := J.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    have hgC₀ : ∀ i ≤ k, ∀ x ∈ J, ‖iteratedFDeriv ℝ i g x‖ ≤ ‖C₀‖ := fun i hi x hx ↦
      (Finset.le_sup' _ (Finset.mem_range_succ_iff.2 hi)).trans
        ((Real.le_norm_self _).trans ((hC₀ x hx).trans (Real.le_norm_self C₀)))
    refine ⟨Finset.Iic k, ‖B‖ * 2 ^ k * ‖C₀‖, by positivity, fun φ x hx ↦ ?_⟩
    calc
      ‖iteratedFDeriv ℝ k (fun y ↦ B (φ y) (g y)) x‖
        ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ x‖ *
            ‖iteratedFDeriv ℝ (k - i) g x‖ := by
          simpa using (B.bilinearRestrictScalars ℝ).norm_iteratedFDeriv_le_of_bilinear
            φ.contDiff hg x (mod_cast hk)
      _ ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ((Finset.Iic k).sup fun m ↦ N[ℝ]_{K, (⊤ : ℕ∞), m}) φ * ‖C₀‖ := by
          gcongr with i hi
          · exact (norm_iteratedFDeriv_apply_le_seminorm ℝ
              ((WithTop.coe_le_coe.2 (mem_range_succ_iff.mp hi)).trans hk)).trans
              (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 (mem_range_succ_iff.mp hi)))
          · exact hgC₀ (k - i) (Nat.sub_le k i) x hx
      _ = ‖B‖ * 2 ^ k * ‖C₀‖ * ((Finset.Iic k).sup fun m ↦ N[ℝ]_{K, (⊤ : ℕ∞), m}) φ := by
          simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast
          ring

/-- Multiply a test by a smooth cutoff whose surviving support lies
in the target window, preserving the actual test topology. -/
def cutoff_test_to_window {U A : Window} {g : ℂ→ℝ} (hg : smooth g)
    (hgs : points U∩tsupport g⊆points A) : Test U→L[ℝ] Test A := by
  let F (φ : Test U) : Test A := ⟨fun z=>φ z*g z,φ.contDiff.mul hg,
      φ.hasCompactSupport.mul_right,
      (Set.subset_inter tsupport_mul_subset_left tsupport_mul_subset_right).trans
        ((inter_subset_inter_left _ φ.tsupport_subset).trans hgs)⟩
  let J (K : Compacts ℂ) : Compacts ℂ := ⟨(K:Set ℂ)∩tsupport g,
    K.isCompact.inter_right (isClosed_tsupport _)⟩
  have hJ (K : Compacts ℂ) (hK : (K:Set ℂ)⊆points U) : (J K:Set ℂ)⊆points A :=
    (inter_subset_inter_left _ hK).trans hgs
  exact TestFunction.limitCLM ℝ F
    (fun K hK=> (TestFunction.ofSupportedInCLM ℝ (K:=J K) (hJ K hK)).comp
      (cutoff_compactCLM K (J K) hg subset_rfl))
    (fun K hK φ=>by ext z;rfl)

/-- The earlier compact plane cutoff is the specialization to an
actual target-supported test. -/
def cutoff_plane_to_window {U : Window} (g : Test U) : PlaneTest→L[ℝ] Test U :=
  cutoff_test_to_window g.contDiff (inter_subset_right.trans g.tsupport_subset)

end IGBlueprint.Lib.N22_1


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
  let M : PlaneField := (N.comp (cutoff_plane_to_window ψ) : PlaneField)+regular ⊤ d
  have hM (φ : PlaneTest) : M φ=N (cutoff_plane_to_window ψ φ)+∫ z,d z*φ z := by
    change N (cutoff_plane_to_window ψ φ)+(regular ⊤ d) φ=_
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
  rw [show φ=ξ+ζ from by dsimp [ζ];abel,map_add,hN ζ hζsup]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by
    change d z*φP z=g z*ζ z
    rw [show φP z=φ z from congrFun (coe_testIncl le_top φ) z,congrFun hζ z]
    dsimp [d]
    ring

end IGBlueprint.Lib.N22_1


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution

/-- Reverse grounding preserves the arbitrary distribution on the
trace while restoring the actual full-plane bank mean and source
identity used by the seam comparison. -/
theorem exists_reverse_groundedMean {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    (hUne : (points U).Nonempty) (hU : ZBAdmissible U) {m ψ : ℂ→ℝ}
    (hm : Harmonic (points U) m) (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) {MP : Fld U} (hMP : e.grounded p m s MP) :
    ∃ MW : PlaneField,Represents MW (e.outside s) (e.mean p s) ∧
      ∃ S : Test U,(S:ℂ→ℝ)=e.sourceTerm p s m ψ ∧ tsupport S⊆points U\e.trace s ∧
      MP=restrictField U MW+
        regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
        ambientCovDist hUne hU (A:=⟨points U\e.trace s,U.isOpen.sdiff hK⟩) sdiff_subset S := by
  have hb := hMP.1
  let A : Window := ⟨points U\e.trace s,U.isOpen.sdiff hK⟩
  have hAU : A≤U := sdiff_subset
  let d (z : ℂ) := (1-ψ z)*(m z-e.mean p s z)
  have hd : ContinuousOn d (points U) := by
    intro z hz
    by_cases he : z∈e.outside s
    · have hd1 : ContinuousAt d z :=
        (continuousAt_const.sub hψ.1.continuous.continuousAt).mul
          ((hm z hz).1.continuousAt.sub (hb.1 z he).1.continuousAt)
      exact hd1.continuousWithinAt
    · obtain ⟨N,hN,hKN,hOne⟩ := hψ.2.2.2
      have hzn : z∈N := hKN (not_not.mp he)
      have hEq : d=ᶠ[𝓝 z] 0 := by
        filter_upwards [hN.mem_nhds hzn] with w hw
        simp [d,hOne hw]
      exact (continuousAt_const.congr hEq.symm).continuousWithinAt
  have hdl : LocallyIntegrableOn d (points U) volume := hd.locallyIntegrableOn U.isOpen.measurableSet
  obtain ⟨S,hS,hSsup⟩ := sourceTerm_test p s hm hb hK hKU hψ
  let N := MP-regular U d-ambientCovDist hUne hU hAU S
  have hN : Represents N (points A) (e.mean p s) := by
    intro φ hφ
    let φA : Test A := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
    have hM := hMP.2 ψ hψ φ hφ
    have hi1 : Integrable (fun z=>e.mean p s z*φ z) := by
      change Integrable (fun z=>e.mean p s z*φA z)
      exact integrable_mul_test ((continuousOn_of_harmonic hb.1).mono (sdiff_subset_compl _ _)) φA
    have hi2 : Integrable (fun z=>d z*φ z) := integrable_mul_test hd φ
    have hMean : against (m+ψ*(e.mean p s-m)) φ=(∫ z,e.mean p s z*φ z)+∫ z,d z*φ z := by
      rw [←integral_add hi1 hi2]
      unfold against
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by dsimp [d];ring
    change MP φ-regular U d φ-ambientCovDist hUne hU hAU S φ=_
    rw [hM,regular_apply hdl,ambientCovDist_apply (U:=U) (A:=A) hUne hU hAU S φ,hS,hMean]
    have hcov : greenCov (points U\e.trace s) (e.sourceTerm p s m ψ) φ =
        zeroGFFTestCov (A:Set ℂ) (e.sourceTerm p s m ψ) φ := rfl
    rw [hcov]
    ring
  obtain ⟨MW,hMW,hEq⟩ := exists_plane_mean_patch hK hKU hb.1 hψ hN
  refine ⟨MW,hMW,S,hS,hSsup,?_⟩
  rw [hEq]
  change MP=MP-regular U d-ambientCovDist hUne hU hAU S+regular U d+ambientCovDist hUne hU hAU S
  abel

end IGBlueprint.Lib.N22_1


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- A smooth partition of unity recovers the full ambient distribution
from its two overlapping restrictions. The map is defined and Borel
on the entire product of field spaces. -/
def glue_field {U A E : Window} {g : ℂ→ℝ} (hg : smooth g)
    (hA : points U∩tsupport g⊆points A)
    (hE : points U∩tsupport (fun z=>1-g z)⊆points E) (T : Fld A×Fld E) : Fld U :=
  T.1.comp (cutoff_test_to_window hg hA)+T.2.comp (cutoff_test_to_window (contDiff_const.sub hg) hE)

theorem measurable_glue_field {U A E : Window} {g : ℂ→ℝ} (hg : smooth g)
    (hA : points U∩tsupport g⊆points A)
    (hE : points U∩tsupport (fun z=>1-g z)⊆points E) :
    Measurable (glue_field hg hA hE) := by
  apply measurable_distOn_iff.2
  intro φ
  change Measurable (fun T : Fld A×Fld E=>T.1 (cutoff_test_to_window hg hA φ)+
    T.2 (cutoff_test_to_window (contDiff_const.sub hg) hE φ))
  exact ((measurable_distOn_apply _).comp measurable_fst).add ((measurable_distOn_apply _).comp measurable_snd)

theorem glue_field_restrict {U A E : Window} (hAU : A≤U) (hEU : E≤U)
    {g : ℂ→ℝ} (hg : smooth g)
    (hA : points U∩tsupport g⊆points A)
    (hE : points U∩tsupport (fun z=>1-g z)⊆points E) (T : Fld U) :
    glue_field hg hA hE (restrictDist A T,restrictDist E T)=T := by
  apply fld_ext
  intro φ
  change T (testIncl A U (cutoff_test_to_window hg hA φ))+
    T (testIncl E U (cutoff_test_to_window (contDiff_const.sub hg) hE φ))=T φ
  rw [←map_add]
  congr 1
  ext z
  change (testIncl A U (cutoff_test_to_window hg hA φ)) z +
    (testIncl E U (cutoff_test_to_window (contDiff_const.sub hg) hE φ)) z=φ z
  rw [show (testIncl A U (cutoff_test_to_window hg hA φ)) z=φ z*g z from
      congrFun (coe_testIncl hAU _) z,
    show (testIncl E U (cutoff_test_to_window (contDiff_const.sub hg) hE φ)) z=φ z*(1-g z) from
      congrFun (coe_testIncl hEU _) z]
  ring

/-- If the exterior given the retained field uses only the shared
collar, one Borel kernel on the retained field reassembles the entire
field. The same kernel serves every law with that exterior read. -/
theorem given_glued_field {U A E Y : Window} (hAU : A≤U) (hEU : E≤U)
    {g : ℂ→ℝ} (hg : smooth g)
    (hA : points U∩tsupport g⊆points A)
    (hE : points U∩tsupport (fun z=>1-g z)⊆points E)
    {P : Measure (Fld U)} [SigmaFinite (P.map (restrictDist A))]
    (L : Kernel (Fld Y) (Fld E)) [IsMarkovKernel L]
    (hL : Given P (restrictDist A) (restrictDist E)
      (L.comap (restrictDist Y : Fld A→Fld Y) (measurable_restrictDist Y))) :
    let J := L.comap (restrictDist Y : Fld A→Fld Y) (measurable_restrictDist Y)
    let K := (Kernel.id ×ₖ J).map (glue_field hg hA hE)
    Given P (restrictDist A) id K := by
  intro J K
  have hG := measurable_glue_field hg hA hE
  have hKm : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hG
  letI := hKm
  have hK (x : Fld A) : (J x).map (fun y=>glue_field hg hA hE (x,y))=K x := by
    rw [show K=(Kernel.id ×ₖ J).map (glue_field hg hA hE) from rfl,
      Kernel.map_apply _ hG,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hG measurable_prodMk_left]
    rfl
  have h := given_recode_sigmaFinite (measurable_restrictDist A) (measurable_restrictDist E)
    (show Given P (restrictDist A) (restrictDist E) J from hL) measurable_id hG K (ae_of_all _ hK)
  have he : (fun T : Fld U=>glue_field hg hA hE (restrictDist A T,restrictDist E T))=id :=
    funext (glue_field_restrict hAU hEU hg hA hE)
  simpa only [Function.id_comp,he] using h

end IGBlueprint.Lib.N22_1


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- The Dirichlet reference on the union of two disjoint bounded
collar windows is exactly the product of their Dirichlet restrictions. -/
theorem collar_reference_product {B C X Y : Window} (hB : Bornology.IsBounded (points B))
    (hC : Bornology.IsBounded (points C)) (hBC : Disjoint (points B) (points C))
    (hXB : X≤B) (hYC : Y≤C) :
    (gffLaw (B⊔C) (fun _=>0)).map (fun T=>(restrictDist X T,restrictDist Y T))=
      ((gffLaw B (fun _=>0)).map (restrictDist X)).prod
        ((gffLaw C (fun _=>0)).map (restrictDist Y)) := by
  let U := B⊔C
  have hUb : Bornology.IsBounded (points U) := hB.union hC
  have hU := zbAdmissible_of_isBounded hUb
  have hB' := zbAdmissible_of_isBounded hB
  have hC' := zbAdmissible_of_isBounded hC
  obtain ⟨ν,hν,hZ,_⟩ := exists_plane_ambient_zb_law hU
  letI := hν
  have hG : IsZeroBoundaryGFF U (fun T : PlaneField=>restrictTo U T) ν :=
    hZ.isZeroBoundaryGFF_restrictDist le_top
  let D : Fin 2→Window := ![B,C]
  have hDU (i : Fin 2) : D i≤U := by
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  have hd : Pairwise fun i j=>Disjoint (D i:Set ℂ) (D j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hBC
    · exact hBC.symm
    · exact (hij rfl).elim
  have hsplit (i : Fin 2) : IsOpen ((U:Set ℂ)\D i) := by
    fin_cases i
    · change IsOpen ((points B∪points C)\points B)
      rw [show (points B∪points C)\points B=points C by
        ext z;constructor
        · rintro ⟨h,hz⟩; exact h.resolve_left hz
        · intro h;exact ⟨Or.inr h,fun hz=>Set.disjoint_left.1 hBC hz h⟩]
      exact C.isOpen
    · change IsOpen ((points B∪points C)\points C)
      rw [show (points B∪points C)\points C=points B by
        ext z;constructor
        · rintro ⟨h,hz⟩; exact h.resolve_right hz
        · intro h;exact ⟨Or.inl h,fun hz=>Set.disjoint_left.1 hBC h hz⟩]
      exact B.isOpen
  have hInd := LQGMetric.GM.iIndepFun_restrictTo_of_zeroBoundary hUb D hDU hd hsplit hG
  have hInd' : IndepFun (restrictTo B) (restrictTo C) ν := hInd.indepFun (i:=0) (j:=1) (by decide)
  have hGB : IsZeroBoundaryGFF B (restrictTo B) ν :=
    LQGMetric.GM.isZeroBoundaryGFF_restrict_component (hDU 0) (hsplit 0) hG
  have hGC : IsZeroBoundaryGFF C (restrictTo C) ν :=
    LQGMetric.GM.isZeroBoundaryGFF_restrict_component (hDU 1) (hsplit 1) hG
  have hUlaw := map_eq_gffLaw_zero hU hG
  have hBlaw := map_eq_gffLaw_zero hB' hGB
  have hClaw := map_eq_gffLaw_zero hC' hGC
  rw [←hUlaw,←hBlaw,←hClaw,Measure.map_map ((measurable_restrictDist X).prodMk (measurable_restrictDist Y)) (measurable_restrictTo U),
    Measure.map_map (measurable_restrictDist X) (measurable_restrictTo B),Measure.map_map (measurable_restrictDist Y) (measurable_restrictTo C)]
  have hX : (restrictDist X : Fld U→Fld X) ∘ restrictTo U = (restrictDist X : Fld B→Fld X) ∘ restrictTo B := by
    funext T
    change restrictDist X (restrictDist U T)=restrictDist X (restrictDist B T)
    rw [N25_2.restrictDist_restrictDist (hXB.trans le_sup_left) le_top,N25_2.restrictDist_restrictDist hXB le_top]
  have hY : (restrictDist Y : Fld U→Fld Y) ∘ restrictTo U = (restrictDist Y : Fld C→Fld Y) ∘ restrictTo C := by
    funext T
    change restrictDist Y (restrictDist U T)=restrictDist Y (restrictDist C T)
    rw [N25_2.restrictDist_restrictDist (hYC.trans le_sup_right) le_top,N25_2.restrictDist_restrictDist hYC le_top]
  have he : (fun T : Fld U=>(restrictDist X T,restrictDist Y T))∘restrictTo U=
      fun T=>(restrictDist X (restrictTo B T),restrictDist Y (restrictTo C T)) := by
    funext T
    exact Prod.ext (congrFun hX T) (congrFun hY T)
  rw [he]
  exact (hInd'.comp (measurable_restrictDist X) (measurable_restrictDist Y)).map_prod_eq_prod_map_map
    ((measurable_restrictDist X).comp (measurable_restrictTo B)).aemeasurable
    ((measurable_restrictDist Y).comp (measurable_restrictTo C)).aemeasurable

end IGBlueprint.Lib.N22_1


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- Both proper and plane local equivalences become equivalence to the
same product upon reading the two disjoint buffered collars. -/
theorem collar_pair_equiv_of_local {U X Y B C : Window} {μ : Measure (Fld U)}
    (hX : insideCompactly X B) (hY : insideCompactly Y C)
    (hB : Bornology.IsBounded (points B)) (hC : Bornology.IsBounded (points C))
    (hBC : Disjoint (points B) (points C)) (hBU : B≤U) (hCU : C≤U)
    (h : Equivalent (μ.map (restrictDist (X⊔Y)))
      ((gffLaw (B⊔C) (fun _=>0)).map (restrictDist (X⊔Y)))) :
    Equivalent (μ.map (fun T=>(restrictDist X T,restrictDist Y T)))
      (((gffLaw B (fun _=>0)).map (restrictDist X)).prod
        ((gffLaw C (fun _=>0)).map (restrictDist Y))) := by
  have hXB : X≤B := fun _ hx=>hX.2 (subset_closure hx)
  have hYC : Y≤C := fun _ hy=>hY.2 (subset_closure hy)
  have hXY : X⊔Y≤B⊔C := sup_le_sup hXB hYC
  have hXYU : X⊔Y≤U := hXY.trans (sup_le hBU hCU)
  let H (T : Fld (X⊔Y)) := (restrictDist X T,restrictDist Y T)
  have hH : Measurable H := (measurable_restrictDist X).prodMk (measurable_restrictDist Y)
  have he := equivalent_map hH h
  rw [Measure.map_map hH (measurable_restrictDist (X⊔Y)),Measure.map_map hH (measurable_restrictDist (X⊔Y))] at he
  have hComp {D : Window} (hD : X⊔Y≤D) : H∘(restrictDist (X⊔Y) : Fld D→Fld (X⊔Y))=
      fun T=>(restrictDist X T,restrictDist Y T) := by
    funext T
    change (restrictDist X (restrictDist (X⊔Y) T),restrictDist Y (restrictDist (X⊔Y) T))=_
    rw [N25_2.restrictDist_restrictDist le_sup_left hD,N25_2.restrictDist_restrictDist le_sup_right hD]
  rw [hComp hXYU,hComp hXY,collar_reference_product hB hC hBC hXB hYC] at he
  exact he

theorem insideCompactly_sup {X Y B C : Window} (hX : insideCompactly X B) (hY : insideCompactly Y C) :
    insideCompactly (X⊔Y) (B⊔C) := by
  change IsCompact (closure (points X∪points Y)) ∧ closure (points X∪points Y)⊆points B∪points C
  rw [closure_union]
  exact ⟨hX.1.union hY.1,union_subset_union hX.2 hY.2⟩

theorem proper_joint_collars_equiv {U X Y B C : Window} (hU : ZBAdmissible U)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (hX : insideCompactly X B) (hY : insideCompactly Y C)
    (hB : Bornology.IsBounded (points B)) (hC : Bornology.IsBounded (points C))
    (hBne : (points B).Nonempty) (hBC : Disjoint (points B) (points C)) (hBU : B≤U) (hCU : C≤U) :
    Equivalent ((gffLaw U m).map (fun T=>(restrictDist X T,restrictDist Y T)))
      (((gffLaw B (fun _=>0)).map (restrictDist X)).prod
        ((gffLaw C (fun _=>0)).map (restrictDist Y))) := by
  have hV := insideCompactly_sup hX hY
  have hV' : X⊔Y≤B⊔C := fun _ hz=>hV.2 (subset_closure hz)
  have hWU := sup_le hBU hCU
  have he := proper_equiv_ref hU hm hWU hV.1 hV.2 (hBne.mono le_sup_left)
  rw [show (restrictField (U:=U) (X⊔Y))=restrictDist (X⊔Y) from funext (restrictField_eq (hV'.trans hWU)),
    show (restrictField (U:=B⊔C) (X⊔Y))=restrictDist (X⊔Y) from funext (restrictField_eq hV')] at he
  exact collar_pair_equiv_of_local hX hY hB hC hBC hBU hCU he

theorem plane_joint_collars_equiv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {X Y B C : Window} (hX : insideCompactly X B) (hY : insideCompactly Y C)
    (hB : Bornology.IsBounded (points B)) (hC : Bornology.IsBounded (points C))
    (hBne : (points B).Nonempty) (hBC : Disjoint (points B) (points C)) :
    Equivalent (((P.prod volume).map (model 1 h)).map (fun T=>(restrictDist X T,restrictDist Y T)))
      (((gffLaw B (fun _=>0)).map (restrictDist X)).prod
        ((gffLaw C (fun _=>0)).map (restrictDist Y))) := by
  have hV := insideCompactly_sup hX hY
  have he := unpinned_local_equiv (W:=B⊔C) (hB.union hC) (hBne.mono le_sup_left) hV hh
  exact collar_pair_equiv_of_local hX hY hB hC hBC le_top le_top he

end IGBlueprint.Lib.N22_1
