import IGBlueprint.Lib.N22_1PlaneGermAnchor
import LQGMetric.Field.MarkovGermVer3F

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
      (∀ (n : ℕ) z,‖z‖≤(n:ℝ)→cut n z=1) ∧
      Tendsto (fun n=>gradFeat (points D) (fun z=>cut n z*f z)) atTop
        (𝓝 (gradFeat (points D) f)) := by
  let cut (n : ℕ) := logInf ((n:ℝ)+4) (((n:ℝ)+4)^2)
  have hr (n : ℕ) : 0<(n:ℝ)+4 := by positivity
  have h2r (n : ℕ) : 2*((n:ℝ)+4)<((n:ℝ)+4)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hcut (n : ℕ) : cut n∈zeroSpace ((⊤ : Window):Set ℂ) := logInf_mem_zeroSpace (hr n) (h2r n)
  have hcut1 (n : ℕ) (z : ℂ) (hz : ‖z‖≤(n:ℝ)) : cut n z=1 :=
    logInf_eq_one (hr n) (h2r n) (by linarith)
  have hcutb (n : ℕ) (z : ℂ) : 0≤cut n z ∧ cut n z≤1 :=
    logInf_mem_Icc ((n:ℝ)+4) (((n:ℝ)+4)^2) z
  have hcutE : Tendsto (fun n : ℕ=>∫ z,‖fderiv ℝ (cut n) z‖^2) atTop (𝓝 0) := by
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
      (((hf.of_le (by simp)).continuous_fderiv one_ne_zero).norm.pow 2)).aestronglyMeasurable
  have hAb (n : ℕ) (z : ℂ) : ‖A n z‖≤‖fderiv ℝ f z‖^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [A];positivity)]
    apply mul_le_of_le_one_left (sq_nonneg _)
    have := hcutb n z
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
    have hcutd := ((hcut n).1.of_le (by simp)).differentiable one_ne_zero z
    have hfd := (hf.of_le (by simp)).differentiable one_ne_zero z
    have he : G n=fun z=>(cut n z-1)*f z := by funext z;dsimp [G,F];ring
    rw [he]
    change ‖fderiv ℝ ((fun z=>cut n z-1)*f) z‖^2≤_
    rw [fderiv_mul (hcutd.sub_const _) hfd,fderiv_sub_const]
    have hn := norm_add_le ((cut n z-1) • fderiv ℝ f z) (f z • fderiv ℝ (cut n) z)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hbb : |f z|^2≤K^2 := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    have hmul := mul_le_mul_of_nonneg_right hbb (sq_nonneg ‖fderiv ℝ (cut n) z‖)
    dsimp [A]
    nlinarith [sq_nonneg (|cut n z-1| * ‖fderiv ℝ f z‖-|f z| * ‖fderiv ℝ (cut n) z‖),
      sq_abs (cut n z-1)]
  have hGi (n : ℕ) : Integrable (fun z=>‖fderiv ℝ (G n) z‖^2) := by
    apply ((hAint n).const_mul 2 |>.add ((hcuti n).const_mul (2*K^2))).mono'
    · exact (((hGs n).of_le (by simp)).continuous_fderiv one_ne_zero).norm.pow 2 |>.aestronglyMeasurable
    · exact ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hGb n z
  have hGL : Tendsto (fun n=>∫ z,‖fderiv ℝ (G n) z‖^2) atTop (𝓝 0) := by
    have hbound (n : ℕ) := integral_mono (hGi n) (((hAint n).const_mul 2).add ((hcuti n).const_mul (2*K^2))) (hGb n)
    have hbound' (n : ℕ) : (∫ z,‖fderiv ℝ (G n) z‖^2)≤2*(∫ z,A n z)+2*K^2*(∫ z,‖fderiv ℝ (cut n) z‖^2) := by
      have hh := hbound n
      change _≤∫ z,2*A n z+2*K^2*‖fderiv ℝ (cut n) z‖^2 at hh
      rw [integral_add ((hAint n).const_mul 2) ((hcuti n).const_mul (2*K^2)),integral_const_mul,integral_const_mul] at hh
      exact hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n=>integral_nonneg fun z=>sq_nonneg _) hbound'
    simpa using (hAL.const_mul 2).add (hcutE.const_mul (2*K^2))
  have hDiff (n : ℕ) : gradFeat (points D) (G n)=gradFeat (points D) (F n)-gradFeat (points D) f := by
    let hL := memLp_gradVal (D:=points D) ((hGs n).of_le (by simp)) (hGi n).integrableOn
    let hLF := memLp_gradVal (D:=points D) ((hFs n).of_le (by simp)) (hFi n).integrableOn
    let hLf := memLp_gradVal (D:=points D) (hf.of_le (by simp)) hE.integrableOn
    rw [gradFeat,dif_pos hL,gradFeat,dif_pos hLF,gradFeat,dif_pos hLf,←MemLp.toLp_sub]
    apply MemLp.toLp_congr
    exact ae_of_all _ fun p=>by
      have hFd : DifferentiableAt ℝ (F n) p.1 := ((hFs n).differentiable (by simp)).differentiableAt
      have hfd : DifferentiableAt ℝ f p.1 := (hf.differentiable (by simp)).differentiableAt
      have he : fderiv ℝ (fun z=>F n z-f z) p.1=fderiv ℝ (F n) p.1-fderiv ℝ f p.1 := fderiv_sub hFd hfd
      simp only [gradVal,G,Pi.sub_apply,he,ContinuousLinearMap.sub_apply]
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
