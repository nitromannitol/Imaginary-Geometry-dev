import IGBlueprint.Lib.N25_5BankPairing
import IGBlueprint.Lib.N30_2AmbientCov

/-! Actual Green variance at a genuine prime-end bank. The covariance
bound applies in every smaller surviving open set, including in a
whole-plane background where global test admissibility is unavailable. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

open scoped N25Bank

namespace IGBlueprint.Lib.N25_5BankCovariance

open N25_5BankRectangle N25_5BankPairing N30_2AmbientCov

/-- Finite compact density with an energy bound is admissible in the
original open set containing that compact density. -/
theorem admissible_of_pair_bound {A : Set ℂ} {ρ : ℂ → ℝ} (hρ : Continuous ρ)
    (hρK : HasCompactSupport ρ) (hρS : tsupport ρ ⊆ A) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u ∈ zeroSpace A, (∫ z, u z ∂testMeasPos ρ)^2 ≤ C*dirichletEnergyOn A u) :
    IsAdmissibleDual A (zeroSpace A) (testMeasPos ρ) := by
  refine ⟨(isGoodMeas_withDensity hρ hρK).1,
    ⟨tsupport ρ,hρK.isCompact,hρS.trans subset_closure,testMeasPos_compl_tsupport ρ⟩,?_⟩
  suffices h : dualNormSq A (zeroSpace A) (testMeasPos ρ) ≤ ENNReal.ofReal C from
    h.trans_lt ENNReal.ofReal_lt_top
  unfold dualNormSq
  refine iSup_le fun u => iSup_le fun hu => ENNReal.ofReal_le_ofReal ?_
  exact (div_le_iff₀ hu.2).2 (hb u hu.1)

/-- The pushed test has both dual measures admissible, from the actual
bank collar estimate alone. -/
theorem bankPush_admissible {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : BankChartHyp[A, r, f])
    (ψ : Test (hCap r))
    {a b e s : ℝ} (hab : a ≤ b) (he : 0 ≤ e) (hs : s < r)
    (hRect : bankRect a b e ⊆ ball 0 s) (hψ : tsupport ψ ⊆ bankRect a b e) :
    let ρ := confPushTest (bankBijection hf) ψ
    IsAdmissibleDual A (zeroSpace A) (testMeasPos ρ) ∧
      IsAdmissibleDual A (zeroSpace A) (testMeasNeg ρ) := by
  let ρ := confPushTest (bankBijection hf) ψ
  have hρA : tsupport ρ ⊆ A := ρ.tsupport_subset.trans (image_subset_iff.2 hf.2.2.2.1)
  let p (z : ℂ) := max (ψ z) 0
  let q (z : ℂ) := max (-ψ z) 0
  have hp : Continuous p := ψ.continuous.max continuous_const
  have hq : Continuous q := ψ.continuous.neg.max continuous_const
  have hpS : tsupport p ⊆ tsupport ψ := by
    apply closure_mono
    intro z hz hzψ
    apply hz
    simp [p,show ψ z = 0 from hzψ]
  have hqS : tsupport q ⊆ tsupport ψ := by
    apply closure_mono
    intro z hz hzψ
    apply hz
    simp [q,show ψ z = 0 from hzψ]
  have hpK : HasCompactSupport p := ψ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport p) hpS
  have hqK : HasCompactSupport q := ψ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport q) hqS
  refine ⟨admissible_of_pair_bound ρ.continuous ρ.hasCompactSupport hρA
    (C := (2*Real.pi)*e^2*(∫ z, p z^2)) (by positivity) ?_,
    admissible_of_pair_bound (ρ.continuous.neg) ρ.hasCompactSupport.neg
      (by simpa using hρA) (C := (2*Real.pi)*e^2*(∫ z, q z^2)) (by positivity) ?_⟩
  · intro u hu
    rw [integral_testMeasPos_K3 ρ.continuous.measurable,integral_max_confPushTest (bankBijection hf) ψ u]
    have h := bankChart_pair_sq hf hu hp hpK hab he hs hRect (hpS.trans hψ)
    have hE : ∫ z, ‖fderiv ℝ u z‖^2 = 2*Real.pi*dirichletEnergyOn A u := by
      rw [energy_eq_of_tsupport_subset hu.2.2,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    rw [hE] at h
    rw [show (fun z => max (ψ z) 0*u (f z)) = fun z => u (f z)*p z from funext fun z => mul_comm _ _]
    convert h using 1 <;> ring
  · intro u hu
    rw [integral_testMeasPos_K3 (ρ := fun z => -ρ z) (ρ.continuous.neg.measurable)]
    change (∫ z, max (-ρ z) 0*u z)^2 ≤ _
    rw [integral_max_neg_confPushTest (bankBijection hf) ψ u]
    have h := bankChart_pair_sq hf hu hq hqK hab he hs hRect (hqS.trans hψ)
    have hE : ∫ z, ‖fderiv ℝ u z‖^2 = 2*Real.pi*dirichletEnergyOn A u := by
      rw [energy_eq_of_tsupport_subset hu.2.2,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    rw [hE] at h
    rw [show (fun z => max (-ψ z) 0*u (f z)) = fun z => u (f z)*q z from funext fun z => mul_comm _ _]
    convert h using 1 <;> ring

/-- Actual covariance of this pushed test on every subdomain of the
original bank domain, bounded by the chart collar width squared times
the squared test norm. -/
theorem bankPush_cov_le {A B : Window} {r : ℝ} {f : ℂ → ℂ} (hf : BankChartHyp[points A, r, f])
    (hBA : B ≤ A)
    (ψ : Test (hCap r))
    {a b e s : ℝ} (hab : a ≤ b) (he : 0 ≤ e) (hs : s < r)
    (hRect : bankRect a b e ⊆ ball 0 s) (hψ : tsupport ψ ⊆ bankRect a b e) :
    let ρ := confPushTest (bankBijection hf) ψ
    0 ≤ greenCov (points B) ρ ρ ∧ greenCov (points B) ρ ρ ≤
      (2*Real.pi)*e^2*(∫ z, (ψ z)^2) := by
  let ρ := confPushTest (bankBijection hf) ψ
  have hρA : tsupport ρ ⊆ A := ρ.tsupport_subset.trans (image_subset_iff.2 hf.2.2.2.1)
  let χ : Test A := ⟨ρ,ρ.contDiff,ρ.hasCompactSupport,hρA⟩
  obtain ⟨hp,hn⟩ := bankPush_admissible hf ψ hab he hs hRect hψ
  haveI := hp.1
  haveI := hn.1
  have hpB : IsAdmissibleDual B (zeroSpace B) ((testMeasPos χ).restrict B) := admissible_restrict hBA hp
  have hnB : IsAdmissibleDual B (zeroSpace B) ((testMeasNeg χ).restrict B) := admissible_restrict hBA hn
  have hV := isDNSpace_zeroSpace (B : Set ℂ)
  let v := ambientRiesz B χ
  have hc : greenCov (points B) ρ ρ = ‖v‖^2 := by
    change zeroGFFTestCov (B : Set ℂ) χ χ = ‖ambientRiesz B χ‖^2
    rw [ambient_cov_eq_inner_of_adm hBA χ χ ⟨hp,hn⟩ ⟨hp,hn⟩,real_inner_self_eq_norm_sq]
  change 0 ≤ greenCov (points B) ρ ρ ∧ greenCov (points B) ρ ρ ≤ _
  rw [hc]
  let C := 2*Real.pi*e^2*(∫ z, (ψ z)^2)
  have hC : 0 ≤ C := by positivity
  refine ⟨sq_nonneg _,?_⟩
  by_cases hpos : ∃ u ∈ zeroSpace B, 0 < dirichletEnergyOn B u
  · have hb (u : ℂ → ℝ) (hu : u ∈ zeroSpace B) :
        ⟪v,gradFeat B u⟫ ≤ Real.sqrt C*‖gradFeat B u‖ := by
      have huA : u ∈ zeroSpace A := ⟨hu.1,hu.2.1,hu.2.2.trans hBA⟩
      have hvan : ∀ z ∉ (B : Set ℂ), u z = 0 :=
        fun z hz => image_eq_zero_of_notMem_tsupport (fun hs => hz (hu.2.2 hs))
      have heq : ⟪v,gradFeat B u⟫ = ∫ z, u (f z)*ψ z := by
        change ⟪ambientRiesz B χ,gradFeat B u⟫ = _
        rw [ambientRiesz,inner_sub_left,pair_rieszVec hV hpB hpos u hu,pair_rieszVec hV hnB hpos u hu,
          setIntegral_eq_integral_of_forall_compl_eq_zero hvan,setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
          integral_mul_test_eq χ huA]
        change (∫ z, u z*(confPushTest (bankBijection hf) ψ) z) = _
        exact integral_mul_confPushTest (bankBijection hf) ψ u
      have hs' := bankChart_pair_sq hf huA ψ.continuous ψ.hasCompactSupport hab he hs hRect hψ
      have hnorm : ‖gradFeat B u‖^2 = dirichletEnergyOn B u :=
        norm_gradFeat_sq (hV.smooth _ hu) (hV.energy _ hu)
      have hE : ∫ z, ‖fderiv ℝ u z‖^2 = 2*Real.pi*dirichletEnergyOn B u := by
        rw [energy_eq_of_tsupport_subset hu.2.2,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
      rw [hE] at hs'
      have hs'' : (∫ z, u (f z)*ψ z)^2 ≤ (Real.sqrt C*‖gradFeat B u‖)^2 := by
        rw [mul_pow,Real.sq_sqrt hC,hnorm]
        convert hs' using 1 <;> ring
      rw [heq]
      exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by rwa [sq_abs]))
    have hv : v ∈ closure (Submodule.span ℝ (gradFeat B '' zeroSpace B) : Set (GradSpace B)) := by
      rw [← Submodule.topologicalClosure_coe]
      exact ambientRiesz_mem B χ
    have hself : ⟪v,v⟫ ≤ Real.sqrt C*‖v‖ := by
      refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)) hv
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_image_of_mem_span hV hw
      exact hb u hu
    rw [real_inner_self_eq_norm_sq] at hself
    have hnorm : ‖v‖ ≤ Real.sqrt C := by
      by_contra h
      have hp' : 0 < ‖v‖ := (Real.sqrt_nonneg C).trans_lt (lt_of_not_ge h)
      nlinarith [mul_pos (sub_pos.2 (lt_of_not_ge h)) hp']
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hC)
  · have hzero : v = 0 := eq_zero_of_mem_gradClosure_of_nopos hV hpos (ambientRiesz_mem B χ)
    rw [hzero,norm_zero,zero_pow two_ne_zero]
    exact hC

/-- The actual bank-pushed variance scales quadratically even when the
ambient window has not been assumed globally Greenian. -/
theorem bankPush_cov_smul_self {A B : Window} {r : ℝ} {f : ℂ → ℂ}
    (hf : BankChartHyp[points A, r, f]) (hBA : B ≤ A)
    (ψ : Test (hCap r)) {a b e s : ℝ} (hab : a ≤ b) (he : 0 ≤ e) (hs : s < r)
    (hRect : bankRect a b e ⊆ ball 0 s) (hψ : tsupport ψ ⊆ bankRect a b e) (t : ℝ) :
    let ρ := confPushTest (bankBijection hf) ψ
    greenCov (points B) (t • ρ : Test (bankImage hf)) (t • ρ : Test (bankImage hf)) =
      t^2 * greenCov (points B) ρ ρ := by
  let ρ := confPushTest (bankBijection hf) ψ
  have hρA : tsupport ρ ⊆ A := ρ.tsupport_subset.trans (image_subset_iff.2 hf.2.2.2.1)
  let χ : Test A := ⟨ρ,ρ.contDiff,ρ.hasCompactSupport,hρA⟩
  have hψt : tsupport (t • ψ : Test (hCap r)) ⊆ bankRect a b e :=
    (tsupport_smul_subset_right (fun _ : ℂ => t) (ψ : ℂ → ℝ)).trans hψ
  have hχ := bankPush_admissible hf ψ hab he hs hRect hψ
  have htχ := bankPush_admissible hf (t • ψ) hab he hs hRect hψt
  have hpush : confPushTest (bankBijection hf) (t • ψ) = t • ρ := map_smul _ _ _
  dsimp only at htχ
  rw [hpush] at htχ
  change zeroGFFTestCov (B : Set ℂ) (t • χ : Test A) (t • χ : Test A) =
    t^2 * zeroGFFTestCov (B : Set ℂ) χ χ
  exact ambient_cov_smul_self_of_adm hBA t χ hχ htχ

end IGBlueprint.Lib.N25_5BankCovariance
