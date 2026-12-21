import IGBlueprint.Lib.N4_1Corr
import IGBlueprint.Lib.N24_3EnergyApprox

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N30_2EnergyTesting N30_2MultiplierRiesz

/-- A smooth defining function replaces the half-plane height in
the energy cutoff proof. This includes the reciprocal disk collar. -/
structure SmoothCut (W : Window) (H G : ℂ→ℝ) : Prop where
  heightSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H
  heightBound : ∃ B : ℝ,0≤B ∧ ∀ z,0<H z→‖fderiv ℝ H z‖≤B
  window : ∀ z∈points W,0<H z
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G {z|0<H z}
  bound : ∃ M : ℝ,0≤M ∧ ∀ z,0<H z→|G z|≤M*H z ∧ ‖fderiv ℝ G z‖≤M
  supp : ∃ K : Set ℂ,IsCompact K ∧ K∩{z|0<H z}⊆points W ∧
    ∀ z,0<H z→G z≠0→z∈K

def heightLift (H : ℂ→ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  Real.smoothTransition (((n:ℝ)+1)*H z-1)

def heightCut (H G : ℂ→ℝ) (n : ℕ) (z : ℂ) : ℝ := G z*heightLift H n z

theorem heightLift_smooth {H : ℂ→ℝ} (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (heightLift H n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul hH).sub contDiff_const)

theorem heightLift_zero {H : ℂ→ℝ} {n : ℕ} {z : ℂ}
    (h : ((n:ℝ)+1)*H z-1≤0) : heightLift H n z=0 :=
  Real.smoothTransition.zero_of_nonpos h

theorem heightLift_one {H : ℂ→ℝ} {n : ℕ} {z : ℂ}
    (h : 1≤((n:ℝ)+1)*H z-1) : heightLift H n z=1 :=
  Real.smoothTransition.one_of_one_le h

theorem heightLift_abs_le (H : ℂ→ℝ) (n : ℕ) (z : ℂ) : |heightLift H n z|≤1 := by
  unfold heightLift
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem heightCut_eventually_eq (H G : ℂ→ℝ) (hH : Continuous H) {z : ℂ} (hz : 0<H z) :
    ∃ N : ℕ,∀ n≥N,heightCut H G n=ᶠ[𝓝 z] G := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/H z)
  refine ⟨N,fun n hn=>?_⟩
  have h : 2<((n:ℝ)+1)*H z := (div_lt_iff₀ hz).1 (by
    have hh : (N:ℝ)≤n := by exact_mod_cast hn
    linarith)
  have ho : IsOpen {w : ℂ|2<((n:ℝ)+1)*H w} :=
    isOpen_lt continuous_const (continuous_const.mul hH)
  filter_upwards [ho.mem_nhds h] with w hw
  simp only [heightCut,heightLift_one (show 1≤((n:ℝ)+1)*H w-1 by linarith [show 2<((n:ℝ)+1)*H w from hw]),mul_one]

theorem heightCut_eventually_zero {H : ℂ→ℝ} (hH : Continuous H) (G : ℂ→ℝ) {n : ℕ} {z : ℂ}
    (hz : ((n:ℝ)+1)*H z-1<0) : heightCut H G n=ᶠ[𝓝 z] 0 := by
  have ho : IsOpen {w : ℂ|((n:ℝ)+1)*H w-1<0} :=
    isOpen_lt ((continuous_const.mul hH).sub continuous_const) continuous_const
  filter_upwards [ho.mem_nhds hz] with w hw
  simp [heightCut,heightLift_zero (show ((n:ℝ)+1)*H w-1≤0 from le_of_lt hw)]

theorem positive_height {H : ℂ→ℝ} {n : ℕ} {z : ℂ}
    (h : ¬((n:ℝ)+1)*H z-1<0) : 0<H z := by
  by_contra hn
  exact h (by linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤(n:ℝ)+1 by positivity) (not_lt.mp hn)])

theorem heightCut_smooth {W : Window} {H G : ℂ→ℝ} (hG : SmoothCut W H G) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (heightCut H G n) := by
  refine contDiff_iff_contDiffAt.2 fun z=>?_
  by_cases hz : ((n:ℝ)+1)*H z-1<0
  · exact contDiffAt_const.congr_of_eventuallyEq (heightCut_eventually_zero hG.heightSmooth.continuous G hz)
  · exact (hG.smooth.contDiffAt ((isOpen_lt continuous_const hG.heightSmooth.continuous).mem_nhds
      (positive_height hz))).mul (heightLift_smooth hG.heightSmooth n).contDiffAt

theorem heightCut_support {H G : ℂ→ℝ} (hH : Continuous H) {K : Set ℂ} (hK : IsCompact K)
    (hGK : ∀ z,0<H z→G z≠0→z∈K) (n : ℕ) :
    tsupport (heightCut H G n)⊆K∩{z|1≤((n:ℝ)+1)*H z} := by
  refine closure_minimal (fun z hz=>?_) (hK.isClosed.inter (isClosed_le continuous_const (continuous_const.mul hH)))
  change G z*heightLift H n z≠0 at hz
  have h : ¬((n:ℝ)+1)*H z-1≤0 := fun hh=>(right_ne_zero_of_mul hz) (heightLift_zero hh)
  exact ⟨hGK z (positive_height fun hh=>h hh.le) (left_ne_zero_of_mul hz),by
    change 1≤((n:ℝ)+1)*H z
    linarith [not_le.1 h]⟩

theorem heightCut_zeroSpace {W : Window} {H G : ℂ→ℝ} (hG : SmoothCut W H G) (n : ℕ) :
    heightCut H G n∈zeroSpace (points W) := by
  obtain ⟨K,hK,hKW,hGK⟩ := hG.supp
  have h := heightCut_support hG.heightSmooth.continuous hK hGK n
  refine ⟨heightCut_smooth hG n,?_ ,?_⟩
  · exact (hK.inter_right (isClosed_le continuous_const (continuous_const.mul hG.heightSmooth.continuous))).of_isClosed_subset
      (isClosed_tsupport _) h
  · intro z hz
    have hh := h hz
    exact hKW ⟨hh.1,positive_height fun hn=>by linarith [show 1≤((n:ℝ)+1)*H z from hh.2]⟩

/-- The gradient estimate uses the defining function only at
positive-height points. -/
theorem heightCut_gradient_bound {W : Window} {H G : ℂ→ℝ} (hG : SmoothCut W H G) :
    ∃ C : ℝ,∀ n z,‖fderiv ℝ (heightCut H G n) z‖≤C := by
  obtain ⟨B,hB⟩ := N4_1.exists_deriv_bound_st
  obtain ⟨A,hA0,hA⟩ := hG.heightBound
  obtain ⟨M,hM0,hM⟩ := hG.bound
  refine ⟨M*2*B*A+M,fun n z=>?_⟩
  by_cases h0 : ((n:ℝ)+1)*H z-1<0
  · rw [(heightCut_eventually_zero hG.heightSmooth.continuous G h0).fderiv_eq,fderiv_const_apply,norm_zero]
    positivity
  have hz := positive_height h0
  have hdG := (hG.smooth.contDiffAt ((isOpen_lt continuous_const hG.heightSmooth.continuous).mem_nhds hz)).differentiableAt (by simp)
  have hdH := hG.heightSmooth.differentiable (by simp) z
  have hdL := (heightLift_smooth hG.heightSmooth n).differentiable (by simp) z
  have e : fderiv ℝ (heightCut H G n) z=G z • fderiv ℝ (heightLift H n) z+heightLift H n z • fderiv ℝ G z :=
    fderiv_mul hdG hdL
  obtain ⟨hGz,hGrad⟩ := hM z hz
  have hKey : |G z| * ‖fderiv ℝ (heightLift H n) z‖≤M*2*B*A := by
    by_cases h1 : 1<((n:ℝ)+1)*H z-1
    · have he : heightLift H n=ᶠ[𝓝 z] fun _=>1 := by
        have ho : IsOpen {w : ℂ|1<((n:ℝ)+1)*H w-1} :=
          isOpen_lt continuous_const ((continuous_const.mul hG.heightSmooth.continuous).sub continuous_const)
        filter_upwards [ho.mem_nhds h1] with w hw
        exact heightLift_one (le_of_lt hw)
      rw [he.fderiv_eq,fderiv_const_apply,norm_zero,mul_zero]
      positivity
    have hU : ((n:ℝ)+1)*H z≤2 := by linarith [not_lt.1 h1]
    let g : ℂ→ℝ := fun w=>((n:ℝ)+1)*H w-1
    have hg : HasFDerivAt g (((n:ℝ)+1) • fderiv ℝ H z) z := by
      simpa only [g] using (hdH.hasFDerivAt.const_mul ((n:ℝ)+1)).sub_const 1
    have hs := (Real.smoothTransition.contDiff (n:=1)).differentiable one_ne_zero (g z)
    have hh := (hs.hasDerivAt.hasFDerivAt.comp z hg).fderiv
    change fderiv ℝ (heightLift H n) z=_ at hh
    have hB' : ‖deriv Real.smoothTransition (g z)‖≤(B:ℝ) := hB _
    have hL : ‖fderiv ℝ (heightLift H n) z‖≤(B:ℝ)*(((n:ℝ)+1)*A) := by
      rw [hh]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg (by positivity),ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul]
      exact mul_le_mul hB' (mul_le_mul_of_nonneg_left (hA _ hz) (by positivity)) (by positivity) (by positivity)
    calc
      _≤(M*H z)*((B:ℝ)*(((n:ℝ)+1)*A)) := mul_le_mul hGz hL (norm_nonneg _) (by positivity)
      _=M*B*A*(((n:ℝ)+1)*H z) := by ring
      _≤M*B*A*2 := by gcongr
      _=M*2*B*A := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs];exact hKey
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (heightLift_abs_le H n z)).trans hGrad

end IGBlueprint.Lib.N24_3
