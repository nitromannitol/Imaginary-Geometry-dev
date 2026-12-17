import IGBlueprint.Lib.N4_5O
import IGBlueprint.Fields
import InteractingSLE.GFF.LocalSets.MarkovNesting

/-!
# Node 4.5, the mean given the chord: Green covariance on a closed part of a domain

A test supported in an open part `C` of an open `V ⊆ ℍ` that is closed in `V` (a union of
components of `V`) has the same zero boundary variance in `V` as in `C` (`cov_clopen`): a test
function of `V` cut to `C` is a test function of `C` with the same pairing and no more energy.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology

namespace IGBlueprint.Lib.N4_5R

open QuantumZipper QuantumZipper.K3 InteractingSLE InteractingSLE.LocalSets LQGMetric
  IGBlueprint.Lib.N4_5O

variable {C V : Set ℂ}

theorem indicator_eq_zero_near (hcl : closure C ∩ V ⊆ C) {f : ℂ → ℝ} (hfV : tsupport f ⊆ V)
    {z : ℂ} (hz : z ∉ C) : C.indicator f =ᶠ[𝓝 z] fun _ => 0 := by
  by_cases hzc : z ∈ closure C
  · have hzf : z ∉ tsupport f := fun h => hz (hcl ⟨hzc, hfV h⟩)
    have h0 := notMem_tsupport_iff_eventuallyEq.1 hzf
    filter_upwards [h0] with y hy
    by_cases hy' : y ∈ C
    · rw [indicator_of_mem hy', hy]; rfl
    · rw [indicator_of_notMem hy']
  · have hop : IsOpen (closure C)ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [hop.mem_nhds hzc] with y hy
    rw [indicator_of_notMem fun h => hy (subset_closure h)]

theorem indicator_eq_near (hC : IsOpen C) {f : ℂ → ℝ} {z : ℂ} (hz : z ∈ C) :
    C.indicator f =ᶠ[𝓝 z] f := by
  filter_upwards [hC.mem_nhds hz] with y hy
  rw [indicator_of_mem hy]

theorem support_ind (f : ℂ → ℝ) : Function.support (C.indicator f) ⊆ Function.support f :=
  fun y hy => by
    by_cases h : y ∈ C
    · rwa [Function.mem_support, indicator_of_mem h] at hy
    · exact absurd (indicator_of_notMem h f) hy

theorem mem_zeroSpace_indicator (hC : IsOpen C) (hcl : closure C ∩ V ⊆ C) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace V) : C.indicator f ∈ zeroSpace C := by
  refine ⟨?_, hf.2.1.mono' ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ C
    · exact hf.1.contDiffAt.congr_of_eventuallyEq (indicator_eq_near hC hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (indicator_eq_zero_near hcl hf.2.2 hz)
  · exact (support_ind f).trans subset_closure
  · intro z hz
    have h1 : z ∈ tsupport f := closure_mono (support_ind f) hz
    have h2 : z ∈ closure C := closure_mono (fun y hy => by
      by_contra hc
      exact hy (indicator_of_notMem hc f)) hz
    exact hcl ⟨h2, hf.2.2 h1⟩

theorem fderiv_indicator (hC : IsOpen C) (hcl : closure C ∩ V ⊆ C) {f : ℂ → ℝ}
    (hfV : tsupport f ⊆ V) (z : ℂ) :
    fderiv ℝ (C.indicator f) z = C.indicator (fderiv ℝ f) z := by
  by_cases hz : z ∈ C
  · rw [(indicator_eq_near hC hz).fderiv_eq, indicator_of_mem hz]
  · rw [(indicator_eq_zero_near hcl hfV hz).fderiv_eq, indicator_of_notMem hz, fderiv_const_apply]

theorem integrable_sq_fderiv {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) :
    Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
  have hc : Continuous (fderiv ℝ f) := hf.1.continuous_fderiv (by simp)
  refine (hc.norm.pow 2).integrable_of_hasCompactSupport ?_
  have h2 : HasCompactSupport fun z => ‖fderiv ℝ f z‖ := (hf.2.1.fderiv (𝕜 := ℝ)).norm
  simpa only [sq] using h2.mul_left

theorem energy_indicator_le (hC : IsOpen C) (hcl : closure C ∩ V ⊆ C) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace V) : energyC (C.indicator f) ≤ energyC f := by
  unfold energyC
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ (integrable_sq_fderiv hf) fun z => ?_)
    (by positivity)
  · exact integrable_sq_fderiv (mem_zeroSpace_indicator hC hcl hf)
  · rw [fderiv_indicator hC hcl hf.2.2]
    by_cases hz : z ∈ C
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, norm_zero]
      exact pow_two_nonneg _ |>.trans_eq' (by ring)

theorem eq_zero_of_energy {U : Set ℂ} {g : ℂ → ℝ} (hg : g ∈ zeroSpace U) (hE : energyC g = 0) :
    g = 0 := by
  have hint : ∫ z, ‖fderiv ℝ g z‖ ^ 2 = 0 := by
    unfold energyC at hE
    rcases mul_eq_zero.1 hE with h | h
    · exact absurd h (by positivity)
    · exact h
  have hc : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => by positivity)
    (integrable_sq_fderiv hg)).1 hint
  have hall : (fun z => ‖fderiv ℝ g z‖ ^ 2) = fun _ => (0 : ℝ) :=
    (hc.norm.pow 2).ae_eq_iff_eq volume continuous_const |>.1 hae
  have hd : ∀ z, fderiv ℝ g z = 0 := fun z => by
    have := congrFun hall z
    simpa using this
  have hdiff : Differentiable ℝ g := hg.1.differentiable (by simp)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∉ tsupport g := by
    by_contra h
    push Not at h
    exact hg.2.1.isCompact.ne_univ (eq_univ_of_forall h)
  have h0 : g z₀ = 0 := image_eq_zero_of_notMem_tsupport hz₀
  funext z
  rw [Pi.zero_apply, is_const_of_fderiv_eq_zero hdiff hd z z₀, h0]

/-- **The variance of a test supported in a closed open part of the domain.** -/
theorem cov_clopen (hV : IsOpen V) (hVH : V ⊆ QuantumZipper.H) (hC : IsOpen C) (hCV : C ⊆ V)
    (hcl : closure C ∩ V ⊆ C) (φ : IGBlueprint.HTest) (hφ : tsupport φ ⊆ C) :
    zeroGFFTestCov V φ φ = zeroGFFTestCov C φ φ := by
  have hCH := hCV.trans hVH
  refine le_antisymm (cov_le_of hV hVH φ (zeroGFFTestCov_self_nonneg hC hCH φ) fun f hf hE => ?_)
    (zeroGFFTestCov_mono hC hV hCV hVH φ)
  set g := C.indicator f
  have hg := mem_zeroSpace_indicator hC hcl hf
  have hpair : ∫ z, φ z * g z = ∫ z, φ z * f z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ C
    · simp only [g, indicator_of_mem hz]
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
      simp [this]
  have hle := energy_indicator_le hC hcl hf
  have hge : 0 ≤ energyC g := by unfold energyC; positivity
  rcases hge.lt_or_eq with hpos | hzero
  · calc (∫ z, φ z * f z) ^ 2 / energyC f ≤ (∫ z, φ z * g z) ^ 2 / energyC g := by
          rw [← hpair]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hpos hle
      _ ≤ zeroGFFTestCov C φ φ := sup_le_cov hC hCH φ hg hpos
  · have h0 : g = 0 := eq_zero_of_energy hg hzero.symm
    rw [← hpair, h0]
    simp only [Pi.zero_apply, mul_zero, integral_zero]
    rw [zero_pow two_ne_zero, zero_div]
    exact zeroGFFTestCov_self_nonneg hC hCH φ

end IGBlueprint.Lib.N4_5R
