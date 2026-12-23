import IGBlueprint.Lib.N11_1FinShell

/-! # Node 11.1: the energy near the gates

If the smaller domain contains a band of radius `R` in the level, an element of the orthogonal
complement has energy at most `O(1/J)` in the middle part, `J` being the number of shells. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE.LocalSets (energyC norm_gradFeat_sq_eq_energyC)
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

/-- The middle part. -/
def mid (l M : ℝ) : Set ℂ := Complex.exp '' box (Ioo (l - M) (l + M)) 0 Real.pi

theorem isOpen_mid (l M : ℝ) : IsOpen (mid l M) :=
  (gated_exp.conf (isOpen_box isOpen_Ioo _ _) (box_mono (subset_univ _) _ _)).isOpen_target

def shell (l : ℝ) (j : ℕ) : Set ℝ := {x | |x - l| ∈ Ioo (j : ℝ) (j + 1)}

theorem isOpen_shell (l : ℝ) (j : ℕ) : IsOpen (shell l j) :=
  isOpen_Ioo.preimage (by fun_prop : Continuous fun x : ℝ => |x - l|)

theorem shell_disj (l : ℝ) {i j : ℕ} (h : i ≠ j) : Disjoint (shell l i) (shell l j) := by
  rw [disjoint_left]
  intro x hi hj
  have h1 : (i : ℝ) < j + 1 := hi.1.trans hj.2
  have h2 : (j : ℝ) < i + 1 := hj.1.trans hi.2
  have h3 : i < j + 1 := by exact_mod_cast h1
  have h4 : j < i + 1 := by exact_mod_cast h2
  omega

variable {D V : Set ℂ} {l R : ℝ}

theorem shell_weight {L : ℝ} (hL : 0 < L) (h : ∀ t, |deriv stepF t| ≤ L) (hDH : D ⊆ QuantumZipper.H)
    (hVD : V ⊆ D) {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) (j : ℕ) :
    ∫⁻ z in V, ENNReal.ofReal (‖fderiv ℝ (levF l j) z‖ ^ 2 * f z ^ 2) ≤
      ENNReal.ofReal ((2 * L) ^ 2 * Real.pi ^ 2) *
        ∫⁻ z in Complex.exp '' box (shell l j) 0 Real.pi, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  have hc := lev_hcut hL h l j
  have hfH : f ∈ zeroSpace QuantumZipper.H := ⟨hf.1, hf.2.1, hf.2.2.trans hDH⟩
  have hsm : MeasurableSet (box (shell l j) 0 Real.pi) :=
    measurableSet_box (isOpen_shell l j).measurableSet _ _
  have hu := box_mono (subset_univ (shell l j)) 0 Real.pi
  refine (lintegral_mono_set (hVD.trans hDH)).trans ?_
  rw [levF, cutF_lintegral gated_exp QuantumZipper.isOpen_H hc QuantumZipper.isOpen_H subset_rfl
    ((image_mono (box_mono hc.sub _ _)).trans gated_exp.maps.image_subset) fun w => f w ^ 2]
  have hbm := measurableSet_box (isCompact_Icc (a := l - ((j : ℝ) + 3 / 4))
    (b := l + (j + 3 / 4))).measurableSet 0 Real.pi
  have h1 : ∫⁻ z in box (Icc (l - ((j : ℝ) + 3 / 4)) (l + (j + 3 / 4))) 0 Real.pi,
      ENNReal.ofReal (deriv (lev l j) z.re ^ 2 * f (Complex.exp z) ^ 2) ≤
      ∫⁻ z in box (shell l j) 0 Real.pi, ENNReal.ofReal ((2 * L) ^ 2) *
        ENNReal.ofReal (pull univ Real.pi Complex.exp f z ^ 2) := by
    rw [← lintegral_indicator hbm, ← lintegral_indicator hsm]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ box (Icc (l - ((j : ℝ) + 3 / 4)) (l + (j + 3 / 4))) 0 Real.pi
    · rw [indicator_of_mem hz]
      by_cases hd : deriv (lev l j) z.re = 0
      · rw [hd]
        simp
      · have hz2 : z ∈ box (shell l j) 0 Real.pi := ⟨lev_deriv hd, hz.2⟩
        rw [indicator_of_mem hz2, pull_eq (hu hz2), ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc.slope _) 2
    · rw [indicator_of_notMem hz]
      exact zero_le
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  refine mul_le_mul_right ?_ _
  have h2 := gated_exp.box_sq hfH (isOpen_shell l j).measurableSet (subset_univ _)
    Real.pi_pos.le (Or.inl rfl)
  rw [sub_zero, gated_exp.energy_image hfH (isOpen_box (isOpen_shell l j) _ _) hu] at h2
  exact h2

theorem mid_le {L : ℝ} (hL : 0 < L) (h : ∀ t, |deriv stepF t| ≤ L) (hD : IsOpen D)
    (hDH : D ⊆ QuantumZipper.H) (hVD : V ⊆ D) {j : ℕ} (hj : (j : ℝ) + 1 ≤ R)
    (hDV : ∀ z ∈ D, |Real.log ‖z‖ - l| ≤ R → z ∈ V) {M : ℕ} (hM : M ≤ j)
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) :
    (∫⁻ z in mid l M, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)).toReal ≤
      (2 * L) ^ 2 * Real.pi ^ 2 *
        (∫⁻ z in Complex.exp '' box (shell l j) 0 Real.pi,
          ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)).toReal +
      2 * Real.pi * ⟪gradFeat D f, gradFeat D fun z => levF l j z * (levF l j z * f z)⟫ := by
  have hc := levF_cut hL h hj hDH hVD hDV
  have hE := hc.energy hD hVD hf
  set χ := levF l j with hχ
  have hfin : ∀ S : Set ℂ, ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≠ ⊤ := fun S =>
    ((setLIntegral_le_lintegral _ _).trans_lt (by
      rw [lintegral_energy hf]; exact ENNReal.ofReal_lt_top)).ne
  have hχf : (fun z => χ z * f z) ∈ zeroSpace D :=
    ⟨(hc.mem f hf).1, (hc.mem f hf).2.1, (hc.mem f hf).2.2.trans hVD⟩
  -- the middle part sees the cut function
  have h1 : ∫⁻ z in mid l M, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * energyC fun z => χ z * f z) := by
    rw [← lintegral_energy hχf]
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (mid l M) _)
    refine setLIntegral_congr_fun (isOpen_mid l M).measurableSet fun z hz => ?_
    have h2 : (fun z => χ z * f z) =ᶠ[𝓝 z] f := by
      filter_upwards [(isOpen_mid l M).mem_nhds hz] with v hv
      obtain ⟨hvH, hvl⟩ := mem_exp_image.1 hv
      rw [hχ, levF_eq hvH, lev_one, one_mul]
      have : (M : ℝ) ≤ j := by exact_mod_cast hM
      rw [abs_le]
      exact ⟨by linarith [hvl.1], by linarith [hvl.2]⟩
    rw [h2.fderiv_eq]
  have h3 : ∫ z in V, ‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2 ≤ (2 * L) ^ 2 * Real.pi ^ 2 *
        (∫⁻ z in Complex.exp '' box (shell l j) 0 Real.pi,
          ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hc.integrable hf).aestronglyMeasurable]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))
      (shell_weight hL h hDH hVD hf j)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h4 : 0 ≤ energyC fun z => χ z * f z := by
    rw [← norm_gradFeat_sq_eq_energyC hχf]
    exact sq_nonneg _
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity), hE, mul_add]
  refine add_le_add ?_ le_rfl
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact h3

theorem inner_small {χ : ℂ → ℝ} {C : ℝ} (hc : Cut D V χ C) (_hD : IsOpen D) (hV : IsOpen V)
    (hVD : V ⊆ D) {e : GradSpace D} (he : e ∈ Perp D V) {f : ℕ → ℂ → ℝ}
    (hf : ∀ n, f n ∈ zeroSpace D) (hfe : Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e)) :
    Tendsto (fun n => ⟪gradFeat D (f n), gradFeat D fun z => χ z * (χ z * f n z)⟫) atTop (𝓝 0) := by
  have h1 : ∀ n, (fun z => χ z * f n z) ∈ zeroSpace V := fun n => hc.mem _ (hf n)
  have h1D : ∀ n, (fun z => χ z * f n z) ∈ zeroSpace D := fun n =>
    ⟨(h1 n).1, (h1 n).2.1, (h1 n).2.2.trans hVD⟩
  have h2 : ∀ n, (fun z => χ z * (χ z * f n z)) ∈ zeroSpace V := fun n => hc.mem _ (h1D n)
  have h2D : ∀ n, (fun z => χ z * (χ z * f n z)) ∈ zeroSpace D := fun n =>
    ⟨(h2 n).1, (h2 n).2.1, (h2 n).2.2.trans hVD⟩
  have h3 : ∀ n, ⟪e, gradFeat D fun z => χ z * (χ z * f n z)⟫ = 0 := fun n => by
    rw [real_inner_comm]
    exact he.2 _ (Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_image_of_mem (gradFeat D) (h2 n))))
  have hC0 : 0 ≤ 2 + C := by linarith [hc.nonneg]
  have h4 : ∀ n, ‖gradFeat D fun z => χ z * (χ z * f n z)‖ ≤ (2 + C) * ‖gradFeat D (f n)‖ := fun n => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_gradFeat_sq_eq_energyC (h2D n), norm_gradFeat_sq_eq_energyC (hf n)]
    calc _ ≤ (2 + C) * energyC (fun z => χ z * f n z) := hc.energy_le hV hVD (h1D n)
      _ ≤ (2 + C) * ((2 + C) * energyC (f n)) :=
        mul_le_mul_of_nonneg_left (hc.energy_le hV hVD (hf n)) hC0
      _ = _ := by ring
  have h5 : Tendsto (fun n => ‖gradFeat D (f n) - e‖ * ((2 + C) * ‖gradFeat D (f n)‖)) atTop
      (𝓝 0) := by
    have a1 : Tendsto (fun n => ‖gradFeat D (f n) - e‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hfe
    have := a1.mul (hfe.norm.const_mul (2 + C))
    rwa [zero_mul] at this
  refine squeeze_zero_norm (fun n => ?_) h5
  have h6 : ⟪gradFeat D (f n), gradFeat D fun z => χ z * (χ z * f n z)⟫ =
      ⟪gradFeat D (f n) - e, gradFeat D fun z => χ z * (χ z * f n z)⟫ := by
    rw [inner_sub_left, h3 n, sub_zero]
  rw [h6]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h4 n) (norm_nonneg _))

/-- **The energy near the gates.** -/
theorem exists_mid : ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (D V : Set ℂ) (l R : ℝ) (M J : ℕ), IsOpen D →
    D ⊆ QuantumZipper.H → IsOpen V → V ⊆ D → 0 < J → (M : ℝ) + J ≤ R →
    (∀ z ∈ D, |Real.log ‖z‖ - l| ≤ R → z ∈ V) → ∀ e ∈ Perp D V, ∀ f : ℕ → ℂ → ℝ,
    (∀ n, f n ∈ zeroSpace D) → Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e) →
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∫⁻ z in mid l M, ENNReal.ofReal (‖fderiv ℝ (f n) z‖ ^ 2) ≤
      ENNReal.ofReal (K₂ * ‖e‖ ^ 2 / J + η) := by
  obtain ⟨L, hL, hs⟩ := exists_stepF
  set c := (2 * L) ^ 2 * Real.pi ^ 2 with hcd
  have hc0 : 0 < c := by positivity
  refine ⟨c * (2 * Real.pi), by positivity, fun D V l R M J hD hDH hV hVD hJ hR hDV e he f hf hfe η
    hη => ?_⟩
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hjR : ∀ j ∈ Finset.Ico M (M + J), (j : ℝ) + 1 ≤ R := fun j hj => by
    have h1 : j + 1 ≤ M + J := (Finset.mem_Ico.1 hj).2
    have h2 : (j : ℝ) + 1 ≤ M + J := by exact_mod_cast h1
    linarith
  -- the sum of the inner products tends to zero
  have h1 : Tendsto (fun n => ∑ j ∈ Finset.Ico M (M + J),
      ⟪gradFeat D (f n), gradFeat D fun z => levF l j z * (levF l j z * f n z)⟫) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.Ico M (M + J)) fun j hj =>
      inner_small (levF_cut hL hs (hjR j hj) hDH hVD hDV) hD hV hVD he hf hfe
    simpa using this
  have hη' : 0 < η * J / (2 * (2 * Real.pi)) := by positivity
  have hη2 : 0 < η * J / (2 * (c * (2 * Real.pi))) := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds hη'), energy_ev hf hfe hη2] with n hn hen
  set g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ (f n) z‖ ^ 2) with hg
  have htot : ∫⁻ z, g z = ENNReal.ofReal (2 * Real.pi * energyC (f n)) := lintegral_energy (hf n)
  have hfin : ∀ S : Set ℂ, ∫⁻ z in S, g z ≠ ⊤ := fun S =>
    ((setLIntegral_le_lintegral _ _).trans_lt (by rw [htot]; exact ENNReal.ofReal_lt_top)).ne
  have hen0 : 0 ≤ energyC (f n) := by
    rw [← norm_gradFeat_sq_eq_energyC (hf n)]
    exact sq_nonneg _
  have hsum : ∑ j ∈ Finset.Ico M (M + J),
      (∫⁻ z in Complex.exp '' box (shell l j) 0 Real.pi, g z).toReal ≤
        2 * Real.pi * energyC (f n) := by
    have hm : ∀ j, MeasurableSet (Complex.exp '' box (shell l j) 0 Real.pi) := fun j =>
      (gated_exp.conf (isOpen_box (isOpen_shell l j) _ _)
        (box_mono (subset_univ _) _ _)).isOpen_target.measurableSet
    rw [← ENNReal.toReal_sum fun j _ => hfin _, ← lintegral_biUnion_finset ?_ fun j _ => hm j]
    · refine (ENNReal.toReal_mono (by rw [htot]; exact ENNReal.ofReal_ne_top)
        (setLIntegral_le_lintegral _ _)).trans_eq ?_
      rw [htot, ENNReal.toReal_ofReal (by positivity)]
    · intro i _ j _ hij
      refine disjoint_left.2 fun z hi hj => ?_
      exact disjoint_left.1 (shell_disj l hij) (mem_exp_image.1 hi).2 (mem_exp_image.1 hj).2
  have h2 : (J : ℝ) * (∫⁻ z in mid l M, g z).toReal ≤ c * (2 * Real.pi * energyC (f n)) +
      2 * Real.pi * ∑ j ∈ Finset.Ico M (M + J),
        ⟪gradFeat D (f n), gradFeat D fun z => levF l j z * (levF l j z * f n z)⟫ := by
    have h3 := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico M (M + J)) =>
      mid_le hL hs hD hDH hVD (hjR j hj) hDV (Finset.mem_Ico.1 hj).1 (hf n)
    rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
    refine h3.trans (add_le_add (mul_le_mul_of_nonneg_left hsum hc0.le) le_rfl)
  rw [← ENNReal.ofReal_toReal (hfin (mid l M))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : c * (2 * Real.pi) * ‖e‖ ^ 2 / J + η =
      (c * (2 * Real.pi * (‖e‖ ^ 2 + η * J / (2 * (c * (2 * Real.pi))))) +
        2 * Real.pi * (η * J / (2 * (2 * Real.pi)))) / J := by
    field_simp
    ring
  rw [h5, le_div_iff₀ hJ0, mul_comm]
  refine h2.trans (add_le_add ?_ ?_)
  · gcongr
  · gcongr

end IGBlueprint.Lib.N11_1FinCov
