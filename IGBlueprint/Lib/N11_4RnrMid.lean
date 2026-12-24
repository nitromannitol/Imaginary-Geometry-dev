import IGBlueprint.Lib.N11_1FinCen

/-! # Node 11.3, the piece of the band: the energy near the gates

`N11_1FinCov.exists_mid` with a component `W` of the band in place of the whole band. The cutoff of a shell is multiplied by the indicator of
`W`; this is smooth inside the domain, since `W` is open and closed in the band. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE.LocalSets (energyC norm_gradFeat_sq_eq_energyC)
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N11_4Rnr
open IGBlueprint.Lib.N11_1FinCov

/-- `W` is an open part of `D`, closed in the band of radius `R` at the level `l`. -/
structure Clop (D W : Set ℂ) (l R : ℝ) : Prop where
  op : IsOpen W
  sub : W ⊆ D
  cl : ∀ z ∈ D, |Real.log ‖z‖ - l| < R → z ∈ closure W → z ∈ W

/-- The cutoff in the level, on `W` only. -/
def levW (W : Set ℂ) (l : ℝ) (j : ℕ) : ℂ → ℝ := W.indicator (levF l j)

variable {D V W : Set ℂ} {l R : ℝ}

theorem levF_far {j : ℕ} {z : ℂ} (hz : z ∈ QuantumZipper.H) (h : (j : ℝ) + 1 ≤ |Real.log ‖z‖ - l|) {L : ℝ} (hL : 0 < L)
    (hs : ∀ t, |deriv stepF t| ≤ L) : ∀ᶠ v in 𝓝 z, levF l j v = 0 := by
  have hc := lev_hcut hL hs l j
  have h1 : z ∉ Complex.exp '' box (Icc (l - (j + 3 / 4)) (l + (j + 3 / 4))) 0 Real.pi := fun hm => by
    have h2 := (mem_exp_image.1 hm).2
    have h3 : |Real.log ‖z‖ - l| ≤ j + 3 / 4 := abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
    linarith
  filter_upwards [gated_exp.closed_image QuantumZipper.isOpen_H hc.compact hc.sub hz h1] with v hv
  exact cutF_zero hc hv

/-- Near a point of the domain the cutoff is the old one or zero. -/
theorem levW_loc (hW : Clop D W l R) (hDH : D ⊆ QuantumZipper.H) {L : ℝ} (hL : 0 < L) (hs : ∀ t, |deriv stepF t| ≤ L) {j : ℕ}
    (hj : (j : ℝ) + 1 ≤ R) {z : ℂ} (hz : z ∈ D) :
    (z ∈ W ∧ levW W l j =ᶠ[𝓝 z] levF l j) ∨ (z ∉ W ∧ levW W l j =ᶠ[𝓝 z] fun _ => 0) := by
  by_cases h : z ∈ W
  · exact Or.inl ⟨h, (hW.op.mem_nhds h |> fun hn => by
      filter_upwards [hn] with v hv using indicator_of_mem hv _)⟩
  · refine Or.inr ⟨h, ?_⟩
    by_cases hl : |Real.log ‖z‖ - l| < R
    · have h1 : z ∉ closure W := fun hc => h (hW.cl z hz hl hc)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with v hv
      exact indicator_of_notMem (fun hm => hv (subset_closure hm)) _
    · filter_upwards [levF_far (hDH hz) (hj.trans (not_lt.1 hl)) hL hs] with v hv
      by_cases hv' : v ∈ W
      · rw [levW, indicator_of_mem hv', hv]
      · exact indicator_of_notMem hv' _

theorem levW_fderiv (hW : Clop D W l R) (hDH : D ⊆ QuantumZipper.H) {L : ℝ} (hL : 0 < L) (hs : ∀ t, |deriv stepF t| ≤ L) {j : ℕ}
    (hj : (j : ℝ) + 1 ≤ R) {z : ℂ} (hz : z ∈ D) : ‖fderiv ℝ (levW W l j) z‖ ≤ ‖fderiv ℝ (levF l j) z‖ := by
  rcases levW_loc hW hDH hL hs hj hz with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h.fderiv_eq]
  · rw [h.fderiv_eq]; simp

theorem levW_bound (hW : Clop D W l R) (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hVD : V ⊆ D) {L : ℝ} (hL : 0 < L)
    (hs : ∀ t, |deriv stepF t| ≤ L) {j : ℕ} (hj : (j : ℝ) + 1 ≤ R) (f : ℂ → ℝ) :
    ∫⁻ z in V, ENNReal.ofReal (‖fderiv ℝ (levW W l j) z‖ ^ 2 * f z ^ 2) ≤
      ∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ (levF l j) z‖ ^ 2 * f z ^ 2) := by
  refine (lintegral_mono_set hVD).trans (setLIntegral_mono_ae' hD.measurableSet (Eventually.of_forall fun z hz => ?_))
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) (levW_fderiv hW hDH hL hs hj hz) 2

/-- **The cutoff on `W` moves the functions of `D` into `V`.** -/
theorem levW_cut (hW : Clop D W l R) (hWV : W ⊆ V) (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hVD : V ⊆ D) {L : ℝ} (hL : 0 < L)
    (hs : ∀ t, |deriv stepF t| ≤ L) {j : ℕ} (hj : (j : ℝ) + 1 ≤ R) :
    Cut D V (levW W l j) ((2 * L) ^ 2 * (Real.pi ^ 2 * (2 * Real.pi))) := by
  have hc : Cut D D (levF l j) ((2 * L) ^ 2 * (Real.pi ^ 2 * (2 * Real.pi))) :=
    levF_cut (l := l) hL hs hj hDH subset_rfl fun z hz _ => hz
  refine ⟨fun z => ?_, fun z hz => ?_, fun f hf => ?_, fun z hz hzV => ?_, hc.nonneg, fun f hf => ?_⟩
  · by_cases h : z ∈ W
    · rw [levW, indicator_of_mem h]; exact hc.le z
    · rw [levW, indicator_of_notMem h, abs_zero]; exact zero_le_one
  · rcases levW_loc hW hDH hL hs hj hz with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.differentiableAt_iff.2 (hc.diff z hz)
    · exact h.differentiableAt_iff.2 (differentiableAt_const _)
  · have hg := hc.mem f hf
    have hts : tsupport (fun w => levW W l j w * f w) ⊆ tsupport f := by
      refine closure_minimal (fun w hw => ?_) (isClosed_tsupport f)
      by_contra hcon
      refine hw ?_
      simp only
      rw [image_eq_zero_of_notMem_tsupport hcon, mul_zero]
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, hf.2.1.of_isClosed_subset (isClosed_tsupport _) hts, fun w hw => ?_⟩
    · by_cases hz : z ∈ tsupport f
      · rcases levW_loc hW hDH hL hs hj (hf.2.2 hz) with ⟨-, h⟩ | ⟨-, h⟩
        · refine (hg.1.contDiffAt (x := z)).congr_of_eventuallyEq ?_
          filter_upwards [h] with v hv
          rw [hv]
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [h] with v hv
          rw [hv, zero_mul]
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with v hv
        rw [hv, Pi.zero_apply, mul_zero]
    · rcases levW_loc hW hDH hL hs hj (hf.2.2 (hts hw)) with ⟨h, -⟩ | ⟨-, h⟩
      · exact hWV h
      · refine absurd hw (notMem_tsupport_iff_eventuallyEq.2 ?_)
        filter_upwards [h] with v hv
        rw [hv, zero_mul, Pi.zero_apply]
  · rcases levW_loc hW hDH hL hs hj hz with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (hWV h) hzV
    · rw [h.fderiv_eq]; simp
  · exact (levW_bound hW hD hDH hVD hL hs hj f).trans (hc.bound f hf)

theorem midW_le {L : ℝ} (hL : 0 < L) (h : ∀ t, |deriv stepF t| ≤ L) (hW : Clop D W l R) (hWV : W ⊆ V) (hD : IsOpen D)
    (hDH : D ⊆ QuantumZipper.H) (hVD : V ⊆ D) {j : ℕ} (hj : (j : ℝ) + 1 ≤ R) {M : ℕ} (hM : M ≤ j)
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) :
    (∫⁻ z in mid l M, ENNReal.ofReal (‖fderiv ℝ (fun w => levW W l M w * f w) z‖ ^ 2)).toReal ≤
      (2 * L) ^ 2 * Real.pi ^ 2 *
        (∫⁻ z in Complex.exp '' box (shell l j) 0 Real.pi, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)).toReal +
      2 * Real.pi * ⟪gradFeat D f, gradFeat D fun z => levW W l j z * (levW W l j z * f z)⟫ := by
  have hc := levW_cut hW hWV hD hDH hVD hL h hj
  have hE := hc.energy hD hVD hf
  have hbd := levW_bound hW hD hDH hVD hL h hj f
  set χ := levW W l j with hχ
  have hfin : ∀ S : Set ℂ, ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≠ ⊤ := fun S =>
    ((setLIntegral_le_lintegral _ _).trans_lt (by rw [lintegral_energy hf]; exact ENNReal.ofReal_lt_top)).ne
  have hχf : (fun z => χ z * f z) ∈ zeroSpace D := ⟨(hc.mem f hf).1, (hc.mem f hf).2.1, (hc.mem f hf).2.2.trans hVD⟩
  have h1 : ∫⁻ z in mid l M, ENNReal.ofReal (‖fderiv ℝ (fun w => levW W l M w * f w) z‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * energyC fun z => χ z * f z) := by
    rw [← lintegral_energy hχf]
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (mid l M) _)
    refine setLIntegral_congr_fun (isOpen_mid l M).measurableSet fun z hz => ?_
    have h2 : (fun z => χ z * f z) =ᶠ[𝓝 z] fun w => levW W l M w * f w := by
      filter_upwards [(isOpen_mid l M).mem_nhds hz] with v hv
      obtain ⟨hvH, hvl⟩ := mem_exp_image.1 hv
      have hMj : (M : ℝ) ≤ j := by exact_mod_cast hM
      have a1 : |Real.log ‖v‖ - l| ≤ M := abs_le.2 ⟨by linarith [hvl.1], by linarith [hvl.2]⟩
      by_cases hvW : v ∈ W
      · rw [hχ, levW, levW, indicator_of_mem hvW, indicator_of_mem hvW, levF_eq hvH, levF_eq hvH, lev_one a1, lev_one (a1.trans hMj)]
      · rw [hχ, levW, levW, indicator_of_notMem hvW, indicator_of_notMem hvW]
    rw [h2.fderiv_eq]
  have h3 : ∫ z in V, ‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2 ≤ (2 * L) ^ 2 * Real.pi ^ 2 *
        (∫⁻ z in Complex.exp '' box (shell l j) 0 Real.pi, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hc.integrable hf).aestronglyMeasurable]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))
      (hbd.trans (shell_weight hL h hDH subset_rfl hf j))).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h4 : 0 ≤ energyC fun z => χ z * f z := by
    rw [← norm_gradFeat_sq_eq_energyC hχf]
    exact sq_nonneg _
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity), hE, mul_add]
  refine add_le_add ?_ le_rfl
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact h3

/-- **The energy near the gates, on one piece of the band.** -/
theorem exists_midW : ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (D V W : Set ℂ) (l R : ℝ) (M J : ℕ), IsOpen D →
    D ⊆ QuantumZipper.H → IsOpen V → V ⊆ D → 0 < J → (M : ℝ) + J ≤ R → Clop D W l R → W ⊆ V → ∀ e ∈ Perp D V, ∀ f : ℕ → ℂ → ℝ,
    (∀ n, f n ∈ zeroSpace D) → Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e) →
    (∀ n, (fun w => levW W l M w * f n w) ∈ zeroSpace D) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∫⁻ z in mid l M, ENNReal.ofReal (‖fderiv ℝ (fun w => levW W l M w * f n w) z‖ ^ 2) ≤
      ENNReal.ofReal (K₂ * ‖e‖ ^ 2 / J + η) := by
  obtain ⟨L, hL, hs⟩ := exists_stepF
  set c := (2 * L) ^ 2 * Real.pi ^ 2 with hcd
  have hc0 : 0 < c := by positivity
  refine ⟨c * (2 * Real.pi), by positivity, fun D V W l R M J hD hDH hV hVD hJ hR hW hWV e he f hf hfe => ?_⟩
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hjR : ∀ j ∈ Finset.Ico M (M + J), (j : ℝ) + 1 ≤ R := fun j hj => by
    have h1 : j + 1 ≤ M + J := (Finset.mem_Ico.1 hj).2
    have h2 : (j : ℝ) + 1 ≤ M + J := by exact_mod_cast h1
    linarith
  have hcM := levW_cut hW hWV hD hDH hVD hL hs (hjR M (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
  have hmem : ∀ n, (fun w => levW W l M w * f n w) ∈ zeroSpace D := fun n =>
    ⟨(hcM.mem _ (hf n)).1, (hcM.mem _ (hf n)).2.1, (hcM.mem _ (hf n)).2.2.trans hVD⟩
  refine ⟨hmem, fun η hη => ?_⟩
  have h1 : Tendsto (fun n => ∑ j ∈ Finset.Ico M (M + J),
      ⟪gradFeat D (f n), gradFeat D fun z => levW W l j z * (levW W l j z * f n z)⟫) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.Ico M (M + J)) fun j hj =>
      inner_small (levW_cut hW hWV hD hDH hVD hL hs (hjR j hj)) hD hV hVD he hf hfe
    simpa using this
  have hη' : 0 < η * J / (2 * (2 * Real.pi)) := by positivity
  have hη2 : 0 < η * J / (2 * (c * (2 * Real.pi))) := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds hη'), energy_ev hf hfe hη2] with n hn hen
  set g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ (f n) z‖ ^ 2) with hg
  have htot : ∫⁻ z, g z = ENNReal.ofReal (2 * Real.pi * energyC (f n)) := lintegral_energy (hf n)
  have hfin : ∀ S : Set ℂ, ∫⁻ z in S, g z ≠ ⊤ := fun S =>
    ((setLIntegral_le_lintegral _ _).trans_lt (by rw [htot]; exact ENNReal.ofReal_lt_top)).ne
  have hfin' : ∫⁻ z in mid l M, ENNReal.ofReal (‖fderiv ℝ (fun w => levW W l M w * f n w) z‖ ^ 2) ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt (by rw [lintegral_energy (hmem n)]; exact ENNReal.ofReal_lt_top)).ne
  have hen0 : 0 ≤ energyC (f n) := by
    rw [← norm_gradFeat_sq_eq_energyC (hf n)]
    exact sq_nonneg _
  have hsum : ∑ j ∈ Finset.Ico M (M + J),
      (∫⁻ z in Complex.exp '' box (shell l j) 0 Real.pi, g z).toReal ≤ 2 * Real.pi * energyC (f n) := by
    have hm : ∀ j, MeasurableSet (Complex.exp '' box (shell l j) 0 Real.pi) := fun j =>
      (gated_exp.conf (isOpen_box (isOpen_shell l j) _ _) (box_mono (subset_univ _) _ _)).isOpen_target.measurableSet
    rw [← ENNReal.toReal_sum fun j _ => hfin _, ← lintegral_biUnion_finset ?_ fun j _ => hm j]
    · refine (ENNReal.toReal_mono (by rw [htot]; exact ENNReal.ofReal_ne_top) (setLIntegral_le_lintegral _ _)).trans_eq ?_
      rw [htot, ENNReal.toReal_ofReal (by positivity)]
    · intro i _ j _ hij
      refine disjoint_left.2 fun z hi hj => ?_
      exact disjoint_left.1 (shell_disj l hij) (mem_exp_image.1 hi).2 (mem_exp_image.1 hj).2
  have h2 : (J : ℝ) * (∫⁻ z in mid l M, ENNReal.ofReal (‖fderiv ℝ (fun w => levW W l M w * f n w) z‖ ^ 2)).toReal ≤
      c * (2 * Real.pi * energyC (f n)) + 2 * Real.pi * ∑ j ∈ Finset.Ico M (M + J),
        ⟪gradFeat D (f n), gradFeat D fun z => levW W l j z * (levW W l j z * f n z)⟫ := by
    have h3 := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico M (M + J)) =>
      midW_le hL hs hW hWV hD hDH hVD (hjR j hj) (Finset.mem_Ico.1 hj).1 (hf n)
    rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
    exact h3.trans (add_le_add (mul_le_mul_of_nonneg_left hsum hc0.le) le_rfl)
  rw [← ENNReal.ofReal_toReal hfin']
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

end IGBlueprint.Lib.N11_4Rnr
