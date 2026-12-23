import IGBlueprint.Lib.N25_6FinRay

/-!
# Node 47.4, the last cell: convergence of the means

`mean_poisson`: the mean of step data is the Poisson integral. `mean_conv`: if bounded step data converge off a countable set, the means converge, also at
moving points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real
open InteractingSLE (poissonKernelH poissonIntegralH)

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

/-- The data off the changes. -/
def cln (b : Steps) (x : ℝ) : ℝ := by
  classical exact if x ∈ b.changes then 0 else b.value x

theorem cln_off {b : Steps} {x : ℝ} (h : x ∉ b.changes) : cln b x = b.value x := ite_eq_right h
theorem cln_on {b : Steps} {x : ℝ} (h : x ∈ b.changes) : cln b x = 0 := ite_eq_left h

theorem cln_meas {b : Steps} (hb : b.valid) : Measurable (cln b) := by
  classical
  have h1 : ContinuousOn b.value ((b.changes : Set ℝ)ᶜ) := fun x hx =>
    ((show ContinuousAt b.value x from (tendsto_const_nhds (x := b.value x)).congr' ((hb x hx).mono fun y hy => hy.symm))).continuousWithinAt
  have h2 := ContinuousOn.measurable_piecewise (f := fun _ : ℝ => (0 : ℝ)) (g := b.value) (s := (b.changes : Set ℝ)) continuousOn_const h1
    b.changes.finite_toSet.measurableSet
  convert h2 using 1
  funext x
  by_cases h : x ∈ b.changes
  · rw [cln_on h, Set.piecewise_eq_of_mem _ _ _ (Finset.mem_coe.2 h)]
  · rw [cln_off h, Set.piecewise_eq_of_notMem _ _ _ (fun hh => h (Finset.mem_coe.1 hh))]

theorem cln_bound {b : Steps} (hb : b.valid) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |cln b x| ≤ M := by
  obtain ⟨-, ⟨C, hC⟩, hl⟩ := N25_6Fin.mean_spec hb
  refine ⟨|C|, abs_nonneg _, fun x => ?_⟩
  by_cases h : x ∈ b.changes
  · rw [cln_on h, abs_zero]; exact abs_nonneg _
  · rw [cln_off h]
    have hne : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [show closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
      show (0 : ℝ) ≤ (x : ℂ).im; simp)
    refine le_of_tendsto (hl x (fun hh => h (Finset.mem_coe.1 hh))).abs ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hC z hz).trans (le_abs_self C)

/-- **The mean is the Poisson integral of the data.** -/
theorem mean_poisson {b : Steps} (hb : b.valid) {z : ℂ} (hz : z ∈ QuantumZipper.H) : b.mean z = ∫ x, poissonKernelH z x * cln b x := by
  obtain ⟨M, hM0, hM⟩ := cln_bound hb
  have hL : MemLp (cln b) ∞ (volume : Measure ℝ) := memLp_top_of_bound (cln_meas hb).aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hM x)
  have h1 : InteractingSLE.IsBoundedHarmonicExtension b.value (b.changes : Set ℝ) (poissonIntegralH hL.toLp) := by
    refine ⟨InteractingSLE.harmonicOnNhd_poissonIntegralH _, ⟨_, fun z hz => InteractingSLE.abs_poissonIntegralH_le _ hz⟩, fun x hx => ?_⟩
    have hx' : x ∉ b.changes := fun hh => hx (Finset.mem_coe.2 hh)
    have h2 : cln b =ᶠ[𝓝 x] fun _ => cln b x := by
      filter_upwards [hb x hx, b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy hy'
      rw [cln_off hx', cln_off fun hh => hy' (Finset.mem_coe.2 hh)]; exact hy
    have h3 := InteractingSLE.tendsto_poissonIntegralH hL.coeFn_toLp (x := x) (continuousAt_const.congr h2.symm)
    rwa [cln_off hx'] at h3
  have h2 := InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension b.changes.finite_toSet (N25_6Fin.mean_spec hb) h1 hz
  rw [← h2]
  unfold poissonIntegralH
  refine integral_congr_ae ?_
  filter_upwards [hL.coeFn_toLp] with x hx
  rw [hx]

theorem kernel_dom {z w : ℂ} (hz : z ∈ QuantumZipper.H) (hw : ‖w - z‖ ≤ z.im / 2) (x : ℝ) :
    w ∈ QuantumZipper.H ∧ |poissonKernelH w x| ≤ 8 * poissonKernelH z x := by
  have hy : 0 < z.im := hz
  have h1 : |w.im - z.im| ≤ z.im / 2 := by
    have := (Complex.abs_im_le_norm (w - z)).trans hw
    rwa [Complex.sub_im] at this
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hwy : 0 < w.im := by linarith
  have h4 : z.im ≤ ‖z - x‖ := by
    have := (le_abs_self _).trans (Complex.abs_im_le_norm (z - x))
    simpa using this
  have h5 : ‖z - x‖ / 2 ≤ ‖w - x‖ := by
    have := norm_sub_le_norm_add (z - x) (z - w)
    have h6 : ‖z - x‖ ≤ ‖w - x‖ + ‖z - w‖ := by
      have := norm_add_le (w - x) (z - w); rwa [show w - x + (z - w) = z - x by ring] at this
    rw [norm_sub_rev z w] at h6
    linarith
  refine ⟨hwy, ?_⟩
  have hp := Real.pi_pos
  have h6 : 0 < ‖z - x‖ := by linarith
  have h7 : 0 < ‖w - x‖ := by linarith
  unfold poissonKernelH
  rw [abs_of_nonneg (by positivity), mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h8 : ‖z - x‖ ^ 2 ≤ 4 * ‖w - x‖ ^ 2 := by nlinarith
  have h9 : w.im ≤ 2 * z.im := by linarith
  calc w.im * (π * ‖z - x‖ ^ 2) ≤ (2 * z.im) * (π * (4 * ‖w - x‖ ^ 2)) := by gcongr
    _ = 8 * z.im * (π * ‖w - x‖ ^ 2) := by ring

/-- **Convergence of the means at moving points.** -/
theorem mean_conv {b : Steps} {c : ℕ → Steps} (hb : b.valid) (hc : ∀ n, (c n).valid) {M : ℝ} (hM : ∀ n x, |cln (c n) x| ≤ M) {S : Set ℝ} (hS : S.Countable)
    (hl : ∀ x ∉ S, ∀ᶠ n in atTop, x ∉ (c n).changes → (c n).value x = b.value x) {w : ℕ → ℂ} {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (hw : Tendsto w atTop (𝓝 z)) : Tendsto (fun n => (c n).mean (w n)) atTop (𝓝 (b.mean z)) := by
  have hy : 0 < z.im := hz
  have hev : ∀ᶠ n in atTop, ‖w n - z‖ ≤ z.im / 2 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hw).eventually (gt_mem_nhds (show 0 < z.im / 2 by linarith))
    exact this.mono fun n h => h.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have h1 : Tendsto (fun n => ∫ x, poissonKernelH (w n) x * cln (c n) x) atTop (𝓝 (∫ x, poissonKernelH z x * cln b x)) := by
    have hmk : ∀ v : ℂ, Measurable fun x => poissonKernelH v x := fun v =>
      measurable_const.div (((measurable_const.sub Complex.measurable_ofReal).norm.pow_const 2).const_mul π)
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 8 * poissonKernelH z x * M) (Eventually.of_forall fun n => ?_) ?_
      (((InteractingSLE.integrable_poissonKernelH hz).const_mul 8).mul_const M) ?_
    · exact ((hmk _).mul (cln_meas (hc n))).aestronglyMeasurable
    · filter_upwards [hev] with n hn
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h2 := (kernel_dom hz hn x).2
      exact mul_le_mul h2 (hM n x) (abs_nonneg _) ((abs_nonneg _).trans h2)
    · have hN : (S ∪ (b.changes : Set ℝ) ∪ ⋃ n, ((c n).changes : Set ℝ)).Countable :=
        (hS.union b.changes.countable_toSet).union (countable_iUnion fun n => (c n).changes.countable_toSet)
      filter_upwards [compl_mem_ae_iff.2 (hN.measure_zero volume)] with x hx
      simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hx
      refine Tendsto.mul ?_ ?_
      · have hne : ‖z - x‖ ^ 2 ≠ 0 := by
          have h4 : z.im ≤ ‖z - x‖ := by
            have := (le_abs_self _).trans (Complex.abs_im_le_norm (z - x))
            simpa using this
          have : 0 < ‖z - x‖ := by linarith
          positivity
        unfold poissonKernelH
        exact ((Complex.continuous_im.tendsto z).comp hw).div ((((hw.sub_const (x : ℂ)).norm.pow 2).const_mul π)) (mul_ne_zero Real.pi_ne_zero hne)
      · refine (tendsto_const_nhds (x := cln b x)).congr' ?_
        filter_upwards [hl x hx.1.1] with n hn
        have h3 : x ∉ (c n).changes := fun hh => hx.2 n (Finset.mem_coe.2 hh)
        rw [cln_off h3, cln_off (fun hh => hx.1.2 (Finset.mem_coe.2 hh)), hn h3]
  rw [mean_poisson hb hz]
  refine h1.congr' ?_
  filter_upwards [hev] with n hn
  exact (mean_poisson (hc n) (kernel_dom hz hn 0).1).symm

/-- The mean is bounded by the bound of the data. -/
theorem mean_le {b : Steps} (hb : b.valid) {M : ℝ} (hM : ∀ x, |cln b x| ≤ M) {z : ℂ} (hz : z ∈ QuantumZipper.H) : |b.mean z| ≤ M := by
  rw [mean_poisson hb hz]
  have h1 : ‖∫ x, poissonKernelH z x * cln b x‖ ≤ ∫ x, poissonKernelH z x * M := by
    refine norm_integral_le_of_norm_le ((InteractingSLE.integrable_poissonKernelH hz).mul_const M) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (InteractingSLE.poissonKernelH_pos hz x).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM x) (InteractingSLE.poissonKernelH_pos hz x).le
  rw [integral_mul_const, InteractingSLE.integral_poissonKernelH hz, one_mul, Real.norm_eq_abs] at h1
  exact h1

end IGBlueprint.Lib.N47_4Fin
