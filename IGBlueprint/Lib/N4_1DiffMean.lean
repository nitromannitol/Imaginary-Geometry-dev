import IGBlueprint.Lib.N4_1DiffStop
import IGBlueprint.Lib.N4_1PartsDefs
import IGBlueprint.Lib.N37_3Kern0
import InteractingSLE.Spec.Sec7.LocalExtCKernel

/-! # Node 4.1, fact 5: the active mean of a stage as a function of time

* `eqOn_uExt`: the harmonic extension used in `cmT` is the mean of the reworded word;
* `activeMean q w a t z`: the active mean at time `t`, continuous in `t` up to the last time at which
  `z` is not swallowed, the lifetime included (`continuousOn_activeMean`);
* `im_centered_anti`, `exists_im_centered_lt`: the height of a point under the flow decreases, and
  tends to zero at the swallowing time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  IGBlueprint.Lib.N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito
  IGBlueprint.Lib.N4_1Parts

/-! ### The mean of the reworded word -/

theorem isBHE_reword (q : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) :
    IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR
      (fun i => a.toDrive.left w i t - a.W t) (fun j => a.toDrive.right w j t - a.W t))
      (a.reword w t).marks ((a.reword w t).mean q) := by
  set w' := a.reword w t
  have hspec : IsBoundedHarmonicExtension (w'.heights q) w'.marks (w'.mean q) := mean_ext w' q
  have hg : w'.heights q = forceBoundaryData q w.ρL w.ρR
      (fun i => a.toDrive.left w i t - a.W t) (fun j => a.toDrive.right w j t - a.W t) := by
    funext x
    exact InteractingSLE.Restart.RetAux79.forceBoundaryData_eq_of_cast N15_1M.length_left_rw
      N15_1M.length_right_rw (fun i => N15_1M.ρL_rw i) (fun j => N15_1M.ρR_rw j)
      (fun i => N15_1M.xL_rw i) (fun j => N15_1M.xR_rw j) x
  rwa [hg] at hspec

theorem eqOn_uExt {Ω : Type} [MeasurableSpace Ω] (q : ℝ) (w : Word) (X : Ω → Stage) (ω : Ω) (t : ℝ≥0) :
    EqOn (uExt q w X ω t) (((X ω).reword w t).mean q) QuantumZipper.H :=
  N37_3K0.eqOn_of_isBHE (N37_3K0.forceJumpSet_finite _ _) (N37_3K0.forceJumpSet_finite _ _) (uExt_spec q w X ω t)
    (isBHE_reword q w (X ω) t)

theorem mean_reword_eq (q : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    (a.reword w t).mean q z = Real.pi / Real.sqrt q * (-1 + 2 * (1 - Complex.arg z / Real.pi)
      - ∑ i, w.ρL i * (1 - (1 - Complex.arg (z - (min 0 (a.toDrive.left w i t - a.W t) : ℝ)) / Real.pi))
      + ∑ i, w.ρR i * (1 - Complex.arg (z - (max 0 (a.toDrive.right w i t - a.W t) : ℝ)) / Real.pi)) := by
  have h := N37_3K0.eqOn_of_isBHE (N37_3K0.forceJumpSet_finite _ _) (N37_3K0.forceJumpSet_finite _ _)
    (isBHE_reword q w a t) (InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt q
      (InteractingSLE.Ito.weightWord w.ρL w.ρR) (fun i => a.toDrive.left w i t - a.W t)
      (fun j => a.toDrive.right w j t - a.W t)) hz
  rw [h]
  show Real.pi / Real.sqrt q * (-1 + 2 * InteractingSLE.Impl.jumpExt 0 z
      - (∑ i, w.ρL i * (1 - InteractingSLE.Impl.jumpExt (min 0 (a.toDrive.left w i t - a.W t)) z))
      + (∑ i, w.ρR i * InteractingSLE.Impl.jumpExt (max 0 (a.toDrive.right w i t - a.W t)) z)) = _
  simp only [InteractingSLE.Impl.jumpExt_eq, Complex.ofReal_zero, sub_zero]

/-! ### Paths of a stage -/

section Path

variable {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))

include hW in
theorem continuous_realDriver : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal

theorem hull_mono {s t : ℝ≥0} (h : s ≤ t) : a.toDrive.hull s ⊆ a.toDrive.hull t := fun _ hz =>
  ⟨hz.1, hz.2.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast h))⟩

include hW in
theorem continuousOn_centered {T : ℝ≥0} {z : ℂ} (hz : z ∈ QuantumZipper.H) (hzT : z ∉ a.toDrive.hull T) :
    ContinuousOn (fun t : ℝ≥0 => a.toDrive.centered t z) (Iic T) :=
  (continuousOn_fwdMap_time' (continuous_realDriver hW) T.coe_nonneg ⟨hz, hzT⟩).comp
    NNReal.continuous_coe.continuousOn fun t ht => ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩

include hW in
theorem im_centered_pos {T : ℝ≥0} {z : ℂ} (hz : z ∈ QuantumZipper.H) (hzT : z ∉ a.toDrive.hull T) :
    0 < (a.toDrive.centered T z).im :=
  im_fwdMap_pos (continuous_realDriver hW) T.coe_nonneg ⟨hz, hzT⟩ ⟨T.coe_nonneg, le_rfl⟩

include hW in
theorem im_centered_anti {s t : ℝ≥0} (hst : s ≤ t) {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (hzT : z ∉ a.toDrive.hull t) : (a.toDrive.centered t z).im ≤ (a.toDrive.centered s z).im :=
  antitoneOn_im_fwdMap_of_continuousOn t.coe_nonneg (continuous_realDriver hW).continuousOn hz
    (exists_isForwardSol_of_mem t.coe_nonneg ⟨hz, hzT⟩)
    ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hst⟩ ⟨t.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.2 hst)

include hW in
theorem centered_zero (h0 : a.W 0 = 0) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    a.toDrive.centered 0 z = z := by
  have h : z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver ((0 : ℝ≥0) : ℝ) := by
    refine ⟨hz, fun h => ?_⟩
    have h1 := swallowTime_pos (continuous_realDriver hW) hz
    have h2 := h.2
    rw [NNReal.coe_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h2
    exact h1.ne' h2
  have := fwdMap_eq_sub_add_integral (continuous_realDriver hW) (NNReal.coe_nonneg 0) h
    ⟨le_rfl, NNReal.coe_nonneg 0⟩
  rw [Drive.centered, NNReal.coe_zero, this, intervalIntegral.integral_same]
  simp [Drive.realDriver, h0]

include hW in
/-- **The height tends to zero at the swallowing time.** -/
theorem exists_im_centered_lt {T : ℝ≥0} {z : ℂ} (hz : z ∈ QuantumZipper.H) (hzT : z ∈ a.toDrive.hull T)
    {c : ℝ} (hc : 0 < c) :
    ∃ t < T, z ∉ a.toDrive.hull t ∧ (a.toDrive.centered t z).im < c := by
  have hfin : swallowTime a.toDrive.realDriver z ≠ ⊤ :=
    (lt_of_le_of_lt hzT.2 ENNReal.ofReal_lt_top).ne
  obtain ⟨t, ht0, htσ, htc⟩ := FwdClock.exists_im_fwdMap_lt_of_swallowTime (continuous_realDriver hW) hz
    (σ := (swallowTime a.toDrive.realDriver z).toReal) (ENNReal.ofReal_toReal hfin).symm hc
  have h1 : ENNReal.ofReal t < swallowTime a.toDrive.realDriver z := by
    rwa [ENNReal.ofReal_lt_iff_lt_toReal ht0 hfin]
  refine ⟨⟨t, ht0⟩, ?_, fun h => absurd h.2 (not_le.2 h1), htc⟩
  have h2 := h1.trans_le hzT.2
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0] at h2
  exact NNReal.coe_lt_coe.1 h2

/-- A point which is not swallowed at `t` is not swallowed a little later. -/
theorem exists_gt_notMem_hull {t T : ℝ≥0} (htT : t < T) {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (hzt : z ∉ a.toDrive.hull t) : ∃ u, t < u ∧ u < T ∧ z ∉ a.toDrive.hull u := by
  have h1 : ENNReal.ofReal t < swallowTime a.toDrive.realDriver z := by
    by_contra h
    exact hzt ⟨hz, not_lt.1 h⟩
  have h2 : (t : ℝ≥0∞) < min (swallowTime a.toDrive.realDriver z) T :=
    lt_min (by rwa [ENNReal.ofReal_coe_nnreal] at h1) (by exact_mod_cast htT)
  obtain ⟨u, hu1, hu2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  refine ⟨u, by exact_mod_cast hu1, by exact_mod_cast hu2.trans_le (min_le_right _ _), fun h => ?_⟩
  have h3 := h.2
  rw [ENNReal.ofReal_coe_nnreal] at h3
  exact absurd h3 (not_le.2 (hu2.trans_le (min_le_left _ _)))

/-- The active mean of a stage at time `t`, in its own coordinate. -/
def activeMean (q : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) (z : ℂ) : ℝ :=
  couplingMean q a.toDrive.realDriver t ((a.reword w t).mean q) z

include hW hV in
/-- **The active mean at a point is continuous in time** as long as the point is not swallowed. -/
theorem continuousOn_activeMean (q : ℝ) (w : Word) {T : ℝ≥0} {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (hzT : z ∉ a.toDrive.hull T) : ContinuousOn (fun t => activeMean q w a t z) (Iic T) := by
  have hc := continuousOn_centered hW hz hzT
  have hpos : ∀ t ∈ Iic T, 0 < (a.toDrive.centered t z).im := fun t ht =>
    im_centered_pos hW hz fun h => hzT (hull_mono ht h)
  have hl : ContinuousOn (fun t : ℝ≥0 => (logDerivFwd a.toDrive.realDriver t z).im) (Iic T) :=
    Complex.continuous_im.comp_continuousOn
      ((continuousOn_logDerivFwd (continuous_realDriver hW) T.coe_nonneg ⟨hz, hzT⟩).comp
        NNReal.continuous_coe.continuousOn fun t ht => ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩)
  have harg : ∀ x : ℝ≥0 → ℝ, Continuous x →
      ContinuousOn (fun t => Complex.arg (a.toDrive.centered t z - (x t : ℝ))) (Iic T) := by
    intro x hx t ht
    refine ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun t => a.toDrive.centered t z - (x t : ℝ)) (Complex.continuousAt_arg (Or.inr ?_))
      ((hc.sub (Complex.continuous_ofReal.comp hx).continuousOn) t ht)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (hpos t ht).ne'
  have harg0 : ContinuousOn (fun t => Complex.arg (a.toDrive.centered t z)) (Iic T) := by
    simpa using harg (fun _ => 0) continuous_const
  have hcont : ContinuousOn (fun t : ℝ≥0 => Real.pi / Real.sqrt q *
      (-1 + 2 * (1 - Complex.arg (a.toDrive.centered t z) / Real.pi)
      - ∑ i, w.ρL i * (1 - (1 - Complex.arg (a.toDrive.centered t z -
          (min 0 (a.toDrive.left w i t - a.W t) : ℝ)) / Real.pi))
      + ∑ i, w.ρR i * (1 - Complex.arg (a.toDrive.centered t z -
          (max 0 (a.toDrive.right w i t - a.W t) : ℝ)) / Real.pi)) -
      chiC q * (logDerivFwd a.toDrive.realDriver t z).im) (Iic T) := by
    refine ContinuousOn.sub (continuousOn_const.mul (ContinuousOn.add (ContinuousOn.sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub (harg0.div_const _))))
      (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_const.sub ((harg _ ?_).div_const _)))))
      (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
        (continuousOn_const.sub ((harg _ ?_).div_const _))))) (continuousOn_const.mul hl)
    · exact continuous_const.min ((hV .left i).sub hW)
    · exact continuous_const.max ((hV .right i).sub hW)
  refine hcont.congr fun t ht => ?_
  have h1 : fwdMap a.toDrive.realDriver t z ∈ QuantumZipper.H := hpos t ht
  simp only [activeMean, couplingMean]
  rw [mean_reword_eq q w a t h1]
  rfl

include hW in
/-- The active mean against a test off the hull is integrable. -/
theorem integrable_activeMean (q : ℝ) (w : Word) {t : ℝ≥0} {φ : HTest}
    (hφ : Disjoint (tsupport φ) (a.toDrive.hull t)) :
    Integrable fun z => activeMean q w a t z * φ z :=
  LocalExt.integrable_couplingMean_mul (w := a.W) (continuous_realDriver hW).continuousOn
    (mean_ext (a.reword w t) q).1 hφ

end Path

end IGBlueprint.Lib.N4_1Diff
