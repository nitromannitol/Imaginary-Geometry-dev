import IGBlueprint.Lib.N20_2Col
import QuantumZipper.Proofs.Zipper.SWCoreB7bFlowBall

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

/-! # Lemma force: existence of the collar flow

On a window `[0, T]` where the force point `cis v` (with `v' = cot((v - w)/2)`) keeps a positive
distance `2 s = 2 sin((v - w)/2)` from the driver `cis w`, the radial field clamped to the box
of half-width `s/4` around the force point is Lipschitz, bounded and continuous in time
(`ColHyp.lipschitz_fc`, `ColHyp.norm_fc_le`, `ColHyp.continuousOn_fc`). Picard–Lindelöf gives a
solution from every start (`ColHyp.exists_sol`). -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib QuantumZipper.SWCore

/-- The hypotheses on the window: the driver is continuous, the force point moves by the radial
flow and keeps off the driver. -/
structure ColHyp (W : Angle) (v : ℝ → ℝ) (T : ℝ) : Prop where
  hT : 0 ≤ T
  hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 T)
  hv : ∀ r ∈ Icc 0 T, HasDerivWithinAt v (-Real.cot ((W r.toNNReal - v r) / 2)) (Icc 0 T) r
  hs : ∀ r ∈ Icc 0 T, 0 < Real.sin ((v r - W r.toNNReal) / 2)

/-- The half-angle sine of the gap. -/
def sg (W : Angle) (v : ℝ → ℝ) (r : ℝ) : ℝ := Real.sin ((v r - W r.toNNReal) / 2)

/-- The clamp to the box of half-width `s/4` around the force point. -/
def clampP (W : Angle) (v : ℝ → ℝ) (r : ℝ) (ζ : ℂ) : ℂ :=
  cis (v r) + b7bfBoxClamp 0 (sg W v r / 4) (ζ - cis (v r))

/-- The clamped field. -/
def fc (W : Angle) (v : ℝ → ℝ) (r : ℝ) (ζ : ℂ) : ℂ := radField W r (clampP W v r ζ)

theorem norm_clampP_sub_le {W : Angle} {v : ℝ → ℝ} {r : ℝ} (hs : 0 ≤ sg W v r) (ζ : ℂ) :
    ‖clampP W v r ζ - cis (v r)‖ ≤ sg W v r / 2 := by
  have := norm_b7bfBoxClamp_sub_center_le (m := 0) (r := sg W v r / 4) (by positivity)
    (ζ - cis (v r))
  simp only [Complex.ofReal_zero, sub_zero] at this
  simp only [clampP, add_sub_cancel_left]
  linarith

theorem clampP_eq {W : Angle} {v : ℝ → ℝ} {r : ℝ} {ζ : ℂ}
    (h : ‖ζ - cis (v r)‖ ≤ sg W v r / 4) : clampP W v r ζ = ζ := by
  unfold clampP
  rw [b7bfBoxClamp_eq (by rw [sub_zero]; exact (Complex.abs_re_le_norm _).trans h)
    ((Complex.abs_im_le_norm _).trans h)]
  ring

theorem norm_clampP_sub_clampP (W : Angle) (v : ℝ → ℝ) (r : ℝ) (ζ₁ ζ₂ : ℂ) :
    ‖clampP W v r ζ₁ - clampP W v r ζ₂‖ ≤ ‖ζ₁ - ζ₂‖ := by
  have := norm_b7bfBoxClamp_sub_le 0 (sg W v r / 4) (ζ₁ - cis (v r)) (ζ₂ - cis (v r))
  simp only [clampP, add_sub_add_left_eq_sub]
  simpa using this

/-- The distance of the driver to the force point. -/
theorem norm_cis_sub_cis {w v : ℝ} (hs : 0 ≤ Real.sin ((v - w) / 2)) :
    ‖cis w - cis v‖ = 2 * Real.sin ((v - w) / 2) := by
  have e : cis w - cis v = cis w * (1 - cis (v - w)) := by
    rw [mul_sub, mul_one, cis_mul_cis]; ring_nf
  rw [e, norm_mul, norm_cis, one_mul, norm_one_sub_cis, abs_of_nonneg hs]

/-- Points near the force point are far from the driver. -/
theorem le_norm_one_sub {w v : ℝ} (hs : 0 ≤ Real.sin ((v - w) / 2)) {ζ : ℂ}
    (hζ : ‖ζ - cis v‖ ≤ Real.sin ((v - w) / 2) / 2) :
    3 / 2 * Real.sin ((v - w) / 2) ≤ ‖1 - ζ * cis (-w)‖ := by
  have e : 1 - ζ * cis (-w) = (cis w - ζ) * cis (-w) := by
    rw [sub_mul, cis_mul_cis, add_neg_cancel]; unfold cis; simp
  rw [e, norm_mul, norm_cis, mul_one]
  have h1 := norm_cis_sub_cis hs
  have h2 := norm_sub_norm_le (cis w - cis v) (ζ - cis v)
  rw [show cis w - cis v - (ζ - cis v) = cis w - ζ by ring, h1] at h2
  linarith

namespace ColHyp

variable {W : Angle} {v : ℝ → ℝ} {T : ℝ} (hC : ColHyp W v T)
include hC

theorem continuousOn_v : ContinuousOn v (Icc 0 T) := fun r hr => (hC.hv r hr).continuousWithinAt

theorem continuousOn_sg : ContinuousOn (sg W v) (Icc 0 T) :=
  Real.continuous_sin.comp_continuousOn ((hC.continuousOn_v.sub hC.hW).div_const 2)

/-- The minimal clearance. -/
theorem exists_min : ∃ m > 0, ∀ r ∈ Icc 0 T, m ≤ sg W v r := by
  obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMinOn
    ⟨0, le_rfl, hC.hT⟩ hC.continuousOn_sg
  exact ⟨sg W v r₀, hC.hs r₀ hr₀, fun r hr => hmin hr⟩

theorem far {m : ℝ} (hm : ∀ r ∈ Icc 0 T, m ≤ sg W v r) {r : ℝ} (hr : r ∈ Icc 0 T) (ζ : ℂ) :
    3 / 2 * m ≤ ‖1 - clampP W v r ζ * cis (-W r.toNNReal)‖ := by
  have hs := (hC.hs r hr).le
  have := le_norm_one_sub hs (norm_clampP_sub_le hs ζ)
  have := hm r hr
  unfold sg at *
  linarith

theorem lipschitz_fc {m : ℝ} (hm0 : 0 < m) (hm : ∀ r ∈ Icc 0 T, m ≤ sg W v r) {r : ℝ}
    (hr : r ∈ Icc 0 T) :
    LipschitzWith (Real.toNNReal (1 + 2 / ((3 / 2 * m) * (3 / 2 * m)))) (fc W v r) := by
  have hL := radQ_field_lipschitz_far (cis (-W r.toNNReal)) (by positivity : 0 < 3 / 2 * m)
  refine LipschitzWith.of_dist_le_mul fun ζ₁ ζ₂ => ?_
  have h1 := hL.dist_le_mul _ (hC.far hm hr ζ₁) _ (hC.far hm hr ζ₂)
  refine h1.trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (norm_clampP_sub_clampP W v r ζ₁ ζ₂) (NNReal.coe_nonneg _)

theorem norm_fc_le {m : ℝ} (hm0 : 0 < m) (hm : ∀ r ∈ Icc 0 T, m ≤ sg W v r) {r : ℝ}
    (hr : r ∈ Icc 0 T) (ζ : ℂ) : ‖fc W v r ζ‖ ≤ 4 / m := by
  have hs := (hC.hs r hr).le
  have hfar := hC.far hm hr ζ
  set ζ' := clampP W v r ζ with hζ'
  have hζ'n : ‖ζ'‖ ≤ 3 / 2 := by
    have h1 := norm_clampP_sub_le hs ζ
    have h2 : sg W v r ≤ 1 := Real.sin_le_one _
    have := norm_le_norm_add_norm_sub' ζ' (cis (v r))
    rw [norm_cis] at this
    linarith
  have hne : (1 : ℂ) - ζ' * cis (-W r.toNNReal) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hfar; linarith
  unfold fc radField radQ
  rw [← hζ', norm_mul, norm_div]
  have hnum : ‖1 + ζ' * cis (-W r.toNNReal)‖ ≤ 5 / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_cis, mul_one]; linarith
  calc ‖ζ'‖ * (‖1 + ζ' * cis (-W r.toNNReal)‖ / ‖1 - ζ' * cis (-W r.toNNReal)‖)
      ≤ 3 / 2 * (5 / 2 / (3 / 2 * m)) := by
        gcongr
    _ ≤ 4 / m := by
        rw [div_mul_eq_div_div, mul_div_assoc']
        rw [div_le_div_iff₀ (by positivity) hm0]
        nlinarith

theorem continuousOn_fc {m : ℝ} (hm0 : 0 < m) (hm : ∀ r ∈ Icc 0 T, m ≤ sg W v r) (ζ : ℂ) :
    ContinuousOn (fun r => fc W v r ζ) (Icc 0 T) := by
  have hcv : ContinuousOn (fun r => cis (v r)) (Icc 0 T) := by
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hC.continuousOn_v).mul continuousOn_const)
  have hR : ContinuousOn (fun r => sg W v r / 4) (Icc 0 T) := hC.continuousOn_sg.div_const 4
  have hy : ContinuousOn (fun r => ζ - cis (v r)) (Icc 0 T) := continuousOn_const.sub hcv
  have hP : ContinuousOn (fun r => clampP W v r ζ) (Icc 0 T) := by
    unfold clampP b7bfBoxClamp b7bfClampR
    refine hcv.add (ContinuousOn.add ?_ ?_)
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact ContinuousOn.inf (ContinuousOn.sup (Complex.continuous_re.comp_continuousOn hy)
        (continuousOn_const.sub hR)) (continuousOn_const.add hR)
    · refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const
      exact ContinuousOn.inf (ContinuousOn.sup (Complex.continuous_im.comp_continuousOn hy)
        hR.neg) hR
  have hc : ContinuousOn (fun r => cis (-W r.toNNReal)) (Icc 0 T) := by
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hC.hW.neg).mul continuousOn_const)
  unfold fc radField
  refine hP.mul (radQ_comp_continuousOn hP hc fun r hr h1 => ?_)
  have := hC.far hm hr ζ
  rw [h1, sub_self, norm_zero] at this
  linarith

/-- **Existence of the clamped flow.** -/
theorem exists_sol (z : ℂ) : ∃ α : ℝ → ℂ, α 0 = z ∧
    ∀ r ∈ Icc 0 T, HasDerivWithinAt α (fc W v r (α r)) (Icc 0 T) r := by
  obtain ⟨m, hm0, hm⟩ := hC.exists_min
  set L : ℝ≥0 := ⟨4 / m, by positivity⟩
  have hpl : IsPicardLindelof (fc W v) (⟨0, ⟨le_rfl, hC.hT⟩⟩ : Icc (0 : ℝ) T) z
      ⟨4 / m * T, mul_nonneg (by positivity) hC.hT⟩ 0 L
      (Real.toNNReal (1 + 2 / ((3 / 2 * m) * (3 / 2 * m)))) := by
    refine ⟨fun r hr => (hC.lipschitz_fc hm0 hm hr).lipschitzOnWith,
      fun ζ _ => hC.continuousOn_fc hm0 hm ζ, fun r hr ζ _ => hC.norm_fc_le hm0 hm hr ζ, ?_⟩
    show 4 / m * max (T - 0) (0 - 0) ≤ 4 / m * T - 0
    rw [sub_zero, sub_zero, max_eq_left hC.hT, sub_zero]
  obtain ⟨α, hα0, -, hαd⟩ := pl_exists_mem hpl (mem_closedBall_self le_rfl)
  exact ⟨α, hα0, hαd⟩

end ColHyp

end IGBlueprint.Lib.N20_2
