import IGBlueprint.Lib.N37_3Correction

/-! The extra harmonic part of a shifted mean has finite energy off the root
span. Its noncompact term is the imaginary part of a decaying holomorphic function. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Cy

open IGBlueprint QuantumZipper IGBlueprint.Lib.N37_3Gr IGBlueprint.Lib.N37_3Gm
open IGBlueprint.Lib.N37_3A IGBlueprint.Lib.N37_3K0

theorem vanishes_at_inverse (a : Stage) {w : ℂ → ℝ} (hw : HasCompactSupport w) :
    ∃ R > 0, ∀ z ∈ H, R < ‖z‖ → w ((chartS a).2.1 z) = 0 := by
  obtain ⟨S, hS⟩ := hw.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, C, f, hR, -, -, hinv, hdisp, -⟩ :=
    N37_3F.exists_extF (continuous_clean a) (clean_zero a) (lifeT a).2
  refine ⟨max R (S + C), lt_of_lt_of_le hR (le_max_left _ _), fun z hz hlarge => ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hlarge
  have he : (chartS a).2.1 z = f z := (hinv z hz h1).symm
  rw [he]
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h3 := hS h
  rw [mem_closedBall, dist_zero_right] at h3
  have h4 := norm_sub_norm_le z (f z)
  rw [norm_sub_rev] at h4
  linarith [hdisp z h1]

theorem exterior_data (a : Stage) {w : ℂ → ℝ} (hw : N37_3Ed.Cutoff w) :
    ∃ B, LogData (source a w) (fun y => -poleMap a y) B := by
  obtain ⟨B, hB, h⟩ := vanishes_at_inverse a (hasCompactSupport_lapDen hw.2.1)
  obtain ⟨hm, hi⟩ := source_data a hw
  refine ⟨B, hm, hi, (measurable_poleMap a).neg, hB, ?_⟩
  intro y hy
  rw [norm_neg]
  obtain ⟨h1, h2, h3⟩ := source_spec hy
  by_contra! h4
  have he := h _ h1 h4
  rw [h2] at he
  exact h3 he

theorem Correction.decays {a : Stage} {w g : ℂ → ℝ} (hg : Correction a w g)
    (hw : N37_3Ed.Cutoff w) :
    ∃ (Φ : ℂ → ℂ) (R : ℝ), Decay Φ ∧ ∀ z ∈ H, R < ‖z‖ → g z = (Φ z).im := by
  obtain ⟨R, -, hR⟩ := vanishes_at_inverse a hw.2.1
  obtain ⟨B, h⟩ := exterior_data a hw
  let Φ := fun z : ℂ => primitive (source a w) (fun y => -poleMap a y) z⁻¹
  have hΦ : Decay Φ := h.prim_decay
  refine ⟨Φ, max R (2 * B), hΦ, ?_⟩
  have hd : DifferentiableOn ℂ Φ {z | 2 * B < ‖z‖} := by
    intro z hz
    have hz' : 2 * B < ‖z‖ := hz
    have hn := lt_trans (mul_pos two_pos h.hb) hz'
    have hi : ‖z⁻¹‖ * B < 1 / 2 := by
      rw [norm_inv, inv_mul_lt_iff₀ hn]
      linarith
    exact ((h.prim_diff hi).comp z
      (differentiableAt_id.inv (norm_pos_iff.1 hn))).differentiableWithinAt
  have he : EqOn g (fun z => (Φ z).im) (H ∩ {z | max R (2 * B) < ‖z‖}) := by
    refine hg.pointwise (isOpen_H.inter (isOpen_ext _)) inter_subset_left ?_ ?_
    · intro z hz
      change z ∈ H ∧ max R (2*B) < ‖z‖ at hz
      exact (hd.analyticAt ((isOpen_ext (2*B)).mem_nhds (show 2*B < ‖z‖ from (max_lt_iff.1 hz.2).2))).harmonicAt_im
    · intro z hz
      change z ∈ H ∧ max R (2*B) < ‖z‖ at hz
      obtain ⟨h1, h2⟩ := max_lt_iff.1 hz.2
      rw [hR z hz.1 h1, sub_zero]
      exact at_infinity h h2
  exact fun z hz hlarge => he ⟨hz, hlarge⟩

theorem corrected_energy {d : RootData} {v : ℂ → ℝ} (hd : d.valid v)
    {a : Stage} (ha : N37_3Stage.DriveCont a) (h0 : a.W 0 = 0)
    {w g : ℂ → ℝ} (hw : N37_3Ed.Cutoff w) (hg : Correction a w g) :
    awayEnergy (RootData.span a (lifeT a)) (corrected d v a g -
      hvalue (a.active d.k (regular hWin v) (lifeT a))) := by
  obtain ⟨Φ, R, hΦ, he⟩ := decay_mean hd.1.1 d.word ha.1 h0
  obtain ⟨Ψ, S, hΨ, hg'⟩ := hg.decays hw
  have hW : Continuous a.toDrive.realDriver := ha.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, h0]
  have hi : (chartS a).2.1 = fwdMapInv a.toDrive.realDriver (lifeT a) := by
    rw [chartS, N37_3Hc.clean_of ha h0]
    rfl
  refine awayEnergy_of_decay (Metric.isBounded_Icc _ _) (hΦ.add hΨ) (R0 := max R S) ?_
  intro z hz hlarge
  obtain ⟨hR, hS⟩ := max_lt_iff.1 hlarge
  have h1 := he z hz hR
  rw [Pi.sub_apply, hvalue_active a hW hW0 d.k (harmonic_mean d.word d.k) _ hz,
    transMean] at h1
  rw [Pi.sub_apply, corrected, hvalue_active a hW hW0 d.k hd.2.2.2.2.2.2.1 _ hz,
    transMean, Pi.sub_apply, hi, hg' z hz hS, add_im, ← h1]
  ring

end IGBlueprint.Lib.N37_3Cy
