import IGBlueprint.Lib.N24_4Split

/-! The inside contribution is proportional to the fixed disk radius.
The outside contribution is controlled by the gradient approximation error. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open N4_5P Real Metric

theorem split_bound {U : Set ℂ} {R b : ℝ} (hR : 0 < R) (hb : 0 < b)
    (hz : ∀ r ∈ Ioc 0 (max R b), ∃ z, ‖z‖ = r ∧ z ∉ U)
    {f g : ℂ → ℝ} (hf : f ∈ zeroSpace U) (hg : g ∈ zeroSpace univ)
    (hg' : ∀ z, R ≤ ‖z‖ → g z = 0)
    {w : ℂ → ℝ} (hw : MemLp w 2 volume) (hs : Function.support w ⊆ closedBall 0 b) :
    |∫ z, f z * w z| ≤
      (Real.sqrt (4 * π ^ 2 * (2 * π)) * (R * Real.sqrt (∫ z, w z ^ 2))) * ‖gradFeat univ f‖ +
      (Real.sqrt (4 * π ^ 2 * (2 * π)) * (b * Real.sqrt (∫ z, w z ^ 2))) *
        ‖gradFeat univ f - gradFeat univ g‖ := by
  have hf' : f ∈ zeroSpace univ := ⟨hf.1,hf.2.1,subset_univ _⟩
  have hzero (r) (h : r ∈ Ioc 0 (max R b)) : ∃ z, ‖z‖ = r ∧ f z = 0 := by
    obtain ⟨z,he,hn⟩ := hz r h
    exact ⟨z,he,not_not.mp fun h' => hn (hf.2.2 (subset_tsupport f h'))⟩
  have hi := (compact_mem hf.1.continuous hf.2.1).integrable_mul hw
  rw [split_local hs hg' hi]
  refine (abs_add_le _ _).trans (add_le_add (local_pair_bound hR hf' ?_ hw) ?_)
  · refine (setIntegral_mono_set (s := ball (0 : ℂ) R) (t := closedBall (0 : ℂ) R) (compact_mem hf.1.continuous hf.2.1).integrable_sq.integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ =>
        fun h => ball_subset_closedBall h)).trans ?_
    exact center_sq hf' fun r hr => hzero r ⟨hr.1,hr.2.trans (le_max_left _ _)⟩
  let V := ground_space univ
  have hn := V.smul_mem (-1) g hg
  have hsub : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul,sub_eq_add_neg]
  have hfg : f - g ∈ zeroSpace univ := hsub.symm ▸ V.add_mem f hf' _ hn
  have he : gradFeat univ (f-g) = gradFeat univ f - gradFeat univ g := by
    rw [hsub,gradFeat_add V hf' hn,gradFeat_smul V (-1) hg,neg_one_smul,sub_eq_add_neg]
  rw [← he]
  refine local_pair_bound hb hfg (annulus_sq hR hfg ?_) hw
  intro r hr
  obtain ⟨z,hz₁,hz₂⟩ := hzero r ⟨hR.trans_le hr.1,hr.2.trans (le_max_right _ _)⟩
  exact ⟨z,hz₁,by rw [Pi.sub_apply,hz₂,hg' z (hz₁.symm ▸ hr.1),sub_zero]⟩

end IGBlueprint.Lib.N24_4
