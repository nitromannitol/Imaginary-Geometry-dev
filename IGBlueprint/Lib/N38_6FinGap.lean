import IGBlueprint.Lib.N38_6FinMeas
import IGBlueprint.Lib.N73_1FinKer
import IGBlueprint.Lib.N20_1R
import IGBlueprint.Lib.N28_1FinColPos
import IGBlueprint.Lib.N28_1FinGood
import IGBlueprint.Lib.N23_1FinGen

/-!
# Node 38.6: the disk statement for almost every initial gap

Given the past, the reciprocal path at the cut `0` of the stationary ray is the radial process from the gap at `0`. The law
of this gap has a positive density on `(0, 2π)`, and the start angle does not matter (`turn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N73_1Fin (fut measurable_fut fut_prob fut_radial wp_given stP measurable_stP st word stP_past)

variable {q ρ μ : ℝ} {m : ℕ}

/-! ### Turning the disk -/

theorem cis_mul (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem vis_turn {W : Angle} {c : ℝ} (hA : AllGen W) (hA' : AllGen fun t => c + W t) {k : ℕ} {z : ℂ}
    (h : Vis (fun t => c + W t) k (cis c * z)) : Vis W k z := by
  obtain ⟨t, htm, ht⟩ := h
  refine ⟨t, htm, fun i => ?_⟩
  have h1 := ht i
  rw [IGBlueprint.Lib.N20_1.radialTip_rotate hA.cont (hA.gen0 _) c (hA'.gen0 _)] at h1
  exact mul_left_cancel₀ (norm_pos_iff.1 (by rw [norm_cis]; exact one_pos)) h1

theorem turn_mul {W : Angle} {c : ℝ} (hA : AllGen W) (hA' : AllGen fun t => c + W t) (h : Mul W m) :
    Mul (fun t => c + W t) m := by
  have hc : cis c ≠ 0 := norm_pos_iff.1 (by rw [norm_cis]; exact one_pos)
  have hsplit : ∀ z : ℂ, z = cis c * ((cis c)⁻¹ * z) := fun z => by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hn : ∀ z : ℂ, ‖(cis c)⁻¹ * z‖ = ‖z‖ := fun z => by rw [norm_mul, norm_inv, norm_cis, inv_one, one_mul]
  refine ⟨fun z hz hz0 hv => ?_, ?_, fun z hz hz0 hv => ?_⟩
  · rw [hsplit z] at hv
    refine h.upper _ ?_ (mul_ne_zero (inv_ne_zero hc) hz0) (vis_turn hA hA' hv)
    rw [D, mem_ball_zero_iff, hn]
    exact mem_ball_zero_iff.1 hz
  · obtain ⟨z, hz, hz0, t, htm, ht⟩ := h.reach
    refine ⟨cis c * z, ?_, mul_ne_zero hc hz0, t, htm, fun i => ?_⟩
    · rw [D, mem_ball_zero_iff, norm_mul, norm_cis, one_mul]
      exact mem_ball_zero_iff.1 hz
    · rw [IGBlueprint.Lib.N20_1.radialTip_rotate hA.cont (hA.gen0 _) c (hA'.gen0 _), ht i]
  · rw [hsplit z] at hv
    refine h.rim _ ?_ (fun he => hz0 ?_) (vis_turn hA hA' hv)
    · rw [circle, mem_sphere_zero_iff_norm, hn]
      exact mem_sphere_zero_iff_norm.1 hz
    · show z = cis (c + W 0)
      rw [cis_mul, ← he, ← hsplit]

theorem turn_iff {W : Angle} {c : ℝ} (hA : AllGen W) (hA' : AllGen fun t => c + W t) :
    Mul (fun t => c + W t) m ↔ Mul W m := by
  refine ⟨fun h => ?_, turn_mul hA hA'⟩
  have e : (fun t => -c + (c + W t)) = W := funext fun t => by ring
  have := turn_mul (c := -c) hA' (by rwa [e]) h
  rwa [e] at this

/-- **The start angle does not matter.** -/
theorem turn {S : Set Angle} (hS : MeasurableSet S) (hSm : ∀ W, AllGen W → (W ∈ S ↔ Mul W m)) (hq : 0 < q) (hρ : -2 < ρ)
    {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) (w : ℝ) :
    OneRadial q ρ μ 0 x {r | r.W ∉ S} = 0 ↔ OneRadial q ρ μ w x {r | r.W ∉ S} = 0 := by
  have hm : MeasurableSet {r : Radial | r.W ∈ S} := N20_1R.measurable_W hS
  have hA : ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, AllGen r.W := fun w => N23_1Fin.ae_allGen hq hρ hx
  have hr : ∀ r s : Radial, AllGen r.W → AllGen s.W → s.W = (fun t => w + r.W t) → (s.W ∈ S ↔ r.W ∈ S) := by
    intro r s h1 h2 h3
    rw [hSm _ h1, hSm _ h2, h3]
    exact turn_iff h1 (h3 ▸ h2)
  constructor
  · intro h
    have := N20_1G.prob (q := q) (μ := μ) (w := w) hρ hx
    have := N20_1G.prob (q := q) (μ := μ) (w := 0) hρ hx
    have h1 := N28_1Fin.measure_le_of_turn (w := w) hρ hx (G := fun r => AllGen r.W) hA hm hm
      fun r s h1 h2 h3 _ h4 => (hr r s h1 h2 h3).2 h4
    rw [(prob_compl_eq_zero_iff hm).1 h] at h1
    exact (prob_compl_eq_zero_iff hm).2 (le_antisymm prob_le_one h1)
  · intro h
    refine le_antisymm (le_trans ?_ h.le) bot_le
    exact N28_1Fin.measure_le_of_turn (w := w) hρ hx (G := fun r => AllGen r.W) hA hm.compl hm.compl
      fun r s h1 h2 h3 _ h4 h5 => h4 ((hr r s h1 h2 h3).1 h5)

/-! ### The gap at the cut -/

/-- The kernel of the future in terms of the gap. -/
theorem fut_zero_iff {S : Set Angle} (hS : MeasurableSet S) (hSm : ∀ W, AllGen W → (W ∈ S ↔ Mul W m)) (hq : 0 < q)
    (hρ : -2 < ρ) (z : ℂ × ℝ) (hz : z.2 ∈ Icc 0 (2 * π)) :
    fut q ρ μ z {r | r.W ∉ S} = 0 ↔ OneRadial q ρ (-μ) 0 (2 * π - z.2) {r | r.W ∉ S} = 0 := by
  have hpi := Real.pi_pos
  have hx : -z.1.arg - z.2 + 2 * π - -z.1.arg ∈ Icc 0 (2 * π) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hx' : 2 * π - z.2 ∈ Icc 0 (2 * π) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have h1 := congrArg (fun Q : Measure Angle => Q Sᶜ) (N20_1R.REC q ρ (-μ) (-z.1.arg) (-z.1.arg - z.2) hρ hx)
  simp only [Measure.map_apply N20_1R.measurable_W hS.compl] at h1
  rw [show -z.1.arg - z.2 + 2 * π - -z.1.arg = 2 * π - z.2 by ring] at h1
  rw [fut_radial hq hρ hz, turn hS hSm hq hρ hx' (-z.1.arg)]
  show radial q (-μ) (word ρ z) (Radial.W ⁻¹' Sᶜ) = 0 ↔ OneRadial q ρ (-μ) (-z.1.arg) (2 * π - z.2) (Radial.W ⁻¹' Sᶜ) = 0
  rw [← h1]
  rfl

theorem restrict_ac_gapLaw (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : volume.restrict (Ioo 0 (2 * π)) ≪ gapLaw q ρ μ := by
  have hD : Measurable fun x => ENNReal.ofReal (gapDensity q ρ μ x) :=
    (N20_0.continuous_gapDensity hq hρ).measurable.ennreal_ofReal
  have h2 : volume.restrict (Ioo 0 (2 * π)) ≪ weight (volume.restrict (Ioo 0 (2 * π))) (gapDensity q ρ μ) := by
    refine withDensity_absolutelyContinuous' hD.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (ENNReal.ofReal_pos.2 (N20_0.gapDensity_pos q ρ μ hx)).ne'
  refine h2.trans (Measure.absolutelyContinuous_smul fun h0 => ?_)
  have hp := (N20_0.gapLaw_probability (μ := μ) hq hρ).1.measure_univ
  unfold gapLaw normalize at hp
  rw [Measure.smul_apply, h0, zero_smul] at hp
  exact zero_ne_one hp

/-- **`GapStep` holds.** -/
theorem gapStep : GapStep := by
  intro q ρ μ m hq hρ h
  have hpi := Real.pi_pos
  obtain ⟨S, hS, hSm⟩ := exists_mul_set m
  have hP := N73_1Fin.wp_law μ hq hρ
  have := hP.1
  have hBm : MeasurableSet {r : Radial | r.W ∉ S} := N20_1R.measurable_W hS.compl
  have hgen : ∀ᵐ a ∂wpLaw q ρ μ, a.generated := hP.2.1.mono fun _ h => h.1
  -- the kernel vanishes at almost every state
  have hG := wp_given (μ := μ) hq hρ 0
  have h1 := hG.2.2.2.2 univ _ MeasurableSet.univ hBm
  have h2 : wpLaw q ρ μ {a | a.past 0 ∈ univ ∧ a.inward 0 ∈ {r : Radial | r.W ∉ S}} = 0 := by
    refine measure_mono_null (t := {a | ¬ (a.inward 0).W ∈ S}) (fun a ha => ha.2) (ae_iff.1 ?_)
    filter_upwards [h, hgen] with a ha hg
    exact (hSm _ (N28_1Fin.inward_allGen hg 0)).2 ha
  rw [h2, preimage_univ, Measure.restrict_univ] at h1
  have hst0 : Measurable fun a : PlaneRay => st 0 a := N73_1Fin.measurable_st 0
  have hkm : Measurable fun z : ℂ × ℝ => fut q ρ μ z {r | r.W ∉ S} :=
    (Measure.measurable_coe hBm).comp (measurable_fut hq hρ)
  have h3 : ∀ᵐ a ∂wpLaw q ρ μ, fut q ρ μ (st 0 a) {r | r.W ∉ S} = 0 := by
    have h4 : ∫⁻ a, fut q ρ μ (st 0 a) {r | r.W ∉ S} ∂wpLaw q ρ μ = 0 := by
      rw [h1]
      refine lintegral_congr fun a => ?_
      show _ = fut q ρ μ (stP 0 (a.past 0)) _
      rw [stP_past a le_rfl]
    exact (lintegral_eq_zero_iff (hkm.comp hst0)).1 h4
  -- it depends on the gap only
  have h5 : ∀ᵐ a ∂wpLaw q ρ μ, fut q ρ μ (1, a.X 0) {r | r.W ∉ S} = 0 := by
    filter_upwards [h3, hgen] with a ha hg
    have hX := N73_1Fin.mem_Icc_of_generated hg 0
    exact (fut_zero_iff hS hSm hq hρ (1, a.X 0) hX).2 ((fut_zero_iff hS hSm hq hρ (st 0 a) hX).1 ha)
  have hXm : Measurable fun a : PlaneRay => a.X 0 := measurable_snd.comp hst0
  have hlaw : (wpLaw q ρ μ).map (fun a => a.X 0) = gapLaw q ρ μ := by
    have h6 := N73_1Fin.wp_state (μ := μ) hq hρ 0
    have hg1 := (N20_0.gapLaw_probability (μ := μ) hq hρ).1
    have hU : uniformPhase univ = 1 := by
      have h7 : (wpLaw q ρ μ).map (st 0) univ = 1 := by
        rw [Measure.map_apply hst0 MeasurableSet.univ, preimage_univ]; exact measure_univ
      rw [h6, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := gapLaw q ρ μ), mul_one] at h7
      exact h7
    have h9 := congrArg (fun Q : Measure (ℂ × ℝ) => Q.map Prod.snd) h6
    change ((wpLaw q ρ μ).map (st 0)).map Prod.snd = (uniformPhase.prod (gapLaw q ρ μ)).map Prod.snd at h9
    rw [Measure.map_map measurable_snd hst0, Measure.map_snd_prod, hU, one_smul] at h9
    exact h9
  have h6 : ∀ᵐ y ∂gapLaw q ρ μ, fut q ρ μ (1, y) {r | r.W ∉ S} = 0 := by
    rw [← hlaw]
    exact (ae_map_iff hXm.aemeasurable ((hkm.comp measurable_prodMk_left) (measurableSet_singleton 0))).2 h5
  have h7 : ∀ᵐ y ∂volume.restrict (Ioo 0 (2 * π)), fut q ρ μ (1, y) {r | r.W ∉ S} = 0 :=
    (restrict_ac_gapLaw μ hq hρ).ae_le h6
  rw [ae_restrict_iff' measurableSet_Ioo] at h7 ⊢
  have h8 := (quasiMeasurePreserving_sub_left_of_right_invariant volume (2 * π)).ae h7
  filter_upwards [h8] with x hx hxm w
  have hxm' : 2 * π - x ∈ Ioo 0 (2 * π) := ⟨by linarith [hxm.2], by linarith [hxm.1]⟩
  have h9 := (fut_zero_iff hS hSm hq hρ (1, 2 * π - x) (Ioo_subset_Icc_self hxm')).1 (hx hxm')
  simp only [sub_sub_cancel] at h9
  have h10 := (turn (w := w) hS hSm hq hρ (Ioo_subset_Icc_self hxm)).1 h9
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h10, N23_1Fin.ae_allGen (w := w) (μ := -μ) hq hρ (Ioo_subset_Icc_self hxm)]
    with r hr hA
  exact (hSm _ hA).1 (not_not.1 hr)

end IGBlueprint.Lib.N38_6Fin
