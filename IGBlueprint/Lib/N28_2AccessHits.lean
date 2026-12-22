import IGBlueprint.Lib.N28_2AccessHit
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N23_1HarmonicRestart
import IGBlueprint.Lib.N28_1_BankMirror
import IGBlueprint.Lib.N28_1_RetainedPlane

/-! Node 28.2, access: at a record stop with the force at the tip, the inward
ray hits the circle at arbitrarily small capacity times. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N23_1 N28_1TipCode N28_1BankMirror N4_5CompactObservation

/-- The driving words whose generated tip meets the circle at arbitrarily
small positive times, read through the measurable tip code. -/
def smallHits : Set Angle :=
  {W | ∀ n : ℕ, ∃ m : ℕ, ∃ h ∈ Icc ((1 : ℝ≥0) / (m + 1)) (1 / (n + 1)),
    |‖tipCode W h‖ - 1| ≤ 0}

theorem measurableSet_smallHits : MeasurableSet smallHits := by
  have h : smallHits = ⋂ n : ℕ, ⋃ m : ℕ, {W : Angle |
      ∃ h ∈ Icc ((1 : ℝ≥0) / (m + 1)) (1 / (n + 1)), |‖tipCode W h‖ - 1| ≤ 0} := by
    ext W
    simp only [smallHits, mem_iInter, mem_iUnion, mem_ofPred_eq]
  rw [h]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
  refine measurableSet_exists_le_compact isCompact_Icc
    (f := fun W h => |‖tipCode W h‖ - 1|) (r := fun _ => 0) ?_ ?_ measurable_const
  · intro W
    exact (((tipCode W).continuous.norm.sub continuous_const).abs).continuousOn
  · intro x _
    exact continuous_abs.measurable.comp
      (((ContinuousMap.measurable_iff_eval.1 measurable_tipCode x).norm).sub_const 1)

/-- A driver whose gap returns to the tip at arbitrarily small times has a
tip which meets the circle at arbitrarily small times. -/
theorem hits_of_early_gap {W g : Angle} {x : ℝ} (hW : Continuous W)
    (hfull : RationalWindowFull W g) (hg0 : diskGenerated W 0)
    (hx : x = 0 ∨ x = 2 * π) (h0 : g 0 = x)
    (hearly : ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ g t = x) :
    ∀ δ : ℝ, 0 < δ → ∃ h : ℝ≥0, 0 < h ∧ (h : ℝ) < δ ∧ radialTip W h ∈ circle := by
  intro δ hδ
  have hcis : ∀ a : ℝ, cis (a + x) = cis a := by
    intro a
    rcases hx with h | h
    · rw [h, add_zero]
    · rw [h]
      unfold cis
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcot : (0 : ℝ) ≤ Real.cot (1 / 8) := by
    rw [Real.cot_eq_cos_div_sin]
    have h3 := Real.pi_gt_three
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith))
  obtain ⟨d, hd, hosc⟩ : ∃ d > 0, ∀ a : ℝ, |a| < d → |W a.toNNReal - W 0| < 1 / 4 := by
    have hc : ContinuousAt (fun a : ℝ => W a.toNNReal) 0 :=
      (hW.comp continuous_real_toNNReal).continuousAt
    obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1 hc (1 / 4) (by norm_num)
    refine ⟨d, hd, fun a ha => ?_⟩
    have := h (x := a) (by simpa [Real.dist_eq] using ha)
    simpa [Real.dist_eq] using this
  set C := Real.cot (1 / 8) with hC
  set T : ℝ := min (min (d / 2) (1 / 2)) (min δ (1 / (4 * (C + 1)))) with hTdef
  have hT : 0 < T := by
    refine lt_min (lt_min (by linarith) (by norm_num)) (lt_min hδ ?_)
    positivity
  have hTd : T ≤ d / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hT1 : T < 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hTδ : T ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hTc : C * T ≤ 1 / 4 := by
    have h1 : T ≤ 1 / (4 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hloc := hfull.local hW 0 le_rfl
  have hs : (((0 : ℚ) : ℝ)).toNNReal = 0 := by simp
  dsimp only at hloc
  rw [hs] at hloc
  obtain ⟨pole, y, _, _, _, hread, _⟩ := hloc T hT hT1 hTc (fun a ha => by
    rw [zero_add]
    exact (hosc a (by rw [abs_of_nonneg ha.1]; linarith [ha.2])).le)
  have hsW : RadSew.shiftW W 0 = W := funext fun r => by simp [RadSew.shiftW]
  have hsg : RadSew.shiftW g 0 = g := funext fun r => by simp [RadSew.shiftW]
  rw [hsW, hsg] at hread
  obtain ⟨t, ht0, htT, hgt⟩ := hearly T hT
  by_contra hno
  have htip0 : radialTip W 0 = cis (W 0) := radialTip_at_zero hg0
  have hmem : ∀ a : ℝ, cis a ∈ circle := fun a => mem_sphere_zero_iff_norm.2 (norm_cis a)
  have hlast : ∀ r ≤ t, radialTip W r ∈ circle → r ≤ 0 := by
    intro r hr hrc
    by_contra h
    exact hno ⟨r, not_le.1 h, (NNReal.coe_le_coe.2 hr).trans_lt (htT.trans_le hTδ), hrc⟩
  have h := hread t 0 htT zero_le (htip0 ▸ hmem _) hlast
  rw [if_pos rfl, hgt, h0, hcis, hcis] at h
  exact hno ⟨t, ht0, htT.trans_le hTδ,
    show radialInv W t (cis (W t)) ∈ circle from h ▸ hmem _⟩

/-- A ray started with its force at the tip, below the avoidance weight, has
early circle hits. -/
theorem ae_smallHits {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hav : ρ < avoid q)
    (hx : x = 0 ∨ x = 2 * π) :
    ∀ᵐ r ∂OneRadial q ρ μ w x,
      ∀ δ : ℝ, 0 < δ → ∃ h : ℝ≥0, 0 < h ∧ (h : ℝ) < δ ∧ radialTip r.W h ∈ circle := by
  have hx' : x ∈ Icc 0 (2 * π) := by
    rcases hx with h | h <;> rw [h] <;> constructor <;> linarith [Real.pi_pos]
  filter_upwards [N20_1G.good (μ := μ) (w := w) hq.1 hρ hx',
    N20_1.ae_force_regularity (μ := μ) (w := w) hq.1 hρ hx',
    ae_radial_window_geometry_full (μ := μ) (w := w) hq hρ hx',
    ae_initial_gap (μ := μ) (w := w) hq.1 hρ hx',
    ae_early_gap (μ := μ) (w := w) hq.1 hρ hav hx] with r hr hforce hwin h0 hearly
  have e : ∀ (r : Radial) (s : ℝ≥0),
      RadSew.shiftW r.oneGap s = fun t => r.V 0 (s + t) - r.W (s + t) := fun _ _ => rfl
  have e' : ∀ (r : Radial) (s : ℝ≥0), r.W s + r.oneGap s = r.V 0 s :=
    fun _ _ => add_sub_cancel _ _
  have hfull : RationalWindowFull r.W r.oneGap := by
    simp only [RationalWindowFull, e, e']
    exact hwin
  have hg := hr.2.1.2 0 (by rw [hr.1]; exact ENNReal.coe_lt_top)
  exact hits_of_early_gap hr.2.2.1 hfull hg hx h0 hearly

/-- Early hits put the driver in the measurable set. -/
theorem mem_smallHits {W : Angle} (hW : Continuous W) (hc : Continuous (radialTip W))
    (hg : ∀ t, diskGenerated W t)
    (h : ∀ δ : ℝ, 0 < δ → ∃ h : ℝ≥0, 0 < h ∧ (h : ℝ) < δ ∧ radialTip W h ∈ circle) :
    W ∈ smallHits := by
  intro n
  obtain ⟨t, ht0, htn, htc⟩ := h (1 / (n + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t by exact_mod_cast ht0)
  refine ⟨m, t, ⟨?_, ?_⟩, ?_⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact hm.le
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact htn.le
  · rw [show tipCode W t = radialTip W t from congrFun (tipCode_eq hW hc hg) t,
      mem_sphere_zero_iff_norm.1 htc]
    simp

end IGBlueprint.Lib.N28_2
