import IGBlueprint.S76LimitData
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N76_10FinLift
import IGBlueprint.Lib.N76_10FinAccess

/-! # Node 76.10: radial winding with bounded error

`n76_10` is the node, without hypotheses. The turning number of the tip up to the first visit of the circle of radius `r` differs
from the turning number of the driver by at most an absolute constant: the lift `wind` is constant (`wind_const`), its boundary term is zero at time zero
(`lg_zero`) and bounded at first visits (`lg_le`), and the integer part costs at most one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_10Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1

theorem lg_zero {W : Angle} (hF : Flow W) : lg W 0 (cis (W 0)) = 0 := by
  have h1 := (lg_props hF.cont (hF.gen 0) (cis_cl (W 0)) (cis_ne _)).2.2
  obtain ⟨hd, h0, he⟩ := logAt_diskB (chart hF.cont (hF.gen 0)) (zero_mem_hull W 0)
  have h2 : ∀ z ∈ D, logAt D (diskB (0 : ℝ≥0) (out W 0)) 0 0 z = 0 := fun z hz => by
    refine Eq.trans ?_ h0
    refine eqOn_of_exp_const RadGen.isPreconnected_D hd.continuousOn (a := 1) (fun z hz => ?_) zero_D z hz
    rw [he z hz]
    by_cases hz0 : z = 0
    · simp [diskB, hz0]
    · have h3 : localCoord (out W 0) z = z⁻¹ := by
        show value (out W 0 (pt z)) = _
        rw [out_pt (inv_ne_zero' hF.cont (hF.gen 0) (subset_closure hz) hz0), N20_2.radialInv_time_zero (hF.gen 0) (subset_closure hz)]
        rfl
      rw [diskB_of_ne hz0, h3, NNReal.coe_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, mul_inv_cancel₀ hz0]
  have : (𝓝[D] (cis (W 0))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (cis_cl (W 0))
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (h2 z hz).symm

/-- The first visit of a circle inside the disk. -/
theorem first_visit {X : Radial} (hF : Flow X.W) (ht : Tendsto X.tip atTop (𝓝 0)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < X.firstRadius r ∧ ‖X.tip (X.firstRadius r)‖ = r ∧ ∀ u < X.firstRadius r, r < ‖X.tip u‖ := by
  have hc : Continuous fun t => ‖X.tip t‖ := hF.tip.norm
  have h0 : ‖X.tip 0‖ = 1 := by
    show ‖radialTip X.W 0‖ = 1
    rw [N20_2.radialTip_time_zero (hF.gen 0), norm_cis_one]
  set S := {t : ℝ≥0 | ‖X.tip t‖ = r}
  have hvis : ∀ u, ‖X.tip u‖ ≤ r → ∃ v ≤ u, v ∈ S := fun u hu => by
    obtain ⟨v, hv, h1⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ u) hc.continuousOn ⟨hu, h0.ge.trans' hr.2.le⟩
    exact ⟨v, hv.2, h1⟩
  have hne : S.Nonempty := by
    have h1 : Tendsto (fun t => ‖X.tip t‖) atTop (𝓝 0) := by simpa using ht.norm
    obtain ⟨u, hu⟩ := (h1.eventually (gt_mem_nhds hr.1)).exists
    obtain ⟨v, -, hv⟩ := hvis u hu.le
    exact ⟨v, hv⟩
  have hmem : sInf S ∈ S := (isClosed_eq hc continuous_const).csInf_mem hne (OrderBot.bddBelow _)
  show 0 < sInf S ∧ ‖X.tip (sInf S)‖ = r ∧ ∀ u < sInf S, r < ‖X.tip u‖
  refine ⟨pos_iff_ne_zero.2 fun h => ?_, hmem, fun u hu => not_le.1 fun h => ?_⟩
  · have h1 : ‖X.tip (sInf S)‖ = r := hmem
    rw [h, h0] at h1
    linarith [hr.2]
  · obtain ⟨v, hv, hvS⟩ := hvis u h
    exact not_le.2 (hv.trans_lt hu) (csInf_le (OrderBot.bddBelow _) hvS)

/-- **Node 76.10.** -/
theorem n76_10 :
    ∃ C > (0 : ℝ), ∀ X : Radial, X.valid → X.life = ⊤ →
      Tendsto X.tip atTop (𝓝 0) → Continuous X.W →
      ∀ θ : ℝ≥0 → ℝ, Continuous θ →
        (∀ t, X.tip t ≠ 0 ∧ cis (θ t) = X.tip t/‖X.tip t‖) →
        θ 0-X.W 0 ∈ Ico (-fullTurn) fullTurn →
        (∀ t, ContinuousOn (X.inv t) (closure D)) ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, let T := X.firstRadius r
          |(⌊(θ T-θ 0)/fullTurn⌋ : ℝ) - (X.W T-X.W 0)/fullTurn| ≤ C := by
  obtain ⟨C, hC, H⟩ := lg_le
  have hπ : 0 < fullTurn := by unfold fullTurn; positivity
  refine ⟨1 + C / fullTurn, by positivity, fun X hv hl ht hW θ hθ he _ => ?_⟩
  have hF : Flow X.W := ⟨hW, fun t => hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top), by
    have := hv.1
    rwa [hl, show {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ from eq_univ_of_forall fun t => ENNReal.coe_lt_top, continuousOn_univ] at this⟩
  refine ⟨fun t => (hF.gen t).1, fun r hr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := first_visit hF ht hr
  show |(⌊(θ (X.firstRadius r)-θ 0)/fullTurn⌋ : ℝ) - (X.W (X.firstRadius r)-X.W 0)/fullTurn| ≤ _
  set T := X.firstRadius r
  have h4 := H X.W hF T h1 (he T).1 (h2.le.trans hr.2.le) (fun u hu => h2.trans_lt (h3 u hu))
  have h5 := wind_const hF ⟨hθ, he⟩ T
  unfold wind at h5
  rw [lg_zero hF, Complex.zero_im, add_zero] at h5
  have h6 : (θ T - θ 0) / fullTurn - (X.W T - X.W 0) / fullTurn = -(lg X.W T (cis (X.W T))).im / fullTurn := by
    rw [← sub_div]; congr 1; linarith
  have h7 : |(θ T - θ 0) / fullTurn - (X.W T - X.W 0) / fullTurn| ≤ C / fullTurn := by
    rw [h6, abs_div, abs_neg, abs_of_pos hπ]; gcongr
  have h8 := Int.floor_le ((θ T - θ 0) / fullTurn)
  have h9 := Int.lt_floor_add_one ((θ T - θ 0) / fullTurn)
  rw [abs_le] at h7 ⊢
  constructor <;> linarith [h7.1, h7.2]

end IGBlueprint.Lib.N76_10Fin
