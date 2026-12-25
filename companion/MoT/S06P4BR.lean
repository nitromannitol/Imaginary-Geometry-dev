import MoT.S06P1
import MoT.S06P2
import MoT.S03F5
import MoT.S04B1E

/-!
# 6.P5r: the right end of a gap (text 09-marks 151 to 155)

"After each area observation the radial coordinate is Brownian motion with drift `-c` at all later strip locations, so it tends to `-∞` at that end.
Taking countably decreasing `ε` covers every component."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P4B

open Anc6 Sk06 S03F5 S06P2

/-- Brownian motion of rate two with drift `d < 0` tends to `-∞`. -/
theorem ae_mixRad_drift {d : ℝ} (hd : d < 0) : ∀ᵐ b ∂mixRad, Tendsto (fun x : ℝ => (b : HalfPath) x.toNNReal + d * x) atTop atBot := by
  have ms : Measurable fun w : HalfPath => √2 • w := ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).const_mul _
  have key : ∀ᵐ w : HalfPath ∂wiener, ∀ᶠ x : ℝ in atTop, √2 * w x.toNNReal + d * x ≤ d / 2 * x := by
    filter_upwards [S04B1.ae_tendsto_div] with w hw
    filter_upwards [(tendsto_order.1 (hw 2 d 0)).2 (d / 2) (by linarith), eventually_gt_atTop 0] with x hx hx0
    have := mul_lt_mul_of_pos_right hx hx0
    rw [mul_comm x⁻¹, mul_assoc, inv_mul_cancel₀ hx0.ne', mul_one] at this
    simp only [S04B1.driftPath, Real.coe_toNNReal x hx0.le, zero_add] at this
    exact this.le
  have hG : MeasurableSet {b : HalfPath | ∀ n : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ q → b (q : ℝ).toNNReal + d * q ≤ -(n : ℝ)} := by
    simp only [ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le ((ContinuousMap.measurable_eval _).add_const _) measurable_const
  have h1 : ∀ᵐ b ∂mixRad, b ∈ {b : HalfPath | ∀ n : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ q → b (q : ℝ).toNNReal + d * q ≤ -(n : ℝ)} := by
    unfold mixRad
    refine (ae_map_iff ms.aemeasurable hG).2 ?_
    filter_upwards [key] with w hw n
    have h2 : Tendsto (fun x : ℝ => d / 2 * x) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
    obtain ⟨a, ha⟩ := eventually_atTop.1 (hw.and (h2.eventually_le_atBot (-(n : ℝ))))
    obtain ⟨N, hN⟩ := exists_nat_ge a
    exact ⟨N, fun q hq => (ha _ (hN.trans hq)).1.trans (ha _ (hN.trans hq)).2⟩
  filter_upwards [h1] with b hb
  have hc : Continuous fun x : ℝ => b x.toNNReal + d * x := by fun_prop
  refine tendsto_atBot.2 fun B => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (-B)
  obtain ⟨N, hN⟩ := hb n
  filter_upwards [eventually_gt_atTop (N : ℝ)] with x hx
  refine le_trans ?_ (show -(n : ℝ) ≤ B by linarith)
  by_contra hlt
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ((isOpen_lt continuous_const hc).inter isOpen_Ioi) ⟨x, not_le.1 hlt, hx⟩
  exact (hN q (le_of_lt hq.2)).not_gt hq.1

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

/-- From every legal cut on, the radial coordinate tends to `-∞` to the right. -/
theorem right_of_cut (hd : wedgeDrift γ w < 0) (E : Exploration γ w P 𝒢 D S H pos) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ) :
    ∀ᵐ ω ∂P, ω ∈ Legal D S σ → Tendsto (mode 0 (cutField H σ ω)) atTop atBot := by
  obtain ⟨hL, -, -, hF, hlaw⟩ := S06P1.future_stop E hσ
  have hLm := hσ.measurableSpace_le _ hL
  rcases eq_or_ne (P (Legal D S σ)) 0 with h0 | h0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω h1 h2 using absurd h2 h1
  set P' : Measure Ω := (P (Legal D S σ))⁻¹ • P.restrict (Legal D S σ) with hP'
  have hac : P.restrict (Legal D S σ) ≪ P' := Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  have hF' : HasLawOn P' (fun ω => fresh (wedgeDrift γ w) (cutField H σ ω)) mixField := by
    refine ⟨hF.smul_measure _, Measure.ext fun B hB => ?_⟩
    have h1 := hlaw univ MeasurableSet.univ B hB
    rw [univ_inter] at h1
    rw [hP', Measure.map_smul, Measure.smul_apply, Measure.map_apply_of_aemeasurable hF hB, Measure.restrict_apply' hLm, inter_comm]
    case hf => exact hF
    show _ * P (Legal D S σ ∩ {ω | fresh (wedgeDrift γ w) (cutField H σ ω) ∈ B}) = _
    rw [h1, ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
  have hm : ∀ᵐ ω ∂P', GoodModes (cutField H σ ω) := by
    refine Measure.ae_smul_measure ((ae_restrict_iff' hLm).2 ?_) _
    filter_upwards [E.modes] with ω h1 h2 using h1 _ h2.2.1 h2.2.2
  obtain ⟨Ψ, -, hΨ⟩ := fresh_paths
  obtain ⟨h1, h2⟩ := hΨ hm hF'
  have h3 : ∀ᵐ x ∂mixPaths, Tendsto (fun t : ℝ => (x.1 : HalfPath) t.toNNReal + wedgeDrift γ w * t) atTop atBot := by
    unfold mixPaths
    exact Measure.quasiMeasurePreserving_fst.ae (ae_mixRad_drift hd)
  rw [← h1.2] at h3
  have h4 : ∀ᵐ ω ∂P', Tendsto (mode 0 (cutField H σ ω)) atTop atBot := by
    filter_upwards [ae_of_ae_map h1.1 h3, h2] with ω h5 h6
    refine (tendsto_atBot_add_const_right _ (mode 0 (cutField H σ ω) 0) h5).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := (h6 x.toNNReal).1
    rw [Real.coe_toNNReal x hx] at this
    linarith
  exact (ae_restrict_iff' hLm).1 (hac.ae_le h4)

/-- **6.P5r, the right end**. -/
theorem right_end (hw' : w < γ ^ 2 / 2) (hγ : γ ∈ Ioo 0 2) (E : Exploration γ w P 𝒢 D S H pos) :
    ∀ᵐ ω ∂P, ∀ g : Gap D S ω, Tendsto (mode 0 (H g.mid ω)) atTop atBot := by
  have hd : wedgeDrift γ w < 0 := div_neg_of_neg_of_pos (sub_neg.2 hw') hγ.1
  have hlev : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have h1 : ∀ n i : ℕ, ∀ᵐ ω ∂P, ω ∈ Legal D S (obs D S H γ (1 / ((n : ℝ) + 1)) i) →
      Tendsto (mode 0 (cutField H (obs D S H γ (1 / ((n : ℝ) + 1)) i) ω)) atTop atBot := fun n i => by
    obtain ⟨τ, hτ, he⟩ := obs_stop E (hlev n) i
    filter_upwards [he, right_of_cut hd E hτ] with ω e h2 h3
    have e' : tm (obs D S H γ (1 / ((n : ℝ) + 1)) i) ω = tm τ ω := by unfold tm; rw [e]
    have h4 : ω ∈ Legal D S τ := by
      obtain ⟨a, b, c⟩ := h3
      exact ⟨e ▸ a, e' ▸ b, e' ▸ c⟩
    unfold cutField; rw [e']; exact h2 h4
  filter_upwards [ae_path E, ae_all_iff.2 fun n => ae_all_iff.2 (h1 n), ae_all_iff.2 fun n => obs_spec E (hlev n)] with ω p h2 h3 g
  have hm := mid_mem g
  obtain ⟨a1, a2⟩ := p.gap_pos g hm
  have hpos : 0 < g.area γ H := by
    have hne : (points quantumStrip).Nonempty := ⟨Complex.I, by rw [points_strip]; exact ⟨by simp, by simpa using Real.pi_gt_three.trans' (by norm_num)⟩⟩
    exact ((p.area _ a1 a2).2.1.2 _ subset_rfl quantumStrip.isOpen hne).trans_le (measure_mono (subset_univ _))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) < g.area γ H := by
    have h5 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h5
    exact ((tendsto_order.1 h5).2 _ hpos).exists
  obtain ⟨i, ⟨t, ht, e⟩, -⟩ := (h3 n).2.2.1 g hn
  have h6 := h2 n i ((h3 n).1 i (by rw [e]; exact WithTop.coe_ne_top)).1
  have e' : tm (obs D S H γ (1 / ((n : ℝ) + 1)) i) ω = t := by unfold tm; rw [e]; rfl
  unfold cutField at h6
  rw [e', p.chart _ _ (p.together g hm ht)] at h6
  have h7 := h6.comp (tendsto_atTop_add_const_right atTop (-(pos t ω - pos g.mid ω)) tendsto_id)
  refine h7.congr fun x => ?_
  simp only [Function.comp, S06O3.mode_slide', id, neg_add_cancel_right]

end MoT.S06P4B
