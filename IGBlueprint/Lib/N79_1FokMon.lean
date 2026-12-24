import IGBlueprint.Lib.N79_1FomTxt
import IGBlueprint.Lib.N76_9FinGir
import IGBlueprint.Lib.N20_1J

/-!
# Node 79.1, `KernelStep`: two force points of one driver

`gap_mono`: the distance of two flows does not increase, also through collisions. `band`: a flow which does not collide up to `s` keeps a positive distance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fom

variable {W V V' : Angle} {x x' : ℝ} {T : ℝ≥0}

theorem flow_zero (hV : Flow W V x T) : V 0 = x := by
  have h := (hV.2 0 bot_le).2.2
  rw [h, cotInt]; simp

theorem flow_mono (hV : Flow W V x T) {t : ℝ≥0} (ht : t ≤ T) : Flow W V x t := ⟨hV.1, fun s hs => hV.2 s (hs.trans ht)⟩

/-- **The distance of two flows does not increase.** -/
theorem gap_mono (hW : Continuous W) (hV : Flow W V x T) (hV' : Flow W V' x' T) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) : |V' t - V t| ≤ |V' s - V s| := by
  have hX : Continuous fun s => V s - W s := hV.1.sub hW
  have hX' : Continuous fun s => V' s - W s := hV'.1.sub hW
  have h := (hV.2 t ht).2.1
  have h' := (hV'.2 t ht).2.1
  have i1 := GapContraction.intervalIntegrable_cot hX h
  have i2 := GapContraction.intervalIntegrable_cot hX' h'
  let d : ℝ → ℝ := fun u => Real.cot ((V' u.toNNReal - W u.toNNReal) / 2) - Real.cot ((V u.toNNReal - W u.toNNReal) / 2)
  let E : ℝ → ℝ := fun y => (x' - x) + ∫ u in (0:ℝ)..y, d u
  have i3 : IntervalIntegrable d volume 0 t := i2.sub i1
  have hE : ∀ u : ℝ≥0, u ≤ t → E u = V' u - V u := fun u hu => by
    have hs : uIcc (0:ℝ) u ⊆ uIcc 0 t := by
      rw [uIcc_of_le u.coe_nonneg, uIcc_of_le t.coe_nonneg]; exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 hu)
    show (x' - x) + ∫ y in (0:ℝ)..u, d y = _
    rw [(hV.2 u (hu.trans ht)).2.2, (hV'.2 u (hu.trans ht)).2.2]
    have := intervalIntegral.integral_sub (i2.mono_set hs) (i1.mono_set hs)
    unfold cotInt
    rw [show (∫ y in (0:ℝ)..u, d y) = _ from this]; ring
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hsub : uIcc (s:ℝ) t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst', uIcc_of_le t.coe_nonneg]; exact Icc_subset_Icc_left s.coe_nonneg
  have hac : AbsolutelyContinuousOnInterval E s t :=
    by
    have h1 := (i3.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := (0:ℝ)) (b := t))).mono hsub
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => x' - x) s t := ((LipschitzWith.const (x' - x)).lipschitzOnWith (s := uIcc (s:ℝ) t)).absolutelyContinuousOnInterval
    exact h2.add h1
  have hd : ∀ᵐ u ∂volume.restrict (Icc (s:ℝ) t), HasDerivAt E (d u) u ∧ d u * E u ≤ 0 := by
    have hle : volume.restrict (Icc (s:ℝ) t) ≤ volume.restrict (Icc 0 (t:ℝ)) := Measure.restrict_mono (Icc_subset_Icc_left s.coe_nonneg) le_rfl
    have d1 : ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)), HasDerivAt E (d u) u := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [i3.ae_hasDerivAt_integral] with u h5 hu
      exact (h5 (by rwa [uIcc_of_le t.coe_nonneg]) 0 (by simp)).const_add _
    filter_upwards [ae_mono hle d1, ae_mono hle h.1, ae_mono hle h'.1, ae_restrict_mem measurableSet_Icc] with u b1 b3 b4 hu
    refine ⟨b1, ?_⟩
    have hu0 : (0:ℝ) ≤ u := s.coe_nonneg.trans hu.1
    have h6 : E u = V' u.toNNReal - V u.toNNReal := by
      have := hE u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
      rwa [Real.coe_toNNReal u hu0] at this
    rw [h6]
    rcases le_total (V u.toNNReal) (V' u.toNNReal) with h7 | h7
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (GapPath.antitoneOn_cot_half' b3 b4 (by linarith))) (sub_nonneg.2 h7)
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (GapPath.antitoneOn_cot_half' b4 b3 (by linarith))) (sub_nonpos.2 h7)
  have h1 := hac.integral_deriv_mul_eq_sub hac
  have h3 : ∫ u in (s:ℝ)..t, deriv E u * E u + E u * deriv E u ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst', ← integral_Icc_eq_integral_Ioc]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hd] with u ⟨h4, h5⟩
    rw [h4.deriv]
    show d u * E u + E u * d u ≤ 0
    linarith [mul_comm (E u) (d u)]
  rw [h1, hE t le_rfl, hE s hst] at h3
  exact sq_le_sq.1 (by nlinarith)

/-- A flow without collision keeps a positive distance. -/
theorem band (hW : Continuous W) (hV : Continuous V) {s : ℝ≥0} (h : ∀ u ≤ s, V u - W u ∈ Ioo 0 (2 * π)) :
    ∃ α : ℝ, 0 < α ∧ α < π ∧ ∀ u ≤ s, V u - W u ∈ Icc α (2 * π - α) := by
  have hK : IsCompact (Icc 0 s) := isCompact_Icc
  have hne : (Icc 0 s).Nonempty := ⟨0, le_rfl, bot_le⟩
  have hc : Continuous fun u => min (V u - W u) (2 * π - (V u - W u)) := (hV.sub hW).min (continuous_const.sub (hV.sub hW))
  obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have h0 : 0 < min (V u₀ - W u₀) (2 * π - (V u₀ - W u₀)) := lt_min (h u₀ hu₀.2).1 (by linarith [(h u₀ hu₀.2).2])
  have hpi := Real.pi_pos
  refine ⟨min (min (V u₀ - W u₀) (2 * π - (V u₀ - W u₀))) (π / 2), lt_min h0 (by linarith), (min_le_right _ _).trans_lt (by linarith), fun u hu => ?_⟩
  have h1 : min (V u₀ - W u₀) (2 * π - (V u₀ - W u₀)) ≤ min (V u - W u) (2 * π - (V u - W u)) := hmin ⟨bot_le, hu⟩
  have h2 := (min_le_left (min (V u₀ - W u₀) (2 * π - (V u₀ - W u₀))) (π / 2)).trans h1
  exact ⟨h2.trans (min_le_left _ _), by linarith [h2.trans (min_le_right _ _)]⟩

end IGBlueprint.Lib.N79_1Fok
