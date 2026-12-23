import IGBlueprint.Lib.N79_1Foe2Loc
import IGBlueprint.Lib.N79_1FoaTop
import IGBlueprint.Lib.GapProps

/-!
# Node 79.1, second line: `EdgeStep`

For a generated driver with null contacts at the rational times, the two marks which start at the driver solve the angle equation for all times.
The contacts are null at every time (`hit_null`), so there is a line from each start between the driver and its next copy for a short time which is
the same at all times below `T` (`loc`); joined lines reach every time (`exists_ln`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Foe2

open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.N79_1Fol
open IGBlueprint.Lib.N79_1Fom (Flow)
open IGBlueprint.Lib.GapProps (inv_le_abs_cot inv_sub_le_abs_cot)
open IGBlueprint.Lib.N79_1Foa (Thin EdgeStep flow_glue)

variable {W : Angle} {x : ℝ}

/-- One time step for all starts up to the time `T`. -/
theorem exists_step (hW : Continuous W) (hH : ∀ s, volume (Hit (dr W s)) = 0) (T : ℝ≥0) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ≤ T, ∀ x ∈ Icc (W s) (W s + 2 * π), ∃ p, Ln (dr W s) p x η := by
  have hp := Real.pi_pos
  have hC : 0 ≤ Real.cot (π / 4 / 2) := (abs_nonneg _).trans (fld_abs (w := fun _ => 0) (by positivity) (by linarith) 0 0)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := (0:ℝ≥0)) (b := T + 1)).uniformContinuousOn_of_continuous hW.continuousOn) (π / 8) (by positivity)
  set η := min (min 1 (δ / 2)) (π / 8 / (Real.cot (π / 4 / 2) + 1)) with hη
  have h2 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h3 : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h4 : η ≤ π / 8 / (Real.cot (π / 4 / 2) + 1) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h4
  have h0 : 0 < η := lt_min (lt_min one_pos (half_pos hδ)) (by positivity)
  refine ⟨η, h0, fun s hs x hx => ?_⟩
  have e0 : dr W s 0 = W s := by simp [dr]
  refine loc (dr_cont hW s) (hH s) h0.le (by nlinarith) (fun r hr => ?_) (by rw [e0]; exact hx)
  rw [e0]
  have h5 : r.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by rw [NNReal.coe_one]; exact hr.2.trans h2)
  have h6 := h1 (s + r.toNNReal) ⟨bot_le, add_le_add hs h5⟩ s ⟨bot_le, hs.trans (le_add_of_nonneg_right bot_le)⟩ (by
    rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, Real.coe_toNNReal _ hr.1, abs_of_nonneg hr.1]
    linarith [hr.2])
  rw [Real.dist_eq] at h6
  exact h6.le

/-- **A line up to every time.** -/
theorem exists_ln (hW : Continuous W) (hH : ∀ s, volume (Hit (dr W s)) = 0) (hx : x ∈ Icc (W 0) (W 0 + 2 * π)) (T : ℝ≥0) : ∃ p, Ln (dr W 0) p x T := by
  obtain ⟨η, h0, h1⟩ := exists_step hW hH T
  suffices h : ∀ n : ℕ, ∀ b ∈ Icc (0:ℝ) T, b ≤ (n + 1) * η → ∃ p, Ln (dr W 0) p x b by
    obtain ⟨n, hn⟩ := exists_nat_ge ((T:ℝ) / η)
    refine h n T ⟨T.coe_nonneg, le_rfl⟩ ?_
    rw [div_le_iff₀ h0] at hn
    nlinarith
  intro n
  induction n with
  | zero =>
    intro b hb hbn
    obtain ⟨p, hp⟩ := h1 0 bot_le x hx
    exact ⟨p, hp.mono ⟨hb.1, by simpa using hbn⟩⟩
  | succ n ih =>
    intro b hb hbn
    push_cast at hbn
    rcases le_total b ((n + 1) * η) with h2 | h2
    · exact ih b hb h2
    · have ha : 0 ≤ b - η := by nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
      obtain ⟨p, hp⟩ := ih (b - η) ⟨ha, by linarith [hb.2]⟩ (by linarith)
      set s : ℝ≥0 := (b - η).toNNReal with hs
      have hsc : (s : ℝ) = b - η := Real.coe_toNNReal _ ha
      have hsT : s ≤ T := NNReal.coe_le_coe.1 (by rw [hsc]; linarith [hb.2])
      have e1 : dr W 0 (b - η) = W s := by simp [dr, hs]
      have hbd := hp.band _ ⟨ha, le_rfl⟩
      rw [e1] at hbd
      obtain ⟨q, hq⟩ := h1 s hsT (p (b - η)) ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
      obtain ⟨P, hP⟩ := hp.join ha h0.le (fun u hu => by
        show W (s + u.toNNReal) = W (0 + (b - η + u).toNNReal)
        rw [zero_add, Real.toNNReal_add ha hu]) hq
      rw [sub_add_cancel] at hP
      exact ⟨P, hP⟩

/-- A line is a mark. -/
theorem flow_of_ln {p : ℝ → ℝ} {T : ℝ≥0} (hW : Continuous W) (h : Ln (dr W 0) p x T) : Flow W (fun t => p t) x T := by
  have hdr : ∀ r : ℝ, dr W 0 r = W r.toNNReal := fun r => by simp [dr]
  have hV : Continuous fun t : ℝ≥0 => p t := h.line.cont.comp NNReal.continuous_coe
  refine ⟨hV, fun t ht => ?_⟩
  have ht0 : (0:ℝ) ≤ t := t.coe_nonneg
  have htT : (t:ℝ) ∈ Icc (0:ℝ) T := ⟨ht0, ht⟩
  have hgc : Continuous fun u : ℝ => p (u.toNNReal : ℝ) - W u.toNNReal := (hV.sub hW).comp continuous_real_toNNReal
  have he : ∀ u : ℝ, 0 ≤ u → p (u.toNNReal : ℝ) - W u.toNNReal = p u - dr W 0 u := fun u hu => by rw [Real.coe_toNNReal _ hu, hdr]
  have hae : ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)), p (u.toNNReal : ℝ) - W u.toNNReal ∈ Ioo 0 (2 * π) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 (h.line.off.mono fun u h1 hu => ?_)
    rw [he u hu.1]; exact h1 ⟨hu.1, hu.2.trans ht⟩
  have hi : IntervalIntegrable (fun u : ℝ => |Real.cot ((p (u.toNNReal : ℝ) - W u.toNNReal) / 2)| + 1) volume 0 t := by
    refine (((line_mono h.line htT).int.congr fun u hu => ?_).abs).add intervalIntegrable_const
    rw [uIoc_of_le ht0] at hu
    show Real.cot _ = Real.cot _
    rw [he u hu.1.le]
  have hae' : ∀ᵐ u ∂volume.restrict (uIoc 0 (t:ℝ)), p (u.toNNReal : ℝ) - W u.toNNReal ∈ Ioo 0 (2 * π) :=
    ae_restrict_of_ae_restrict_of_subset (by rw [uIoc_of_le ht0]; exact Ioc_subset_Icc_self) hae
  refine ⟨?_, ⟨hae, hi.mono_fun hgc.measurable.inv.aestronglyMeasurable ?_, hi.mono_fun (continuous_const.sub hgc).measurable.inv.aestronglyMeasurable ?_⟩, ?_⟩
  · have h1 := h.band t htT
    rwa [hdr, Real.toNNReal_coe] at h1
  · filter_upwards [hae'] with u hu
    rw [Real.norm_of_nonneg (inv_nonneg.2 hu.1.le), Real.norm_of_nonneg (by positivity)]
    exact inv_le_abs_cot hu
  · filter_upwards [hae'] with u hu
    rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith [hu.2])), Real.norm_of_nonneg (by positivity)]
    exact inv_sub_le_abs_cot hu
  · show p t = _
    rw [h.line.eq t htT]
    unfold cotInt
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht0] at hu
    show Real.cot _ = Real.cot _
    rw [← he u hu.1]

/-- **Open part 4 of `ForePathStep`: the two marks at the driver.** -/
theorem edgeStep : EdgeStep := by
  intro W hW hg _ hthin
  have hp := Real.pi_pos
  have hH := hit_null hW fun s => measure_mono_null (hit_thin hW (fun t => (hg t).1) s) (hthin s)
  have key : ∀ x ∈ Icc (W 0) (W 0 + 2 * π), ∃ V, ∀ T, Flow W V x T := fun x hx => flow_glue hW fun T => by
    obtain ⟨p, h⟩ := exists_ln hW hH hx T
    exact ⟨_, flow_of_ln hW h⟩
  exact ⟨key _ ⟨le_rfl, by linarith⟩, key _ ⟨by linarith, le_rfl⟩⟩

end IGBlueprint.Lib.N79_1Foe2
