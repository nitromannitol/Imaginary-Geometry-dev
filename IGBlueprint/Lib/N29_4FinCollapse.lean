import IGBlueprint.Lib.N29_4FinEvol
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane

/-! # Node 29.4: the path collapses onto the trace of the capacity clock -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec7
open QuantumZipper (fwdHull fwdMap fwdMapInv)
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {v : ℝ≥0 → ℝ} {β : ℝ≥0 → ℂ} {s t : ℝ≥0}

theorem track_closed (ha : a.valid) (t : ℝ≥0) : IsClosed (a.η '' Icc 0 t) :=
  (isCompact_Icc.image ha.1).isClosed

/-- If the path only visits an earlier hull, the hull does not grow. -/
theorem Kf_sub (ha : a.valid) (h : ∀ r ≤ s, a.η r ∈ QH → a.η r ∈ Kf a t) : Kf a s ⊆ Kf a t := by
  intro z hz
  by_contra hzt
  have hzH : z ∈ QH := (hull ha s).1 hz
  have h1 := (HalfPlaneSep.mem_H_diff_fillH_of_isClosed (track_closed ha t)).1 ⟨hzH, hzt⟩
  set C := connectedComponentIn (QH \ a.η '' Icc 0 t) z with hC
  have h2 : C ⊆ QH \ a.η '' Icc 0 s := fun y hy => by
    have hyH := (connectedComponentIn_subset _ _ hy).1
    refine ⟨hyH, ?_⟩
    rintro ⟨r, hr, rfl⟩
    have h3 : a.η r ∉ Kf a t := by
      refine ((HalfPlaneSep.mem_H_diff_fillH_of_isClosed (track_closed ha t)).2
        ⟨connectedComponentIn_subset _ _ hy, ?_⟩).2
      rw [← connectedComponentIn_eq hy]; exact h1.2
    exact h3 (h r hr.2 hyH)
  have hzC : z ∈ C := mem_connectedComponentIn h1.1
  refine ((HalfPlaneSep.mem_H_diff_fillH_of_isClosed (track_closed ha s)).2 ⟨h2 hzC, fun hb => h1.2 ?_⟩).2 hz
  exact hb.subset (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC h2)

theorem cap_of_Kf (ha : a.valid) (h : Kf a s = Kf a t) : a.cap s = a.cap t := by
  have h1 := two_cap ha s
  have h2 := two_cap ha t
  have h3 : HPHull.hcap ⟨Kf a s, hull ha s⟩ = HPHull.hcap ⟨Kf a t, hull ha t⟩ := by congr 1; exact Subtype.ext h
  rw [h3, ← h2] at h1
  exact_mod_cast (mul_left_cancel₀ two_ne_zero h1)

section
variable (ha : a.valid) (hv : Continuous v) (hv0 : v 0 = 0)
  (hK : ∀ t, Kf a t = fwdHull (fun r : ℝ => v r.toNNReal) (a.cap t))
  (hβ : IsGeneratingTrace v ⊤ β)
include ha hv hv0 hK hβ

/-- At a time of growth to the right the path sits at the trace. -/
theorem tip_right (h : ∀ s, t < s → a.cap t < a.cap s) : a.η t = β (a.cap t) := by
  set W : ℝ → ℝ := fun r => v r.toNNReal with hW
  have hWc : Continuous W := hv.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simp [hW, hv0]
  set u : ℝ≥0 := a.cap t with hu
  have hu0 : (0 : ℝ) ≤ u := NNReal.coe_nonneg _
  have h1 : ∀ n : ℕ, ∃ r, t ≤ r ∧ r ≤ t + 1 / ((n : ℝ≥0) + 1) ∧ a.η r ∈ QH ∧ a.η r ∉ Kf a t := fun n => by
    by_contra hcon
    push Not at hcon
    have hlt : t < t + 1 / ((n : ℝ≥0) + 1) := lt_add_of_pos_right _ (by positivity)
    have h2 : Kf a (t + 1 / ((n : ℝ≥0) + 1)) ⊆ Kf a t := Kf_sub ha fun r hr hrH => by
      rcases le_total t r with h3 | h3
      · exact hcon r h3 hr hrH
      · by_contra h4
        exact (disjoint_H_diff_fillH_closure (a.η '' Icc 0 t)).le_bot
          ⟨⟨hrH, h4⟩, subset_closure ⟨r, ⟨zero_le, h3⟩, rfl⟩⟩
    exact (h _ hlt).ne (cap_of_Kf ha (h2.antisymm (Kf_mono hlt.le))).symm
  choose r hr1 hr2 hr3 hr4 using h1
  have hrt : Tendsto r atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hr1 hr2
    have : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (t + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rwa [add_zero] at this
  have hzt : Tendsto (fun n => a.η (r n)) atTop (𝓝 (a.η t)) := (ha.1.tendsto t).comp hrt
  -- the images shrink to the driver
  set δ : ℕ → ℝ := fun n => (a.cap (r n) : ℝ) - u with hδ
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => sub_nonneg.2 (by exact_mod_cast cap_mono ha (hr1 n))
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (a.cap (r n) : ℝ)) atTop (𝓝 (a.cap t)) :=
      (NNReal.continuous_coe.tendsto _).comp (((cap_cont ha).tendsto t).comp hrt)
    have := h2.sub_const (u : ℝ)
    rwa [hu, sub_self] at this
  have hzn : ∀ n, a.η (r n) ∈ QH \ fwdHull W u := fun n => ⟨hr3 n, by rw [← hK t]; exact hr4 n⟩
  have hin : ∀ n, fwdMap W u (a.η (r n)) ∈ fwdHull (fun x => W (u + x) - W u) (δ n) := fun n => by
    have h2 : a.η (r n) ∈ fwdHull W (u + δ n) \ fwdHull W u := by
      refine ⟨?_, (hzn n).2⟩
      have e1 : (u : ℝ) + δ n = a.cap (r n) := by simp [hδ]
      rw [e1, ← hK (r n)]
      by_contra h4
      exact (disjoint_H_diff_fillH_closure (a.η '' Icc 0 (r n))).le_bot
        ⟨⟨hr3 n, h4⟩, subset_closure ⟨r n, ⟨zero_le, le_rfl⟩, rfl⟩⟩
    rw [QuantumZipper.fwdHull_add_diff hWc hu0 (hδ0 n)] at h2
    exact h2.2
  have hwn : Tendsto (fun n => fwdMap W u (a.η (r n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsc : Continuous fun x => W (u + x) - W u := by fun_prop
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), |W (u + x) - W u| < ε / 4 := by
      have := (hsc.abs.tendsto 0)
      simp only [add_zero, sub_self, abs_zero] at this
      exact this.eventually_lt_const (by positivity)
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    have h4 : ∀ᶠ n in atTop, δ n < min ρ ((ε / 12) ^ 2) := hδt.eventually_lt_const (by positivity)
    filter_upwards [h4] with n hn
    set d := min ρ ((ε / 12) ^ 2) / 2 with hd
    have hd0 : 0 < d := by positivity
    rcases (hδ0 n).eq_or_lt with h0 | h0
    · have := hin n
      rw [← h0, QuantumZipper.RS.fwdHull_zero_eq_empty hsc] at this
      exact absurd this (notMem_empty _)
    have h5 := QuantumZipper.CaraR.fwdHull_subset_closedBall hsc h0 (M := ε / 4) (fun x hx => by
      refine (h3 ?_).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx.2.trans_lt (hn.trans_le (min_le_left _ _))) (hin n)
    have h6 : Real.sqrt (δ n) ≤ ε / 12 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hn.le.trans (min_le_right _ _)
    rw [mem_closedBall] at h5
    linarith
  have hwn' : Tendsto (fun n => fwdMap W u (a.η (r n))) atTop (𝓝[QH] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hwn, Eventually.of_forall fun n => QuantumZipper.FwdHolo.mapsTo_fwdMap hWc hu0 (hzn n)⟩
  have h2 := (hβ.tendsto_fwdMapInv_tip hv.continuousOn hv0 (t := u) ENNReal.coe_lt_top).comp hwn'
  have h3 : Tendsto (fun n => a.η (r n)) atTop (𝓝 (β u)) := by
    refine h2.congr fun n => ?_
    exact QuantumZipper.RS.fwdMapInv_fwdMap hWc hW0 hu0 (hzn n)
  exact tendsto_nhds_unique hzt h3

/-- **Collapse at active times.** -/
theorem tip_active (h : a.active t) : a.η t = β (a.cap t) := by
  have hβc : Continuous β := by
    rw [← continuousOn_univ]
    exact hβ.2.1.mono fun t _ => (le_top : (t : ℝ≥0∞) ≤ ⊤)
  rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | ht0
  · rw [← h0, cap_zero ha, ha.2.1, hβ.1]
  by_cases hr : ∀ s, t < s → a.cap t < a.cap s
  · exact tip_right ha hv hv0 hK hβ hr
  · push Not at hr
    obtain ⟨s, hts, hs⟩ := hr
    have hs' : a.cap s = a.cap t := le_antisymm hs (cap_mono ha hts.le)
    have hl : ∀ r < t, a.cap r < a.cap t := fun r hr => by
      refine lt_of_le_of_ne (cap_mono ha hr.le) fun h1 => ?_
      exact h ⟨r, s, hr, hts, by rw [h1, hs']⟩
    -- last times of the earlier levels
    have key : ∀ r < t, ∃ r', r ≤ r' ∧ r' < t ∧ a.η r' = β (a.cap r') := fun r hr => by
      set A := {x | a.cap x ≤ a.cap r} with hA
      have hAc : IsClosed A := isClosed_le (cap_cont ha) continuous_const
      have hAb : ∀ x ∈ A, x < t := fun x hx => by
        by_contra h1
        exact absurd (cap_mono ha (not_lt.1 h1)) (not_le.2 (lt_of_le_of_lt hx (hl r hr)))
      have hbd : BddAbove A := ⟨t, fun x hx => (hAb x hx).le⟩
      have hmem : sSup A ∈ A := hAc.csSup_mem ⟨r, (le_rfl : a.cap r ≤ a.cap r)⟩ hbd
      refine ⟨sSup A, le_csSup hbd (le_rfl : a.cap r ≤ a.cap r), hAb _ hmem, tip_right ha hv hv0 hK hβ fun x hx => ?_⟩
      refine lt_of_le_of_lt hmem (not_le.1 fun h1 => ?_)
      exact absurd (le_csSup hbd h1) (not_le.2 hx)
    have h1 : ∀ n : ℕ, ∃ r', t - 1 / ((n : ℝ≥0) + 1) ≤ r' ∧ r' ≤ t ∧ a.η r' = β (a.cap r') := fun n => by
      obtain ⟨r', h2, h3, h4⟩ := key (t - 1 / ((n : ℝ≥0) + 1)) (tsub_lt_self ht0 (by positivity))
      exact ⟨r', h2, h3.le, h4⟩
    choose r hr1 hr2 hr3 using h1
    have hrt : Tendsto r atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hr1 hr2
      have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      have := (tendsto_const_nhds (x := t)).sub h2
      rwa [tsub_zero] at this
    have h2 : Tendsto (fun n => a.η (r n)) atTop (𝓝 (a.η t)) := (ha.1.tendsto t).comp hrt
    have h3 : Tendsto (fun n => β (a.cap (r n))) atTop (𝓝 (β (a.cap t))) :=
      ((hβc.comp (cap_cont ha)).tendsto t).comp hrt
    exact tendsto_nhds_unique h2 (h3.congr fun n => (hr3 n).symm)

end

end IGBlueprint.Lib.N29_4Fin
