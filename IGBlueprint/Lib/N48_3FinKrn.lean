import IGBlueprint.Lib.N48_3FinPth
import IGBlueprint.Lib.N44_2FinMea

/-!
# Node 48.3, `KernStep`: the piece up to a label as a half path

`tl c`: the piece `c` followed by a vertical line. If `c` is a piece of the curve, then `tl c` is valid, and its hull data at the time one
are those of `c` and those of the half path at the time of the label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N1_1
open IGBlueprint.Lib.N44_2Fin (cut cut_valid cut_track data_congr)

/-- The piece followed by a vertical line. -/
def tl (c : Curve) : HalfPath := cut c.halfCut 1

/-- A valid path in another clock is valid. -/
theorem valid_clock {x : HalfPath} (hx : x.valid) (e : ℝ≥0 ≃o ℝ≥0) : (⟨x.η ∘ e⟩ : HalfPath).valid := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  refine ⟨h1.comp e.continuous, ?_, fun t => h3 _, h4.comp e.tendsto_atTop, ?_⟩
  · show x.η (e 0) = 0
    rw [show e 0 = 0 from map_bot e, h2]
  · exact h5.preimage e.toHomeomorph.isOpenMap

variable {a : Curve} {x : HalfPath} {τ : ℝ≥0 → ℝ}

theorem Follows.mem (h : Follows a x τ) (t : ℝ≥0) : τ t ∈ Ico (0:ℝ) 1 := h.range ▸ mem_range_self t

/-- The clock of the piece. -/
def ckl (τ : ℝ≥0 → ℝ) (t u : ℝ≥0) : ℝ≥0 := if u ≤ t then (τ u / τ t).toNNReal else 1 + (u - t)

theorem Follows.ckl_order (h : Follows a x τ) {t : ℝ≥0} (ht : 0 < t) :
    ∃ e : ℝ≥0 ≃o ℝ≥0, ∀ u, e u = ckl τ t u := by
  have h0 : ∀ u, 0 ≤ τ u := fun u => (h.mem u).1
  have hp : 0 < τ t := h.zero ▸ h.mono ht
  have h1 : ∀ u ≤ t, τ u / τ t ≤ 1 := fun u hu => (div_le_one hp).2 (h.mono.monotone hu)
  have hm : StrictMono (ckl τ t) := fun u v huv => by
    unfold ckl
    by_cases hv : v ≤ t
    · rw [ite_eq_left (huv.le.trans hv), ite_eq_left hv]
      exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg (div_nonneg (h0 _) hp.le)).2 (div_lt_div_of_pos_right (h.mono huv) hp)
    · rw [ite_eq_right hv]
      have hv' := not_le.1 hv
      split_ifs with hu
      · refine lt_of_le_of_lt (Real.toNNReal_le_one.2 (h1 u hu)) ?_
        exact lt_add_of_pos_right _ (tsub_pos_of_lt hv')
      · exact add_lt_add_right (tsub_lt_tsub_right_of_le (not_le.1 hu).le huv) _
  have hs : Function.Surjective (ckl τ t) := fun v => by
    rcases le_or_gt v 1 with hv | hv
    · have h3 : (v : ℝ) * τ t ∈ Set.range τ := by
        rw [h.range]
        exact ⟨mul_nonneg v.2 hp.le, lt_of_le_of_lt (mul_le_of_le_one_left hp.le (by exact_mod_cast hv)) (h.mem t).2⟩
      obtain ⟨u, hu⟩ := h3
      have hut : u ≤ t := h.mono.le_iff_le.1 (by rw [hu]; exact mul_le_of_le_one_left hp.le (by exact_mod_cast hv))
      refine ⟨u, ?_⟩
      unfold ckl
      rw [ite_eq_left hut, hu, mul_div_cancel_right₀ _ hp.ne', Real.toNNReal_coe]
    · refine ⟨t + (v - 1), ?_⟩
      have h3 : ¬ t + (v - 1) ≤ t := not_le.2 (lt_add_of_pos_right _ (tsub_pos_of_lt hv))
      unfold ckl
      rw [ite_eq_right h3, add_tsub_cancel_left, add_tsub_cancel_of_le hv.le]
  exact ⟨hm.orderIsoOfSurjective _ hs, fun u => rfl⟩

/-- **The piece up to the time `t`**: with a vertical line it is valid, and it has the track of the half path. -/
theorem Follows.piece (h : Follows a x τ) {t : ℝ≥0} (ht : 0 < t) :
    (tl (a.part 0 (τ t))).valid ∧ (a.part 0 (τ t)).halfCut.track 1 = x.track t := by
  obtain ⟨e, he⟩ := h.ckl_order ht
  have hp : 0 < τ t := h.zero ▸ h.mono ht
  have hI : τ t ∈ unitInterval := ⟨(h.mem t).1, (h.mem t).2.le⟩
  have het : e t = 1 := by
    rw [he]; unfold ckl; rw [ite_eq_left le_rfl, div_self hp.ne', Real.toNNReal_one]
  have hle : ∀ v : ℝ≥0, v ≤ 1 ↔ e.symm v ≤ t := fun v => by rw [e.symm_apply_le, het]
  have hv : ∀ v : ℝ≥0, v ≤ 1 → (a.part 0 (τ t)).halfCut.η v = x.η (e.symm v) := fun v hv => by
    have h1 : e (e.symm v) = v := e.apply_symm_apply v
    rw [he] at h1; unfold ckl at h1; rw [ite_eq_left ((hle v).1 hv)] at h1
    have h2 : τ (e.symm v) = τ t * v := by
      have h3 := congrArg NNReal.toReal h1
      rw [Real.coe_toNNReal _ (div_nonneg (h.mem _).1 hp.le), div_eq_iff hp.ne'] at h3
      rw [h3, mul_comm]
    show value ((a.part 0 (τ t)).run v) = _
    have h4 : (v : ℝ) ∈ unitInterval := ⟨v.2, by exact_mod_cast hv⟩
    rw [part_run a hI h4, ← h2, h.run]
    rfl
  constructor
  · have h1 : tl (a.part 0 (τ t)) = cut ⟨x.η ∘ e.symm⟩ 1 := by
      unfold tl cut
      congr 1
      funext v
      split_ifs with h2
      · rw [mul_one]; exact hv v h2
      · rw [hv 1 le_rfl]; rfl
    rw [h1]
    exact cut_valid (valid_clock h.valid e.symm) one_pos
  · unfold HalfPath.track
    ext z
    constructor
    · rintro ⟨v, hv1, rfl⟩
      exact ⟨e.symm v, ⟨zero_le, (hle v).1 hv1.2⟩, (hv v hv1.2).symm⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨e u, ⟨zero_le, (hle _).2 (by rw [e.symm_apply_apply]; exact hu.2)⟩, ?_⟩
      rw [hv _ ((hle _).2 (by rw [e.symm_apply_apply]; exact hu.2)), e.symm_apply_apply]

/-- The hull data which are not in `data_congr`. -/
theorem data_congr' {b c : HalfPath} {s t : ℝ≥0} (h : b.track s = c.track t) : b.f s = c.f t ∧ b.argDeriv s = c.argDeriv t := by
  obtain ⟨h1, -, h3, -⟩ := data_congr h
  have h2 : b.data s = c.data t := by unfold HalfPath.data HalfPath.hydro; rw [h1]
  exact ⟨by unfold HalfPath.f; rw [h2], by unfold HalfPath.argDeriv; rw [h1, h3]⟩

theorem tl_track (c : Curve) : (tl c).track 1 = c.halfCut.track 1 := cut_track _ _

theorem meas_tl (t : ℝ≥0) : Measurable fun c : Curve => (tl c).η t := by
  unfold tl cut
  have h1 : ∀ v : ℝ≥0, Measurable fun c : Curve => c.halfCut.η v := fun v => measurable_value.comp (measurable_run _)
  by_cases h : t ≤ 1
  · simp only [h, ite_true]; exact h1 _
  · simp only [h, ite_false]; exact (h1 1).add_const _

end IGBlueprint.Lib.N48_3Fin
