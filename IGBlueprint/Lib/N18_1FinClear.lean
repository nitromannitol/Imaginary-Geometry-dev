import IGBlueprint.Lib.N18_1FinStrip
import IGBlueprint.Lib.N5_4FinStab
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

/-!
# Node 18.1: real points missed by the limit are cleared by the approximations

`Appr.clear`: if the trace after the time `q`, in the chart of `q`, misses a real point `x`, then the
approximations after `q` stay out of a fixed ball around `x`. Otherwise they sweep out thin strips during
short times, so the inverse map of the limit is constant on a real interval.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.YuanCharacterisation
open IGBlueprint.Lib.N5_4Fin (Alive cmpErr near_of_sol)

namespace IGBlueprint.Lib.N18_1Fin

namespace Appr

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {Wn : ℕ → ℝ → ℝ} {ηn : ℕ → ℝ → ℂ} (A : Appr W η Wn ηn)
include A

/-- After `q` a simple trace is off its hull at `q`. -/
theorem out_hull (n : ℕ) {q u : ℝ} (hq : 0 ≤ q) (hu : 0 < u) : ηn n (q + u) ∈ H \ fwdHull (Wn n) q := by
  rw [(A.tr n).2.2 q hq]
  exact mem_H_diff_fillH_of_lt (S := q + u) ((A.tr n).2.1.mono Icc_subset_Ici_self)
    ((A.inj n).mono Icc_subset_Ici_self) (A.tr n).1 (fun t ht => A.inH n t ht.1) hq (by linarith) le_rfl

theorem tail_eq_map (n : ℕ) {q u : ℝ} (hq : 0 ≤ q) (hu : 0 < u) :
    tail (Wn n) q u = fwdMap (Wn n) q (ηn n (q + u)) := by
  have h := A.out_hull n hq hu
  have h1 := QuantumZipper.FwdHolo.mapsTo_fwdMap (A.hW n) hq h
  refine tail_eq (A.tr n) (A.hW n) (A.hW0 n) hq hu.le h1 ?_
  rw [tr_bext_eq (A.tr n) (A.hW n) (A.hW0 n) hq h1]
  exact QuantumZipper.RS.fwdMapInv_fwdMap (A.hW n) (A.hW0 n) hq h

theorem tail_H (n : ℕ) {q u : ℝ} (hq : 0 ≤ q) (hu : 0 < u) : tail (Wn n) q u ∈ H := by
  rw [A.tail_eq_map n hq hu]
  exact QuantumZipper.FwdHolo.mapsTo_fwdMap (A.hW n) hq (A.out_hull n hq hu)

omit A in
theorem tail_zero (W : ℝ → ℝ) (hW : Continuous W) (q : ℝ) : tail W q 0 = 0 := loewnerTip_shiftDrive_zero hW q

/-- At a time when the limit is off the hull of `q`, the tails converge. -/
theorem tail_tendsto (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q u : ℝ} (hq : 0 ≤ q)
    (hu : 0 < u) (hη : η (q + u) ∈ H \ fwdHull W q) :
    Tendsto (fun n => tail (Wn n) q u) atTop (𝓝 (tail W q u)) := by
  have hF := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hq hη
  have e : tail W q u = fwdMap W q (η (q + u)) := by
    refine tail_eq tr hW hW0 hq hu.le hF ?_
    rw [tr_bext_eq tr hW hW0 hq hF]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hq hη
  rw [e]
  obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull hq hη.1 hη.2
  obtain ⟨δ₀, hδ₀, hlow⟩ := exists_two_mul_le_norm_of_isForwardSol hq hv
  set δ := δ₀ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hlow' : ∀ t ∈ Icc (0 : ℝ) q, 4 * δ ≤ ‖v t‖ := fun t ht => by
    have := hlow t ht; rw [hδ]; linarith
  have h1 : Tendsto (fun n => ηn n (q + u)) atTop (𝓝 (η (q + u))) :=
    (A.conv (q + u) (by positivity)).tendsto_at ⟨by positivity, le_rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous fun p : ℝ × ℝ => cmpErr δ q p.1 p.2 := by unfold cmpErr; fun_prop
  have h0 : cmpErr δ q 0 0 = 0 := by simp [cmpErr]
  have hev := (hcont.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).eventually (gt_mem_nhds
    (show cmpErr δ q 0 0 < min (2 * δ) ε by rw [h0]; positivity))
  obtain ⟨e₀, he₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h2 : ∀ᶠ n in atTop, dist (ηn n (q + u)) (η (q + u)) < e₀ := (Metric.tendsto_nhds.1 h1) e₀ he₀
  filter_upwards [h2, A.close hq (ε := min (e₀ / 2) δ) (by positivity)] with n hn1 hn2
  have hout := A.out_hull n hq hu
  obtain ⟨v', hv'⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull hq hout.1 hout.2
  have h3 : cmpErr δ q ‖η (q + u) - ηn n (q + u)‖ (min (e₀ / 2) δ) < min (2 * δ) ε := by
    refine hball (y := (‖η (q + u) - ηn n (q + u)‖, min (e₀ / 2) δ)) ?_
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq, sub_zero, abs_norm, ← dist_eq_norm, dist_comm]; exact hn1
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
  have h4 := near_of_sol hv hv' hq le_rfl hδ0 hlow' hn2 (min_le_right _ _) (h3.trans_le (min_le_left _ _)) q
    ⟨hq, le_rfl⟩
  rw [A.tail_eq_map n hq hu, InteractingSLE.fwdMap_eq_of_isForwardSol (A.hW n) hv' ⟨hq, le_rfl⟩,
    InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨hq, le_rfl⟩, dist_comm, dist_eq_norm]
  exact h4.trans_lt (h3.trans_le (min_le_right _ _))

/-- Points near a bounded set are only visited at bounded times. -/
theorem tail_time (hW : Continuous W) {q : ℝ} (hq : 0 ≤ q) (R : ℝ) :
    ∃ S, 0 ≤ S ∧ ∀ᶠ n in atTop, ∀ u, 0 ≤ u → ‖tail (Wn n) q u‖ ≤ R → u ≤ S := by
  obtain ⟨M, hM0, -, hMn⟩ := A.bound hW hq
  obtain ⟨S, hS, hSn⟩ := A.esc (R + (24 * M + 8 * Real.sqrt q) + 1)
  refine ⟨S, hS, ?_⟩
  filter_upwards [hMn, hSn] with n h1 h2 u hu hR
  by_contra hcon
  have h3 := h2 (q + u) (by linarith [not_le.1 hcon])
  have h4 := tr_bext_norm (A.tr n) (A.hW n) (A.hW0 n) hq h1 (tail_mem (A.tr n) (A.hW n) (A.hW0 n) hq hu)
  rw [tail_bext (A.tr n) (A.hW n) (A.hW0 n) hq hu] at h4
  have := norm_sub_norm_le (ηn n (q + u)) (tail (Wn n) q u)
  linarith

/-- A missed real point is at a positive distance of the tail. -/
theorem gap_pos (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) {x : ℝ}
    (hx : ∀ u, 0 ≤ u → tail W q u ≠ x) : ∃ r, 0 < r ∧ ∀ u, 0 ≤ u → 2 * r ≤ ‖tail W q u - x‖ := by
  obtain ⟨M, hM0, hM⟩ := InteractingSLE.exists_abs_le_of_continuous hW q
  obtain ⟨S, hS, hSl⟩ := A.esc_lim (‖(x : ℂ)‖ + 1 + (24 * M + 8 * Real.sqrt q))
  have hc : ContinuousOn (fun u => ‖tail W q u - x‖) (Icc 0 S) :=
    (((tail_trace tr hW hW0 hq).2.1.mono Icc_subset_Ici_self).sub continuousOn_const).norm
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hS⟩ hc
  have hpos : 0 < ‖tail W q u₀ - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx u₀ hu₀.1))
  refine ⟨min 1 ‖tail W q u₀ - x‖ / 2, by positivity, fun u hu => ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  rcases le_total u S with h | h
  · exact (min_le_right _ _).trans (isMinOn_iff.1 hmin u ⟨hu, h⟩)
  · refine (min_le_left _ _).trans ?_
    have h3 := hSl (q + u) (by linarith)
    have h4 := tr_bext_norm tr hW hW0 hq hM (tail_mem tr hW hW0 hq hu)
    rw [tail_bext tr hW hW0 hq hu] at h4
    have h5 := norm_sub_norm_le (η (q + u)) (tail W q u)
    have h6 := norm_sub_norm_le (tail W q u) (x : ℂ)
    linarith

end Appr

end IGBlueprint.Lib.N18_1Fin
