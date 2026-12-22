import IGBlueprint.Lib.N5_4FinUnit
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 5.4: the landing for a cluster near any point

`cluster_land`: `unit_land` at every scale `L > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint

/-- The landing region at scale `L`. -/
def reg (ε R L : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ ≤ R * L ∧ 8 * ε * L ≤ ‖z - L‖}

theorem isCompact_reg (ε R L : ℝ) : IsCompact (reg ε R L) := by
  refine (isCompact_closedBall (0 : ℂ) (R * L)).of_isClosed_subset ?_ fun z hz => by
    simpa using hz.2.1
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))

theorem mem_reg {ε R L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z ∈ ann ε R) :
    ((L : ℝ) : ℂ) * z ∈ reg ε R L := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · simpa using mul_nonneg hL.le h1
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    nlinarith
  · rw [show ((L : ℝ) : ℂ) * z - L = L * (z - 1) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hL.le]
    nlinarith

theorem land_dilation {ε R L : ℝ} (hL : 0 < L) {c : Curve}
    (hc : c ∈ Land (Icc (1 + 8 * ε) R) (ann ε R)) :
    c.map (dilation L) ∈ Land (Icc (L * (1 + 8 * ε)) (L * R)) (reg ε R L) := by
  have hcont : Continuous (dilation L) := N61_1.continuous_dilation hL.ne'
  have e : c.map (dilation L) = Curve.ofRaw (N17_2Chart.comp (dilation L) c.rep
      hcont.continuousOn fun _ => mem_univ _) := by
    conv_lhs => rw [← N17_2Chart.ofRaw_rep c]
    exact N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hcont.continuousOn
  rw [e, mem_land_ofRaw]
  obtain ⟨t, ⟨x, hx, hxt⟩, h2⟩ := hc
  have hcomp : ∀ u, (N17_2Chart.comp (dilation L) c.rep hcont.continuousOn fun _ => mem_univ _) u
      = dilation L (c.rep u) := fun u => rfl
  refine ⟨t, ⟨L * x, ⟨mul_le_mul_of_nonneg_left hx.1 hL.le, mul_le_mul_of_nonneg_left hx.2 hL.le⟩,
    ?_⟩, fun u hu => ?_⟩
  · rw [hcomp, ← hxt]
    show pt _ = pt _
    push_cast; rfl
  · obtain ⟨z, hz, hzu⟩ := h2 u hu
    rw [hcomp, ← hzu]
    exact ⟨_, mem_reg hL hz, rfl⟩

theorem cum_dil {a : ℝ} (ha : 0 < a) (w : Word) (s : Side) (r : ℝ) :
    (N61_1.wdil a w).cum s r = w.cum s (r / a) := by
  have e : (N61_1.wdil a w).atSide s = (w.atSide s).map fun p => (a * p.1, p.2) := by
    cases s <;> rfl
  rw [N14_1.cum_list', N14_1.cum_list', e, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  have h : |a * p.1| ≤ r ↔ |p.1| ≤ r / a := by
    rw [abs_mul, abs_of_pos ha, le_div_iff₀ ha, mul_comm]
  simp only [Function.comp_apply, h]

/-- **The landing for a cluster near `L`.** -/
theorem cluster_land {k r : ℝ} (hk : flowing k) (hr : r ∈ Ioo (crit k) (avoid k)) :
    ∃ ε R : ℝ, 0 < ε ∧ 8 * ε < 1 ∧ 2 ≤ R ∧ ∀ (L : ℝ) (w : Word), 0 < L → w.ordered →
      (∀ p ∈ w.left, p.1 ≤ -((5 * R + 1) * L)) →
      (∀ p ∈ w.right, |p.1 - L| ≤ ε * L ∨ (5 * R + 1) * L ≤ p.1) → w.cum .right (2 * L) = r →
      0 < chordal k w (Land (Icc (L * (1 + 8 * ε)) (L * R)) (reg ε R L)) := by
  obtain ⟨ε, R, hε, hε1, hR, h⟩ := unit_land hk hr
  refine ⟨ε, R, hε, hε1, hR, fun L w hL hw hl hr hc => ?_⟩
  have hLi : 0 < L⁻¹ := inv_pos.2 hL
  have hu := N61_1.ordered_wdil hLi hw
  have e : w = N61_1.wdil L (N61_1.wdil L⁻¹ w) := by
    obtain ⟨a, b⟩ := w
    simp [N61_1.wdil, Function.comp_def, mul_inv_cancel_left₀ hL.ne']
  have h1 := h (N61_1.wdil L⁻¹ w) hu ?_ ?_ ?_
  · have hm : Measurable fun A : Curve => A.map (dilation L) :=
      N61_1.measurable_cmap (N61_1.continuous_dilation hL.ne')
    have e2 := N61_1.chordal_wdil' hk.1 hu hL
    rw [← e] at e2
    rw [e2]
    calc 0 < chordal k (N61_1.wdil L⁻¹ w) (Land (Icc (1 + 8 * ε) R) (ann ε R)) := h1
      _ ≤ chordal k (N61_1.wdil L⁻¹ w) ((fun A : Curve => A.map (dilation L)) ⁻¹'
          Land (Icc (L * (1 + 8 * ε)) (L * R)) (reg ε R L)) :=
        measure_mono fun c hc => land_dilation hL hc
      _ ≤ _ := Measure.le_map_apply hm.aemeasurable _
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := hl q hq
    show L⁻¹ * q.1 ≤ _
    rw [inv_mul_le_iff₀ hL]; linarith
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rcases hr q hq with h | h
    · left
      show |L⁻¹ * q.1 - 1| ≤ ε
      rw [show L⁻¹ * q.1 - 1 = L⁻¹ * (q.1 - L) by field_simp, abs_mul, abs_of_pos hLi,
        inv_mul_le_iff₀ hL]
      linarith
    · right
      show _ ≤ L⁻¹ * q.1
      rw [le_inv_mul_iff₀ hL]; linarith
  · rw [cum_dil hLi, div_inv_eq_mul]; exact hc

end IGBlueprint.Lib.N5_4Fin
