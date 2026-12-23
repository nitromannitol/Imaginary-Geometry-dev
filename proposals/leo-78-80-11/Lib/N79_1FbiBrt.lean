import IGBlueprint.Lib.N79_1FbiCov
import IGBlueprint.Lib.N79_1FbiMrk

/-!
# Node 79.1, second line: the banks of the path were tips

`born`: for a path of the word `forceWord` whose driver is generated at all times, every prime end of the two banks was the tip at a time in `(0,t)`; there is no exception,
and nothing is needed on the restarted drivers. `birthStep` is `BirthStep` of `N79_1FobTxt` in its exact words.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fbi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fob

variable {r : Radial} {w v α β : ℝ}

theorem born_low (h : Marked r (forceWord w v α β)) (hg : ∀ t, diskGenerated r.W t) {t : ℝ≥0} {θ : ℝ} (hθ : θ ∈ Ioo (r.W t) (r.V 0 t)) :
    ∃ u, 0 < u ∧ u < t ∧ radialCoverInv r.W t θ = radialCoverTip r.W u := by
  have hW : Continuous r.W := h.1.1
  obtain ⟨hF, hv⟩ := force0 h
  have hv0 : r.V 0 0 = r.W 0 := hv.trans h.2.2.1.symm
  have hle : ∀ u, r.V 0 u ≤ r.W u + 2 * π := fun u => by obtain ⟨a, b, c, d⟩ := order h u; linarith
  have he : 0 < r.V 0 t - θ := by linarith [hθ.2]
  have key : ∀ {s : ℝ≥0} {Θ : ℝ → ℝ}, Back r.W s t Θ → Θ t = θ → r.V 0 t - θ ≤ r.V 0 s - Θ s := fun {s Θ} hB hΘ => by
    have := keep_lt hW hF hB (by rw [hΘ]; linarith) s ⟨le_rfl, hB.le⟩
    rw [hΘ] at this; linarith
  have gp : ∀ {s : ℝ≥0} {Θ : ℝ → ℝ}, Back r.W s t Θ → Θ s - r.W s ∈ Ioo 0 (2 * π) := fun {s Θ} hB => by
    have := hB.gap s ⟨le_rfl, NNReal.coe_le_coe.2 hB.le⟩
    rwa [Real.toNNReal_coe] at this
  rcases birth_of hW (θ := θ) (t := t) ⟨by linarith [hθ.1], by linarith [hθ.2, hle t]⟩ with ⟨Θ, hB, hΘ⟩ | ⟨a, hat, ha⟩
  · have h1 := key hB hΘ
    have h2 := (gp hB).1
    rw [hv0] at h1
    linarith
  have hall : ∀ ε > 0, ∃ s : ℝ≥0, a ≤ s ∧ (s : ℝ) < a + ε ∧ ∃ Θ, Back r.W s t Θ ∧ Θ t = θ ∧ |Θ s - r.W s - 0| < ε := fun ε hε => by
    obtain ⟨s, h1, h2, Θ, hB, hΘ, h3⟩ := ha (min ε (r.V 0 t - θ)) (lt_min hε he)
    have m1 := min_le_left ε (r.V 0 t - θ)
    have m2 := min_le_right ε (r.V 0 t - θ)
    refine ⟨s, h1, by linarith, Θ, hB, hΘ, ?_⟩
    have h4 := key hB hΘ
    have h5 := gp hB
    rw [sub_zero, abs_of_pos h5.1]
    rcases h3 with h3 | h3
    · linarith
    · linarith [hle s]
  refine ⟨a, pos_iff_ne_zero.2 fun h0 => ?_, hat, ?_⟩
  · have hc : Continuous fun u : ℝ≥0 => r.V 0 u - r.W u := (h.1.2.1 0).sub hW
    obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) _ he
    obtain ⟨s, h1, h2, Θ, hB, hΘ, -⟩ := hall η hη
    rw [h0, NNReal.coe_zero, zero_add] at h2
    have h3 := hηc (show dist s 0 < η by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]; exact h2)
    rw [Real.dist_eq, hv0, sub_self, sub_zero] at h3
    linarith [(abs_lt.1 h3).2, key hB hΘ, (gp hB).1]
  · have := cover_birth hW hg hall
    rwa [add_zero] at this

theorem born_high (h : Marked r (forceWord w v α β)) (hg : ∀ t, diskGenerated r.W t) {t : ℝ≥0} {θ : ℝ}
    (hθ : θ ∈ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π)) :
    ∃ u, 0 < u ∧ u < t ∧ radialCoverInv r.W t θ = radialCoverTip r.W u + 2 * π := by
  have hW : Continuous r.W := h.1.1
  obtain ⟨hF, hv⟩ := force2 h
  have hv0 : r.V 2 0 = r.W 0 := hv.trans h.2.2.1.symm
  have hle : ∀ u, r.W u ≤ r.V 2 u + 2 * π := fun u => by obtain ⟨a, b, c, d⟩ := order h u; linarith
  have he : 0 < θ - (r.V 2 t + 2 * π) := by linarith [hθ.1]
  have key : ∀ {s : ℝ≥0} {Θ : ℝ → ℝ}, Back r.W s t Θ → Θ t = θ → θ - (r.V 2 t + 2 * π) ≤ Θ s - (r.V 2 s + 2 * π) := fun {s Θ} hB hΘ => by
    have := keep_gt hW hF hB (by rw [hΘ]; linarith) s ⟨le_rfl, hB.le⟩
    rwa [hΘ] at this
  have gp : ∀ {s : ℝ≥0} {Θ : ℝ → ℝ}, Back r.W s t Θ → Θ s - r.W s ∈ Ioo 0 (2 * π) := fun {s Θ} hB => by
    have := hB.gap s ⟨le_rfl, NNReal.coe_le_coe.2 hB.le⟩
    rwa [Real.toNNReal_coe] at this
  rcases birth_of hW (θ := θ) (t := t) ⟨by linarith [hθ.1, hle t], by linarith [hθ.2]⟩ with ⟨Θ, hB, hΘ⟩ | ⟨a, hat, ha⟩
  · have h1 := key hB hΘ
    have h2 := (gp hB).2
    rw [hv0] at h1
    linarith
  have hall : ∀ ε > 0, ∃ s : ℝ≥0, a ≤ s ∧ (s : ℝ) < a + ε ∧ ∃ Θ, Back r.W s t Θ ∧ Θ t = θ ∧ |Θ s - r.W s - 2 * π| < ε := fun ε hε => by
    obtain ⟨s, h1, h2, Θ, hB, hΘ, h3⟩ := ha (min ε (θ - (r.V 2 t + 2 * π))) (lt_min hε he)
    have m1 := min_le_left ε (θ - (r.V 2 t + 2 * π))
    have m2 := min_le_right ε (θ - (r.V 2 t + 2 * π))
    refine ⟨s, h1, by linarith, Θ, hB, hΘ, ?_⟩
    have h4 := key hB hΘ
    have h5 := gp hB
    rw [abs_of_neg (by linarith [h5.2])]
    rcases h3 with h3 | h3
    · linarith [hle s]
    · linarith
  refine ⟨a, pos_iff_ne_zero.2 fun h0 => ?_, hat, ?_⟩
  · have hc : Continuous fun u : ℝ≥0 => r.V 2 u - r.W u := (h.1.2.1 2).sub hW
    obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) _ he
    obtain ⟨s, h1, h2, Θ, hB, hΘ, -⟩ := hall η hη
    rw [h0, NNReal.coe_zero, zero_add] at h2
    have h3 := hηc (show dist s 0 < η by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]; exact h2)
    rw [Real.dist_eq, hv0, sub_self, sub_zero] at h3
    linarith [(abs_lt.1 h3).1, key hB hΘ, (gp hB).2]
  · rw [cover_birth hW hg hall]
    have e := (radialCoverInv_spec hW (hg a)).2.2.2.2.2.2 (r.W a : ℂ) 1
    unfold radialCoverTip
    push_cast at e ⊢
    rw [mul_one] at e
    exact e

/-- **Every prime end of the two banks was the tip.** -/
theorem born (h : Marked r (forceWord w v α β)) (hg : ∀ t, diskGenerated r.W t) {t : ℝ≥0} {θ : ℝ}
    (hθ : θ ∈ Ioo (r.W t) (r.V 0 t) ∪ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π)) : ∃ u, Born r t θ u := by
  rcases hθ with hθ | hθ
  · obtain ⟨u, h1, h2, h3⟩ := born_low h hg hθ
    exact ⟨u, h1, h2, Or.inl ⟨hθ, h3⟩⟩
  · obtain ⟨u, h1, h2, h3⟩ := born_high h hg hθ
    exact ⟨u, h1, h2, Or.inr ⟨hθ, h3⟩⟩

theorem birthStep : BirthStep := by
  intro p _ v Y _ hY
  filter_upwards [hY] with k hk t
  convert Set.finite_empty (α := ℝ)
  refine eq_empty_of_forall_notMem fun θ hθ => ?_
  obtain ⟨u, hu⟩ := born hk.marked hk.gen hθ.1
  exact hθ.2 u hu

end IGBlueprint.Lib.N79_1Fbi
