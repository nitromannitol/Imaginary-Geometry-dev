import IGBlueprint.Lib.N18_1FinStepB
import InteractingSLE.WangWu.SideValues

/-!
# Node 18.1: the step `MarkNear`

The image of the first mark on the right depends on the driver without loss of a constant: `markNear : MarkNear`.
Above an image `g'_t(y) + δ` of the second flow the first image moves at most as fast (`2/(· - W)` decreases), so it
never crosses it (`WangWu.le_of_forall_sub_le_sub`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N18_1Fin

open InteractingSLE.MartChar.RealFlow

/-- One side of the comparison, against one living point of the second flow. -/
theorem rightImg_le_gImg_add {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hW' : Continuous W') {q δ : ℝ}
    (hq : 0 ≤ q) (hd : ∀ t ∈ Icc (0 : ℝ) q, |W t - W' t| ≤ δ) {y : ℝ} (hy : 0 < y) (hA : Alive W' y q) :
    rightImg W 0 q ≤ gImg W' y q + δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd 0 ⟨le_rfl, hq⟩)
  have hR : ContinuousOn (rightImg W 0) (Icc 0 q) := (continuousOn_rightImg hW 0).mono Icc_subset_Ici_self
  have hg : ContinuousOn (gImg W' y) (Icc 0 q) := hW'.continuousOn.add (hA.isPosSol hW').1
  refine InteractingSLE.WangWu.le_of_forall_sub_le_sub (v := fun s => gImg W' y s + δ) hR (hg.add continuousOn_const)
    ?_ ?_ ⟨hq, le_rfl⟩
  · have h0 := hA.gImg_eq hW' ⟨le_rfl, hq⟩
    rw [intervalIntegral.integral_same, add_zero] at h0
    simp only [rightImg_zero hW hW0 le_rfl, h0]
    linarith
  intro a b ha hab hbq hlt
  have hsub : Icc a b ⊆ Icc 0 q := Icc_subset_Icc ha.le hbq
  have hlow : ∀ s ∈ Icc a b, cflow W' y s < rightImg W 0 s - W s := fun s hs => by
    have h1 := (abs_le.1 (hd s (hsub hs))).2
    have h2 := hlt s hs
    have h3 : gImg W' y s = W' s + cflow W' y s := rfl
    simp only [h3] at h2
    linarith
  have hgc : ContinuousOn (fun s => rightImg W 0 s - W s) (Icc a b) := (hR.mono hsub).sub hW.continuousOn
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hgc
  have hpos : 0 < rightImg W 0 s₀ - W s₀ := (hA.cflow_pos hW' (hsub hs₀)).trans (hlow s₀ hs₀)
  have hgap : ∀ u ∈ Icc a b, (rightImg W 0 s₀ - W s₀) / 2 < rightImg W 0 u - W u := fun u hu => by
    have h := isMinOn_iff.1 hmin u hu
    linarith
  have hi := (hA.continuousOn_inv hW')
  have e : (gImg W' y b + δ) - (gImg W' y a + δ) = ∫ r in a..b, 2 / cflow W' y r := by
    rw [hA.gImg_eq hW' ⟨ha.le.trans hab, hbq⟩, hA.gImg_eq hW' ⟨ha.le, hab.trans hbq⟩,
      ← intervalIntegral.integral_interval_sub_left
        ((hi.mono (Icc_subset_Icc_right hbq)).intervalIntegrable_of_Icc (ha.le.trans hab))
        ((hi.mono (Icc_subset_Icc_right (hab.trans hbq))).intervalIntegrable_of_Icc ha.le)]
    ring
  rw [rightImg_eq_add_integral hW ha hab (by linarith) hgap ⟨hab, le_rfl⟩, add_sub_cancel_left]
  simp only [e]
  refine intervalIntegral.integral_mono_on hab ?_ ((hi.mono hsub).intervalIntegrable_of_Icc hab) fun s hs => ?_
  · exact (continuousOn_const.div hgc fun u hu => by have := hgap u hu; linarith).intervalIntegrable_of_Icc hab
  · exact div_le_div_of_nonneg_left zero_le_two (hA.cflow_pos hW' (hsub hs)) (hlow s hs).le

/-- One side of the comparison. -/
theorem rightImg_le_add_sup {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hW' : Continuous W') {q δ : ℝ}
    (hq : 0 ≤ q) (hd : ∀ t ∈ Icc (0 : ℝ) q, |W t - W' t| ≤ δ) : rightImg W 0 q ≤ rightImg W' 0 q + δ := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (imgSet_nonempty hW' 0 hq) ?_
  rintro _ ⟨y, hy, hA, rfl⟩
  exact sub_le_iff_le_add.2 (rightImg_le_gImg_add hW hW0 hW' hq hd hy hA)

/-- **The image of the mark `0⁺` moves at most as much as the driver.** -/
theorem markNear : MarkNear := by
  intro W W' hW hW0 hW' hW0' q δ hq hd
  have h1 := rightImg_le_add_sup hW hW0 hW' hq hd
  have h2 := rightImg_le_add_sup hW' hW0' hW hq fun t ht => by rw [abs_sub_comm]; exact hd t ht
  exact abs_le.2 ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N18_1Fin
