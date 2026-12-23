import IGBlueprint.Lib.N38_3FinAsm
import IGBlueprint.Lib.N38_3FinRadStep
import IGBlueprint.Lib.N38_3FinGrm
import IGBlueprint.Lib.N56_6FinTrn

/-!
# Node 56.6: a sided path visits the original circle (`FirstStep`)

Below the avoidance weight the chordal process of a window swallows a positive point at once, so its trace visits the positive half-line; the
window carries this visit to the circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N38_3Fin
open IGBlueprint.Lib.SW (IsWindow chordDriver mobInv cis_ne_zero surjOn_clock)

/-- What is used of the chordal process. -/
def Hit (w _u : ℝ≥0 → ℝ) : Prop :=
  ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace w ⊤ η ∧ ∀ T : ℝ≥0, 0 < T → ∃ s ≤ T, ∃ x : ℝ, 0 < x ∧ η s = x

theorem pair_hit {k ρ : ℝ} (hk : 0 < k) (hρ : -2 < ρ) (ha : ρ < avoid k) : Pair k ρ Hit := by
  intro ν hν
  obtain ⟨Y, -, -, hY⟩ := exists_stage hk hρ hν
  filter_upwards [ae_right hk hρ ha hν, ae_pth hk hρ hν, hY] with f h1 h2 h3
  have hη := h3.1.1.1
  rw [h3.1.2.1, h3.2] at hη
  refine ⟨(Y f).η, hη, fun T hT => ?_⟩
  obtain ⟨x, hx, hd⟩ := h1.2 T hT
  obtain ⟨s, hs, b, hb, he⟩ := dead_visit h2.1 h2.2.1 hη hx hd
  exact ⟨s, hs, b, hx.trans_le hb, he⟩

/-- **From the start `2π`.** -/
theorem first_full {q ρ : ℝ} (μ w : ℝ) (hq : flowing q) (hρ : -2 < ρ) (ha : ρ < avoid q) :
    ∀ᵐ r ∂OneRadial q ρ μ w fullTurn, (Lv r.W 1).Nonempty := by
  have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hq.1 hρ hx, radStep q ρ μ w hq.1 hρ _ (pair_hit hq.1 hρ ha)] with r hA hrad
  obtain ⟨a, T, hT, θ, h1, h2, h3⟩ := live_rat hA.cont le_rfl (live_zero r.W)
  obtain ⟨A, C, c, W₀, U₀, hw, h0, ⟨η, hη, hv⟩, hd, -⟩ := hrad a T θ (by exact_mod_cast hT) h1 h2 h3
  have hApos : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT.le⟩
  have hcT : 0 < c T := by
    have := hw.strictMonoOn_u ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
    rwa [hw.u_zero] at this
  have htip : ∀ t : ℝ≥0, (t : ℝ) ≤ T → r.tip t = mobInv (A 0) (C 0) (cis a) (LP.reflectC (η (c t).toNNReal)) := fun t ht => by
    obtain ⟨h4, h5⟩ := RadialChordal.window_trace hw (Wc := -W₀) (fun v hv => by rw [Pi.neg_apply, hd v hv, neg_neg]) (LP.isGeneratingTrace_reflect hη)
    have := hw.radialTip_eq h0 h4 h5 ht
    rw [h1] at this
    exact this
  obtain ⟨s, hs, x, hx0, he⟩ := hv (c T).toNNReal (Real.toNNReal_pos.2 hcT)
  obtain ⟨t, ht, hts⟩ := surjOn_clock hT.le hw.continuousOn_u hw.u_zero
    (show (s : ℝ) ∈ Icc 0 (c T) from ⟨s.coe_nonneg, by have := NNReal.coe_le_coe.2 hs; rwa [Real.coe_toNNReal _ hcT.le] at this⟩)
  have e1 : r.tip t.toNNReal = bmap (A 0) (C 0) a x := by
    rw [htip _ (by rw [Real.coe_toNNReal _ ht.1]; exact ht.2), Real.coe_toNNReal _ ht.1, hts, Real.toNNReal_coe, he, LP.reflectC_ofReal]; rfl
  have e0 : r.tip 0 = bmap (A 0) (C 0) a 0 := by
    rw [htip 0 (by simpa using hT.le), NNReal.coe_zero, hw.u_zero, Real.toNNReal_zero, hη.1, ← Complex.ofReal_zero, LP.reflectC_ofReal]; rfl
  refine ⟨bmap (A 0) (C 0) a x, bmap_circle hApos x, fun h => hx0.ne' (bmap_injective (C := C 0) (a := a) hApos ?_), fun _ => t.toNNReal, Subsingleton.strictMono _, fun _ => e1⟩
  rw [h, ← e0]; exact (tip_zero hA).symm

/-- **`FirstStep` holds.** -/
theorem firstStep : FirstStep := by
  intro q ρ μ w v hq hρ ha hv
  rcases hv with rfl | rfl
  · exact first_full μ w hq hρ ha
  · have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
    have h1 := N56_7Fin.ae_reflect (p := fun W => (Lv (fun t => -W t) 1).Nonempty) (μ := μ) (w := w) hq.1 hρ h0 (by
      rw [sub_zero]
      filter_upwards [first_full (-μ) (-w) hq hρ ha, N23_1Fin.ae_allGen (μ := -μ) (w := -w) hq.1 hρ (⟨by positivity, le_rfl⟩ : (2 * π) ∈ Icc 0 (2 * π))] with r h2 h3
      by_contra hn
      have h4 := lv_neg (N66_2Fin.allGen_neg h3) (not_nonempty_iff_eq_empty.1 hn)
      simp only [neg_neg] at h4
      exact h2.ne_empty h4)
    simpa only [neg_neg] using h1

end IGBlueprint.Lib.N56_6Fin
