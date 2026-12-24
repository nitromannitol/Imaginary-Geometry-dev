import IGBlueprint.Lib.N78_MzoWal
import IGBlueprint.Lib.N78_MvrLnd
import IGBlueprint.Lib.N27_5BankRay

/-!
# Node 78.1, `PoleFarStep`: a chart with a wall

The image of a chart with a wall lies in the exterior of every past of the ray (`out_wall`): the ray stays inside the half-plane. `fe_far`: the chart of the
exterior reaches far.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N78_Mvr IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {f : ℂ → ℂ} {s' t' w₀ : ℝ} {e : PlaneRay} {q : ℝ}

theorem out_wall (hz : z ∈ H) (h' : Cht z γ f s' t') (hw : w₀ ∈ Ioo s' t') (hi : (f w₀).im = 0) {u : ℝ} (hu : u ∈ Alive (around hWin z) γ) :
    Out z γ f u := by
  have hP := path_of_fine h'.fine
  have hzi : 0 < z.im := hz
  set B : Set ℂ := {w : ℂ | w.im ≤ -z.im} with hB
  have hBp : ∀ w ∈ B, w ∉ past z γ u := by
    rintro w hw (rfl | ⟨v, hv, rfl⟩)
    · have : (0 : ℂ).im ≤ -z.im := hw
      rw [Complex.zero_im] at this; linarith
    · have h1 : (N43_1Fin.pos hWin z γ v - z).im ≤ -z.im := hw
      have h2 : 0 < (N43_1Fin.pos hWin z γ v).im := hP.maps (N28_2Fin.low_alive hu hv)
      rw [Complex.sub_im] at h1; linarith
  have hBc : IsPreconnected B := (convex_halfSpace_im_le (-z.im)).isPreconnected
  have hw0 : f w₀ - z ∈ B := by show (f w₀ - z).im ≤ _; rw [Complex.sub_im, hi, zero_sub]
  have hK : IsPreconnected (insert (w₀ : ℂ) QH) := N29_7Fin.convex_H.isPreconnected.subset_closure (subset_insert _ _)
    (insert_subset (H_mem_closure (by simp)) subset_closure)
  have hI : IsPreconnected ((fun y => f y - z) '' insert (w₀ : ℂ) QH) := hK.image _ ((h'.cont.mono (insert_sub hw)).sub continuousOn_const)
  have hU : IsPreconnected (((fun y => f y - z) '' insert (w₀ : ℂ) QH) ∪ B) :=
    IsPreconnected.union (f w₀ - z) ⟨w₀, mem_insert _ _, rfl⟩ hw0 hI hBc
  have hsub : ((fun y => f y - z) '' insert (w₀ : ℂ) QH) ∪ B ⊆ (past z γ u)ᶜ := by
    rintro w (⟨y, hy, rfl⟩ | hw')
    · rcases hy with rfl | hy
      · exact hBp _ hw0
      · exact h'.off_past hu hy
    · exact hBp _ hw'
  intro y hy
  refine N27_5.mem_unboundedComp_of_unbounded fun hb => ?_
  have h1 := hU.subset_connectedComponentIn (Or.inl ⟨y, mem_insert_of_mem _ hy, rfl⟩) hsub
  obtain ⟨R, hR⟩ := (hb.subset (subset_union_right.trans h1)).exists_norm_le
  have h2 := hR (((-(|R| + 1 + z.im) : ℝ) : ℂ) * I) (by show (_ : ℂ).im ≤ _; simp; linarith [abs_nonneg R])
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg] at h2
  have h3 := le_abs_self (|R| + 1 + z.im)
  linarith [le_abs_self R]

theorem fe_far (he : Fine e) (z : ℂ) (R : ℝ) : ∃ y ∈ QH, R < ‖cexp (Psi e q y) + z‖ := by
  obtain ⟨R₀, h0, h1⟩ := Psi_infty he.gen q (ε := 1) one_pos
  set M := max R₀ (Real.log (|R| + ‖z‖ + 1) + 1 - q) with hM
  have hM0 : 0 < M := h0.trans_le (le_max_left _ _)
  have him : (((M : ℝ) : ℂ) * I).im = M := by simp
  refine ⟨((M : ℝ) : ℂ) * I, by show 0 < (((M : ℝ) : ℂ) * I).im; rw [him]; exact hM0, ?_⟩
  have h2 := h1 (((M : ℝ) : ℂ) * I) (by rw [him]; exact le_max_left _ _)
  have h3 := (Complex.abs_re_le_norm _).trans h2
  have h4 : (Psi e q (((M : ℝ) : ℂ) * I) - (q - I * (((M : ℝ) : ℂ) * I))).re = (Psi e q (((M : ℝ) : ℂ) * I)).re - (q + M) := by
    rw [show I * (((M : ℝ) : ℂ) * I) = ((M : ℝ) : ℂ) * (I * I) by ring, Complex.I_mul_I]; simp
  rw [h4] at h3
  have h5 := (abs_le.1 h3).1
  have hp : 0 < |R| + ‖z‖ + 1 := by positivity
  have h6 : |R| + ‖z‖ + 1 ≤ ‖cexp (Psi e q (((M : ℝ) : ℂ) * I))‖ := by
    rw [Complex.norm_exp, ← Real.log_le_iff_le_exp hp]
    linarith [le_max_right R₀ (Real.log (|R| + ‖z‖ + 1) + 1 - q)]
  have h7 := norm_sub_le (cexp (Psi e q (((M : ℝ) : ℂ) * I)) + z) z
  rw [add_sub_cancel_right] at h7
  linarith [le_abs_self R]

/-- The past is bounded. -/
theorem past_bdd (he : Fine e) (hR : Reads hWin z γ e q) {u : ℝ} (hu : u ≤ q) : ∃ R, ∀ v ≤ u, ‖N43_1Fin.pos hWin z γ v‖ ≤ R := by
  obtain ⟨R, h1⟩ := (N28_1Fin.isCompact_trace he.gen u).isBounded.exists_norm_le
  refine ⟨R + ‖z‖, fun v hv => ?_⟩
  rw [pos_plane he hR (hv.trans hu)]
  exact (norm_add_le _ _).trans (by linarith [h1 (e.η v) (Or.inr ⟨v, hv, rfl⟩)])

end IGBlueprint.Lib.N78_Mzo
