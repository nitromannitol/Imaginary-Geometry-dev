import IGBlueprint.Lib.N4_5ZB
import IGBlueprint.Chordal
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Foundations.Loewner.Capacity
import QuantumZipper.Proofs.Loewner.CoreArc3b
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# Node 4.5, the frozen value: boundary limits of the forward map

Condition (b) of the flow data at a single real point: let `Φ` map `ℍ ∩ B(x, δ₀)` into the
exterior `ℍ \ K_s` of the hull of a generated stage. If `Φ → p` at `x` from `ℍ` with `p` off the
exterior, then `g_s ∘ Φ` has a real limit at `x` (`fwd_limit`).

The inverse `F_s = g_s⁻¹` extends continuously to `ℍ̄` (Leo's `IsLoewnerTraceLT.exists_extension`
for the driver frozen after a time past `s`), so the cluster set argument
`N4_5ZB.exists_limit` applies. Boundedness comes from the uniform bound
`CoreArc.norm_fwdMap_sub_le_uniform`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ZC

open QuantumZipper (fwdMap fwdMapInv fwdHull)

local notation "QH" => QuantumZipper.H
local notation "QHb" => QuantumZipper.Hbar

/-- **The boundary limit of the forward map** at time `0 < s < life` along a map into the
exterior, at a real point whose image is off the exterior. -/
theorem fwd_limit {a : IGBlueprint.Stage} (hgen : a.generated)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : ℝ≥0∞) < a.life) {Φ : ℂ → ℂ} {x δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hΦU : MapsTo Φ (QH ∩ ball (x : ℂ) δ₀) (QH \ fwdHull (fun r : ℝ => a.W r.toNNReal) s))
    (hΦc : ContinuousOn Φ (QH ∩ ball (x : ℂ) δ₀)) {p : ℂ}
    (hΦp : Tendsto Φ (𝓝[QH] (x : ℂ)) (𝓝 p))
    (hpU : p ∉ QH \ fwdHull (fun r : ℝ => a.W r.toNNReal) s) :
    ∃ v : ℝ, Tendsto (fun z => fwdMap (fun r : ℝ => a.W r.toNNReal) s (Φ z)) (𝓝[QH] (x : ℂ))
      (𝓝 (v : ℂ)) := by
  obtain ⟨t₂, hst₂, ht₂T⟩ := InteractingSLE.exists_real_btwn_of_lt hs
  have hs0' : (0 : ℝ) < s := hs0
  set W' := InteractingSLE.frozenDrive a.W t₂ with hW'def
  have hWc : Continuous a.W := by
    have := hW.comp NNReal.continuous_coe
    simpa [Function.comp_def] using this
  have hW'c : Continuous W' := InteractingSLE.continuous_frozenDrive hWc.continuousOn
  have hW'0 : W' 0 = 0 := by
    rw [hW'def, InteractingSLE.frozenDrive_zero (by linarith), hW0]
  have hagree : ∀ r ∈ Icc (0 : ℝ) t₂, (fun r : ℝ => a.W r.toNNReal) r = W' r :=
    fun r hr => (InteractingSLE.frozenDrive_eq hr).symm
  have hK : fwdHull (fun r : ℝ => a.W r.toNNReal) s = fwdHull W' s :=
    InteractingSLE.fwdHull_eq_of_eqOn s.2 hst₂ hagree
  have hmap : ∀ z, fwdMap (fun r : ℝ => a.W r.toNNReal) s z = fwdMap W' s z := fun z =>
    InteractingSLE.fwdMap_eq_of_eqOn s.2 fun r hr => hagree r ⟨hr.1, hr.2.trans hst₂.le⟩
  simp only [hmap]
  rw [hK] at hΦU hpU
  have hη := hgen.1.isLoewnerTraceLT ht₂T
  obtain ⟨F, hFeq, hFc, -⟩ := hη.exists_extension hW'c hW'0 s.2 hst₂
  have hcb := InteractingSLE.isConformalBijection_fwdMapInv hW'c hW'0 s.2
  -- a bound for `Φ` near `x`
  obtain ⟨δ₁, hδ₁, hδ₁Φ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hΦp 1 one_pos
  set δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hsub : QH ∩ ball (x : ℂ) δ ⊆ QH ∩ ball (x : ℂ) δ₀ := fun z hz =>
    ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) s)
    hW'c.continuousOn
  have hM' : ∀ t ∈ Icc (0 : ℝ) s, |W' t| ≤ M := fun t ht => by
    simpa [Real.norm_eq_abs] using hM t ht
  have hbd : ∀ z ∈ QH ∩ ball (x : ℂ) δ, ‖fwdMap W' s (Φ z)‖ ≤
      24 * M + 8 * Real.sqrt s + (‖p‖ + 1) := by
    intro z hz
    have h1 := QuantumZipper.CoreArc.norm_fwdMap_sub_le_uniform hW'c hW'0 hs0' hM'
      (hΦU (hsub hz))
    have h2 : dist (Φ z) p < 1 :=
      hδ₁Φ hz.1 (lt_of_lt_of_le (mem_ball.1 hz.2) (min_le_right _ _))
    have h3 : ‖Φ z‖ ≤ ‖p‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (Φ z) p
      rw [← dist_eq_norm] at this
      linarith
    calc ‖fwdMap W' s (Φ z)‖ = ‖(fwdMap W' s (Φ z) - Φ z) + Φ z‖ := by rw [sub_add_cancel]
      _ ≤ ‖fwdMap W' s (Φ z) - Φ z‖ + ‖Φ z‖ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h3
  refine IGBlueprint.Lib.N4_5ZB.exists_limit (F := F) (U := QH \ fwdHull W' s) hFc
    (hcb.1.congr hFeq) (hcb.2.injOn.congr hFeq.symm) (fun z hz => ?_)
    (QuantumZipper.FwdHolo.mapsTo_fwdMap hW'c s.2) (fun u hu => ?_) (fun z hz => ?_)
    (hΦU.mono_left hsub) (hΦc.mono hsub) hΦp hpU hδ hbd
  · rw [hFeq hz]; exact hcb.2.mapsTo hz
  · exact (hFeq (QuantumZipper.FwdHolo.mapsTo_fwdMap hW'c s.2 hu)).trans
      (QuantumZipper.RS.fwdMapInv_fwdMap hW'c hW'0 s.2 hu)
  · exact (QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW'c s.2 hz).continuousAt.continuousWithinAt

end IGBlueprint.Lib.N4_5ZC
