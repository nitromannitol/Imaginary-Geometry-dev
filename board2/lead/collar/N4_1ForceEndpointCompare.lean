import IGBlueprint.Lib.N4_1RealEndpointFlow
import IGBlueprint.Lib.N4_1CollarForceOrder
import InteractingSLE.Spec.ZhanGT4.D9Clear

/-! The real flow at a surviving buffer point bounds all force paths
on its bank, including previously collided points. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Complex
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem right_force_endpoint_compare {W v : ℝ → ℝ} (hW : Continuous W) {T p : ℝ} (hT : 0 ≤ T)
    (hp : W 0 < p) {u : ℝ → ℂ} (hu : IsForwardSol W (p : ℂ) T u)
    (hv : ContinuousOn v (Icc 0 T)) (hvi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T)
    (hve : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, 2/(v s-W s))
    (hvw : ∀ᵐ t : ℝ, t ∈ Icc 0 T → W t < v t) :
    (∀ t ∈ Icc 0 T, v 0 ≤ p → v t ≤ (gmap W t p).re) ∧
    (∀ t ∈ Icc 0 T, p ≤ v 0 → (gmap W t p).re ≤ v t) ∧
    ∃ δ > 0, ∀ t ∈ Icc 0 T, p ≤ v 0 → δ ≤ v t-W t := by
  let g := fun t => (gmap W t p).re
  obtain ⟨hgc,-,hgi,hge⟩ := real_endpoint_flow hW hT hu
  have hg0 : g 0 = p := by simpa using hge 0 ⟨le_rfl,hT⟩
  have hge' : ∀ t ∈ Icc 0 T, g t = g 0 + ∫ s in (0 : ℝ)..t, 2/(g s-W s) := by
    rw [hg0]; exact hge
  have hgap : ∀ t ∈ Icc 0 T, W t < g t := by
    intro t ht
    change W t < (fwdMap W t p + (W t : ℂ)).re
    rw [fwdMap_eq_of_isForwardSol hW hu ht,add_re,ofReal_re]
    linarith [QuantumZipper.re_pos_isForwardSol_real hW hT hu hp t ht]
  have hhi : ∀ t ∈ Icc 0 T, v 0 ≤ p → v t ≤ g t := fun t ht h =>
    right_force_order_on_interval hT hgc hv (show v 0 ≤ g 0 by rwa [hg0]) hgi hvi hge' hve (ae_of_all _ hgap) t ht
  have hlo : ∀ t ∈ Icc 0 T, p ≤ v 0 → g t ≤ v t := fun t ht h =>
    right_force_order_on_interval hT hv hgc (show g 0 ≤ v 0 by rwa [hg0]) hvi hgi hve hge' hvw t ht
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) (hgc.sub hW.continuousOn)
  exact ⟨hhi,hlo,g t-W t,sub_pos.2 (hgap t ht),fun s hs h => (hmin hs).trans (sub_le_sub_right (hlo s hs h) _)⟩

theorem left_force_endpoint_compare {W v : ℝ → ℝ} (hW : Continuous W) {T p : ℝ} (hT : 0 ≤ T)
    (hp : p < W 0) {u : ℝ → ℂ} (hu : IsForwardSol W (p : ℂ) T u)
    (hv : ContinuousOn v (Icc 0 T)) (hvi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T)
    (hve : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, 2/(v s-W s))
    (hvw : ∀ᵐ t : ℝ, t ∈ Icc 0 T → v t < W t) :
    (∀ t ∈ Icc 0 T, p ≤ v 0 → (gmap W t p).re ≤ v t) ∧
    (∀ t ∈ Icc 0 T, v 0 ≤ p → v t ≤ (gmap W t p).re) ∧
    ∃ δ > 0, ∀ t ∈ Icc 0 T, v 0 ≤ p → δ ≤ W t-v t := by
  let g := fun t => (gmap W t p).re
  obtain ⟨hgc,-,hgi,hge⟩ := real_endpoint_flow hW hT hu
  have hg0 : g 0 = p := by simpa using hge 0 ⟨le_rfl,hT⟩
  have hge' : ∀ t ∈ Icc 0 T, g t = g 0 + ∫ s in (0 : ℝ)..t, 2/(g s-W s) := by
    rw [hg0]; exact hge
  have hgap : ∀ t ∈ Icc 0 T, g t < W t := by
    intro t ht
    change (fwdMap W t p + (W t : ℂ)).re < W t
    rw [fwdMap_eq_of_isForwardSol hW hu ht,add_re,ofReal_re]
    linarith [QuantumZipper.re_neg_isForwardSol_real hW hT hu hp t ht]
  have hlo : ∀ t ∈ Icc 0 T, p ≤ v 0 → g t ≤ v t := fun t ht h =>
    left_force_order_on_interval hT hv hgc (show g 0 ≤ v 0 by rwa [hg0]) hvi hgi hve hge' (ae_of_all _ hgap) t ht
  have hhi : ∀ t ∈ Icc 0 T, v 0 ≤ p → v t ≤ g t := fun t ht h =>
    left_force_order_on_interval hT hgc hv (show v 0 ≤ g 0 by rwa [hg0]) hgi hvi hge' hve hvw t ht
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) (hW.continuousOn.sub hgc)
  exact ⟨hlo,hhi,W t-g t,sub_pos.2 (hgap t ht),fun s hs h => (hmin hs).trans (sub_le_sub_left (hhi s hs h) _)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.right_force_endpoint_compare
#print axioms IGBlueprint.Lib.N4_1.left_force_endpoint_compare
