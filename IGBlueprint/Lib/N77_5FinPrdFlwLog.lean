import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N79_1RingEdge
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N7_3FinTrav

/-!
# 77.5, the law given the first path: no loop in a disk

`no_loop`: a piece of a lifted path whose projection stays in a disk without 0 and the pole does not come back to the same point of
the sphere, because the disk has a logarithm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib

/-- **A logarithm on the disk.** -/
theorem disk_log {U : Region} {f : SphereMap} (hf : IsUniformization f half U) (h0 : pt 0 ∉ U) (hp : pole ∉ U) :
    ∃ Λ : ℂ → ℂ, ContinuousOn Λ {z | pt z ∈ U} ∧ ∀ z, pt z ∈ U → Complex.exp (Λ z) = z := by
  have hval : ∀ w ∈ H, pt (value (f (pt w))) = f (pt w) := by
    intro w hw
    have h1 : f (pt w) ≠ pole := fun e => hp (e ▸ hf.2.2.1.mapsTo ⟨w, hw, rfl⟩)
    exact N14_2Fin.pt_value_eq h1
  have hvc : ContinuousOn (fun w => value (f (pt w))) H := by
    intro w hw
    have h1 : f (pt w) ≠ pole := fun e => hp (e ▸ hf.2.2.1.mapsTo ⟨w, hw, rfl⟩)
    have h2 : ContinuousWithinAt (fun w => f (pt w)) H w :=
      (hf.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun w hw => ⟨w, hw, rfl⟩) w hw
    have h3 : ContinuousWithinAt (fun w => pt (value (f (pt w)))) H w := h2.congr hval (hval w hw)
    exact OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 h3
  have hne : ∀ w ∈ H, value (f (pt w)) ≠ 0 := by
    intro w hw e
    have := hval w hw
    rw [e] at this
    exact h0 (this ▸ hf.2.2.1.mapsTo ⟨w, hw, rfl⟩)
  obtain ⟨L, hL, hLe⟩ := N79_1RingEdge.exists_log (convex_halfSpace_im_gt 0) N1_1.isOpen_H ⟨Complex.I, by simp⟩ hvc hne
  choose! ψ hψ hψe using fun (z : ℂ) (hz : pt z ∈ U) => (show ∃ w ∈ H, f (pt w) = pt z by
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hf.2.2.1.surjOn hz
    exact ⟨w, hw, e⟩)
  have hψc : ContinuousOn ψ {z | pt z ∈ U} := by
    rw [_root_.continuousOn_iff']
    intro O hO
    refine ⟨pt ⁻¹' (f '' (pt '' (O ∩ H))), (N36_2Fin.open_img hf hp (hO.inter N1_1.isOpen_H) inter_subset_right).preimage OnePoint.continuous_coe, ?_⟩
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, ⟨ψ z, ⟨h1, hψ z h2⟩, rfl⟩, hψe z h2⟩, h2⟩
    · rintro ⟨⟨_, ⟨w, ⟨h1, h2⟩, rfl⟩, e⟩, h3⟩
      refine ⟨?_, h3⟩
      have : pt w = pt (ψ z) := hf.2.2.1.injOn ⟨w, h2, rfl⟩ ⟨_, hψ z h3, rfl⟩ (e.trans (hψe z h3).symm)
      show ψ z ∈ O
      rwa [← OnePoint.coe_injective this]
  refine ⟨L ∘ ψ, hL.comp hψc hψ, fun z hz => ?_⟩
  rw [Function.comp_apply, hLe _ (hψ z hz)]
  exact OnePoint.coe_injective ((hval _ (hψ z hz)).trans (hψe z hz))

/-- **No loop in a disk.** -/
theorem no_loop {U : Region} {f : SphereMap} (hf : IsUniformization f half U) (h0 : pt 0 ∉ U) (hp : pole ∉ U) {γ : ℝ → ℂ} (hγ : Continuous γ)
    {s t : ℝ} (hst : s ≤ t) (hU : ∀ r ∈ Icc s t, pt (Complex.exp (γ r)) ∈ U) (he : Complex.exp (γ s) = Complex.exp (γ t)) : γ s = γ t := by
  obtain ⟨Λ, hΛ, hΛe⟩ := disk_log hf h0 hp
  have hk : ContinuousOn (fun r => γ r - Λ (Complex.exp (γ r))) (Icc s t) :=
    hγ.continuousOn.sub (hΛ.comp (Complex.continuous_exp.comp hγ).continuousOn hU)
  have h1 : MapsTo (fun r => γ r - Λ (Complex.exp (γ r))) (Icc s t) (range fun n : ℤ => (n * (2 * π * Complex.I) : ℂ)) := by
    intro r hr
    have h2 : Complex.exp (γ r) = Complex.exp (Λ (Complex.exp (γ r))) := (hΛe _ (hU r hr)).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    exact ⟨n, (by linear_combination -hn : (n * (2 * π * Complex.I) : ℂ) = _)⟩
  have h3 := (countable_range fun n : ℤ => (n * (2 * π * Complex.I) : ℂ)).isTotallyDisconnected _ h1.image_subset (isPreconnected_Icc.image _ hk)
  have h4 := h3 ⟨s, ⟨le_rfl, hst⟩, rfl⟩ ⟨t, ⟨hst, le_rfl⟩, rfl⟩
  dsimp only at h4
  rw [he] at h4
  exact sub_left_injective h4

end IGBlueprint.Lib.N77_5FinPrd.Flw
