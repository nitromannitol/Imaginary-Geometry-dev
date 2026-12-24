import IGBlueprint.Lib.G19Time
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N27_5BankRay
import IGBlueprint.Lib.N28_2P4Stage
import IGBlueprint.Seeds

/-!
The loss time of a connected set for a generated plane ray: before it the set lies in the exterior of the trace, and
the points of the trace on the closure of the set are already on the trace at that time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.G19

open IGBlueprint

theorem loss_ray {a : PlaneRay} (he : a.generated) {W : Set ℂ} (hW : IsPreconnected W)
    (hne : W.Nonempty) {u : ℝ} (hWu : W ⊆ (a.trace u)ᶜ) :
    ∃ T ≤ u, (∀ t < T, W ⊆ a.exterior t) ∧ closure W ∩ a.trace u ⊆ a.trace T := by
  have hc : Continuous a.η := Lib.N24_5.continuous_η_of_generated he
  have h0 : Tendsto a.η atBot (𝓝 0) := (he 0).1
  refine loss_time (E := fun t => a.exterior t) hc h0
    (fun t => Lib.N21_3.isClosed_trace a t h0 hc.continuousOn) ?_ ?_ ?_ ?_ hW hne hWu
  · intro t s h z hz
    have hsub : pt '' a.trace t ⊆ pt '' a.trace s :=
      image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 h)))
    exact connectedComponentIn_mono _ (compl_subset_compl.2 hsub) hz
  · intro t C hC hCt ⟨x, hxC, hxE⟩ y hy
    have hsub : pt '' C ⊆ (pt '' a.trace t)ᶜ := by
      rintro _ ⟨c, hc', rfl⟩ ⟨d, hd, hdc⟩
      exact hCt hc' (OnePoint.coe_injective hdc ▸ hd)
    have h := (hC.image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem pt hxC) hsub
    have hE : pt x ∈ connectedComponentIn (pt '' a.trace t)ᶜ pole := hxE
    rw [← connectedComponentIn_eq hE] at h
    exact h (mem_image_of_mem pt hy)
  · intro t r hr htr w hw
    refine Lib.N27_5.mem_unboundedComp_of_unbounded fun hb => ?_
    have hw0 : 0 < ‖w‖ := hr.trans hw
    have hcont : Continuous fun s : ℝ => (s:ℂ) * w := by fun_prop
    have hL : (fun s : ℝ => (s:ℂ) * w) '' Ici 1 ⊆ connectedComponentIn (a.trace t)ᶜ w := by
      refine IsPreconnected.subset_connectedComponentIn (isPreconnected_Ici.image _ hcont.continuousOn)
        ⟨1, self_mem_Ici, by simp⟩ ?_
      rintro _ ⟨s, hs, rfl⟩ h
      have h1 := htr h
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hs)] at h1
      have : ‖w‖ ≤ s * ‖w‖ := le_mul_of_one_le_left (norm_nonneg _) hs
      linarith
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hL)
    have h1 := hC _ ⟨max 1 (C / ‖w‖ + 1), le_max_left (1:ℝ) _, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h1
    have h2 : (C / ‖w‖ + 1) * ‖w‖ ≤ C :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw0.le) h1
    rw [add_mul, div_mul_cancel₀ _ hw0.ne', one_mul] at h2
    linarith
  · intro t s hts
    have h := Lib.N28_2P4.eta_mem_closure_domain he hts
    have ho : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
    show a.η s ∈ closure (pt ⁻¹' a.domain t)
    rw [← ho.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
    exact h

end IGBlueprint.Lib.G19
