import IGBlueprint.Lib.N24_3TransitionLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology

/-- Actual reciprocal chart transitions converge at moving interior
disk points when both physical prefixes converge in Hausdorff
distance. This supplies the interior pointwise part of the analytic
normal-family argument on a uniform reflected collar. -/
theorem reciprocal_transition_moving_interior
    {K L : ℕ→ Set ℂ} {K₀ L₀ : Set ℂ}
    {s t : ℕ→ℝ} {s₀ t₀ : ℝ}
    {f g : ℕ→ SphereMap} {f₀ g₀ : SphereMap} (H : Sph ≃ₜ Sph)
    (hK : ∀ n,(0:ℂ)∈K n) (hK₀ : (0:ℂ)∈K₀)
    (hL : ∀ n,(0:ℂ)∈L n) (hL₀ : (0:ℂ)∈L₀)
    (hKc : IsCompact K₀) (hLc : IsCompact L₀)
    (hf : ∀ n,reciprocalDisk (K n) (s n) (f n))
    (hg : ∀ n,reciprocalDisk (L n) (t n) (g n))
    (hf₀ : reciprocalDisk K₀ s₀ f₀) (hg₀ : reciprocalDisk L₀ t₀ g₀)
    (hKH : HConv K K₀) (hLH : HConv L L₀)
    {T : ℕ→ℂ→ℂ} {T₀ : ℂ→ℂ}
    (hTD : ∀ n,MapsTo (T n) D D) (hT₀D : MapsTo T₀ D D)
    (hEq : ∀ n z,z∈D→ g n (pt (T n z))=H (f n (pt z)))
    (hEq₀ : ∀ z∈D,g₀ (pt (T₀ z))=H (f₀ (pt z)))
    {z : ℕ→ℂ} {z₀ : ℂ} (hz : ∀ n,z n∈D) (hz₀ : z₀∈D)
    (hzz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n=>T n (z n)) atTop (𝓝 (T₀ z₀)) := by
  have hflim := tendstoLocallyUniformlyOn_recipChart hf hf₀ hK hK₀ hKc hKH
  have hglim := tendstoLocallyUniformlyOn_recipChart hg hg₀ hL hL₀ hLc hLH
  have hn (n : ℕ) : f n (pt (z n))≠pt 0 :=
    fun he=>unboundedComp_subset (K n) ((hf n).1.1.2.2.1.mapsTo (mem_image_of_mem pt (hz n))) ⟨0,hK n,he.symm⟩
  have hn₀ : f₀ (pt z₀)≠pt 0 :=
    fun he=>unboundedComp_subset K₀ (hf₀.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz₀)) ⟨0,hK₀,he.symm⟩
  have hfp : Tendsto (fun n=>f n (pt (z n))) atTop (𝓝 (f₀ (pt z₀))) := by
    have h := continuous_invPt.continuousAt.tendsto.comp (hflim.tendsto_comp ((differentiableOn_recipChart hf₀ hK₀).continuousOn z₀ hz₀) hz₀
      (tendsto_nhdsWithin_iff.2 ⟨hzz,Eventually.of_forall hz⟩))
    change Tendsto (fun n=>invert (pt (recipChart (f n) (z n)))) atTop (𝓝 (invert (pt (recipChart f₀ z₀)))) at h
    have he : (fun n=>invert (pt (recipChart (f n) (z n))))=fun n=>f n (pt (z n)) := by
      funext n
      rw [recipChart_apply,invert_pt_value_invert (hn n)]
    rwa [he,recipChart_apply,invert_pt_value_invert hn₀] at h
  have hP := (continuous_invert.comp H.continuous).continuousAt.tendsto.comp hfp
  have hfinite : invert (H (f₀ (pt z₀)))≠pole := by
    rw [←hEq₀ z₀ hz₀]
    intro he
    have he' : g₀ (pt (T₀ z₀))=pt 0 := by rw [←invert_invert (g₀ (pt (T₀ z₀))),he,invert_pole]
    exact unboundedComp_subset L₀ (hg₀.1.1.2.2.1.mapsTo (mem_image_of_mem pt (hT₀D hz₀))) ⟨0,hL₀,he'.symm⟩
  have hQ := (N4_5.continuousAt_value hfinite).tendsto.comp hP
  have himg : Tendsto (fun n=>recipChart (g n) (T n (z n))) atTop (𝓝 (recipChart g₀ (T₀ z₀))) := by
    change Tendsto (fun n=>value (invert (H (f n (pt (z n)))))) atTop
      (𝓝 (value (invert (H (f₀ (pt z₀)))))) at hQ
    have he : (fun n=>value (invert (H (f n (pt (z n))))))=
        fun n=>recipChart (g n) (T n (z n)) := by
      funext n
      rw [←hEq n (z n) (hz n),recipChart_apply]
    rwa [he,←hEq₀ z₀ hz₀] at hQ
  exact moving_conformal_inverse (fun n=>differentiableOn_recipChart (hg n) (hL n))
    (fun n=>injOn_recipChart (hg n) (hL n)) (injOn_recipChart hg₀ hL₀)
    hglim (fun n=>hTD n (hz n)) (hT₀D hz₀) himg

end IGBlueprint.Lib.N24_3
