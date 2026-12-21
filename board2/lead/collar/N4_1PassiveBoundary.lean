import IGBlueprint.Lib.N4_1ActualTargetRate
import InteractingSLE.Foundations.Loewner.ConformalImageFullClearance

/-! The interior conjugation extends to the two live real buffer
endpoints by the unique limits of their forward flows. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem passive_boundary_conjugation {W V : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V)
    {T S a p : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) (ha : 0 < a) (hp : p ≠ a)
    {u v : ℝ → ℂ} (hu : IsForwardSol W (p : ℂ) T u)
    (hv : IsForwardSol V (Sec7.targetChangeReal a p : ℂ) S v)
    {M : ℂ → ℂ} (hM : ContinuousAt M (gmap W T p))
    (heq : ∀ z ∈ H \ fwdHull W T, gmap V S (Sec7.targetChange a z) = M (gmap W T z)) :
    gmap V S (Sec7.targetChangeReal a p : ℂ) = M (gmap W T p) := by
  have hpole : (a : ℂ) - (p : ℂ) ≠ 0 := sub_ne_zero.2 (fun h => hp (Complex.ofReal_injective h.symm))
  have hψ : ContinuousAt (Sec7.targetChange a) (p : ℂ) := by
    unfold Sec7.targetChange
    exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) hpole
  have hψlim : Tendsto (Sec7.targetChange a) (𝓝[H] (p : ℂ)) (𝓝[H] (Sec7.targetChangeReal a p : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · rw [← Sec7.targetChange_ofReal]
      exact hψ.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact Sec7.targetChange_mem_H ha hz
  have hlimW : Tendsto (gmap W T) (𝓝[H] (p : ℂ)) (𝓝 (gmap W T p)) := by
    have h := (tendsto_fwdMap_of_isForwardSol hW hT hu).add_const (W T : ℂ)
    rw [← fwdMap_eq_of_isForwardSol hW hu ⟨hT,le_rfl⟩] at h
    exact h
  have hlimV : Tendsto (gmap V S) (𝓝[H] (Sec7.targetChangeReal a p : ℂ))
      (𝓝 (gmap V S (Sec7.targetChangeReal a p : ℂ))) := by
    have h := (tendsto_fwdMap_of_isForwardSol hV hS hv).add_const (V S : ℂ)
    rw [← fwdMap_eq_of_isForwardSol hV hv ⟨hS,le_rfl⟩] at h
    exact h
  obtain ⟨δ,hδ,hlo⟩ := exists_two_mul_le_norm_of_isForwardSol hT hu
  have hevent : ∀ᶠ z in 𝓝[H] (p : ℂ), z ∈ H \ fwdHull W T := by
    have hc : Continuous (fun z : ℂ => ‖z-(p : ℂ)‖ * Real.exp (2/δ^2*T)) := by fun_prop
    have hlt : ∀ᶠ z : ℂ in 𝓝 (p : ℂ), ‖z-(p : ℂ)‖ * Real.exp (2/δ^2*T) < δ :=
      (hc.tendsto _).eventually (Iio_mem_nhds (by simpa using hδ))
    filter_upwards [hlt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzH
    exact ⟨hzH,not_mem_fwdHull_of_isForwardSol hW hu hδ hlo hzH hz⟩
  have : (𝓝[H] (p : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (closure_mono inter_subset_right (subset_closure_ball_inter_H (p : ℂ) 1 ⟨mem_ball_self one_pos,by simp [Hbar]⟩))
  exact tendsto_nhds_unique (hlimV.comp hψlim) ((hM.tendsto.comp hlimW).congr' (hevent.mono fun z hz => (heq z hz).symm))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.passive_boundary_conjugation
