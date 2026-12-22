import IGBlueprint.Lib.N17_2Rev

/-!
# Node 13.1: a chord chart with single ends is unique up to a dilation

`chord_unique`: if the two marked points of a chord chart `g` have only one preimage each, then every
chord chart of the same region with the same marked points is `g` after a dilation. The charts are not
assumed to be injective on the boundary (a slit chart is not).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology MeasureTheory

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint
open IGBlueprint.Lib.N17_2Chart (mem_half pt_value pole_mem pt_zero_mem aff aff_pt continuous_aff
  mapsTo_aff dilation_eq)
open SupercriticalConformalCovariance (IsConformalBijection)

section Chart

variable {f : SphereMap} {U : Region} {x y : Sph}

theorem cc_ne_pole (hU : pole ∉ U) (hf : ChordChart f U x y) {z : ℂ} (hz : 0 < z.im) :
    f (pt z) ≠ pole := fun h => by
  have hm := hf.1.1.2.2.1.mapsTo (mem_half.2 hz)
  rw [h] at hm
  exact hU hm

theorem cc_pt (hU : pole ∉ U) (hf : ChordChart f U x y) {z : ℂ} (hz : 0 < z.im) :
    f (pt z) = pt (localCoord f z) :=
  (pt_value (cc_ne_pole hU hf hz)).symm

theorem cc_conformal (hU : pole ∉ U) (hf : ChordChart f U x y) :
    IsConformalBijection (localCoord f) QuantumZipper.H {w | pt w ∈ U} := by
  have hbij := hf.1.1.2.2.1
  refine ⟨fun z hz => (hf.1.1.2.2.2.2 z (mem_half.2 hz)
    (cc_ne_pole hU hf hz)).differentiableWithinAt, ?_, ?_, ?_⟩
  · intro z hz
    show pt (localCoord f z) ∈ U
    rw [← cc_pt hU hf hz]
    exact hbij.mapsTo (mem_half.2 hz)
  · intro z₁ h₁ z₂ h₂ h
    have h' : f (pt z₁) = f (pt z₂) := by rw [cc_pt hU hf h₁, cc_pt hU hf h₂, h]
    exact OnePoint.coe_injective (hbij.injOn (mem_half.2 h₁) (mem_half.2 h₂) h')
  · intro w hw
    obtain ⟨p, hp, hpw⟩ := hbij.surjOn hw
    obtain ⟨z, hz, rfl⟩ := hp
    refine ⟨z, hz, ?_⟩
    show value (f (pt z)) = w
    rw [hpw]
    rfl

theorem cc_tendsto (hf : ChordChart f U x y) :
    Tendsto (fun z => f (pt z)) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 y) := by
  have h1 : Tendsto pt (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
      exact h.mono_left inf_le_left
    · filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact subset_closure (mem_half.2 hz)
  have h2 := (hf.1.2 pole pole_mem).tendsto.comp h1
  rw [hf.2.2] at h2
  exact h2

end Chart

/-- **A chord chart whose ends have single preimages is unique up to a dilation.** -/
theorem chord_unique {f g : SphereMap} {U : Region} {x y : Sph} (hU : pole ∉ U)
    (hf : ChordChart f U x y) (hg : ChordChart g U x y)
    (h0 : ∀ p ∈ closure half, g p = x → p = pt 0) (h1 : ∀ p ∈ closure half, g p = y → p = pole) :
    ∃ a : ℝ, 0 < a ∧ EqOn f (g ∘ aff a 0) (closure half) := by
  have hF := cc_conformal hU hf
  have hG := cc_conformal hU hg
  set θ := Function.invFunOn (localCoord g) QuantumZipper.H ∘ localCoord f with hθ
  have hθc : IsConformalBijection θ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp
      (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hG) hF
  have hGθ : ∀ z ∈ QuantumZipper.H, localCoord g (θ z) = localCoord f z := fun z hz =>
    (Function.invFunOn_pos (hG.2.surjOn (hF.2.mapsTo hz))).2
  have key : ∀ z ∈ QuantumZipper.H, g (pt (θ z)) = f (pt z) := fun z hz => by
    rw [cc_pt hU hg (hθc.2.mapsTo hz), cc_pt hU hf hz]
    exact congrArg pt (hGθ z hz)
  have hinf : Tendsto θ (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (cobounded ℂ) := by
    have hcob : comap pt (𝓝 pole) = cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.comap_coe_nhds_infty
    refine (tendsto_comap_iff.2 ?_).mono_right hcob.le
    apply tendsto_nhds_of_unique_mapClusterPt
    intro q hq
    have hmap : map (pt ∘ θ) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) ≤ 𝓟 half := by
      refine tendsto_principal.2 ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact mem_half.2 (hθc.2.mapsTo hz)
    have hqc : q ∈ closure half := mem_closure_iff_clusterPt.2 (ClusterPt.mono hq hmap)
    have hlim : Tendsto (g ∘ (pt ∘ θ)) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 y) := by
      refine (cc_tendsto hf).congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact (key z hz).symm
    have hcl : MapClusterPt (g q) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (g ∘ (pt ∘ θ)) := by
      refine MapClusterPt.tendsto_comp' ?_ hq
      refine (hg.1.2 q hqc).tendsto.mono_left ?_
      exact inf_le_inf_left _ (hmap.trans (principal_mono.2 subset_closure))
    exact h1 q hqc (eq_of_nhds_neBot (ClusterPt.mono hcl hlim))
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hθc hinf
  have hEq : EqOn f (g ∘ aff a b) half := by
    rintro _ ⟨z, hz, rfl⟩
    show f (pt z) = g (aff a b (pt z))
    rw [aff_pt, ← hab z hz, key z hz]
  have hEqc : EqOn f (g ∘ aff a b) (closure half) :=
    hEq.of_subset_closure hf.1.2 (hg.1.2.comp (continuous_aff ha b).continuousOn
      (mapsTo_aff ha b)) subset_closure subset_rfl
  have hb : b = 0 := by
    have h2 := h0 _ (mapsTo_aff ha b pt_zero_mem) ((hEqc pt_zero_mem).symm.trans hf.2.1)
    rw [aff_pt] at h2
    have h3 : (a : ℂ) * 0 + b = 0 := OnePoint.coe_injective h2
    simpa using h3
  subst hb
  exact ⟨a, ha, hEqc⟩

end IGBlueprint.Lib.N13_1Fin
