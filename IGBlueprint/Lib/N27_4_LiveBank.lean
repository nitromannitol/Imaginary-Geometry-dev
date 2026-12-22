import IGBlueprint.Geometry

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N27_4

/-- The unbounded component of `ℍ \ closure K` sees only the live side of a compact
half chart: `E` is the closed half chart, `U` its open live part, `R` the disk inverse. -/
theorem live_of_compact_bank {K E U : Set ℂ} {F R : ℂ → ℂ}
    (hE : IsCompact E) (hF : ContinuousOn F E)
    (hUE : U ⊆ E) (hop : IsOpen (F '' U)) (hR : ContinuousOn R H)
    (hbank : ∀ z ∈ H, ∀ v ∈ E, R z = F v → v ∉ U → z ∈ closure K)
    (hfar : Bornology.IsBounded {z ∈ H | R z ∉ F '' U}) :
    ∀ z ∈ H, z ∉ closure K →
      ¬ Bornology.IsBounded (connectedComponentIn (H \ closure K) z) →
      R z ∈ F '' U := by
  intro z hz hzK hunb
  set C := connectedComponentIn (H \ closure K) z with hC
  have hCsub : C ⊆ H \ closure K := connectedComponentIn_subset _ _
  have hzC : z ∈ C := mem_connectedComponentIn ⟨hz, hzK⟩
  have hH : IsOpen H := QuantumZipper.isOpen_H
  have hV : IsOpen (H ∩ R ⁻¹' (F '' U)) := hR.isOpen_inter_preimage hH hop
  have hW : IsOpen (H ∩ R ⁻¹' (F '' E)ᶜ) :=
    hR.isOpen_inter_preimage hH (hE.image_of_continuousOn hF).isClosed.isOpen_compl
  have hdisj : Disjoint (H ∩ R ⁻¹' (F '' E)ᶜ) (H ∩ R ⁻¹' (F '' U)) := by
    rw [Set.disjoint_left]
    rintro w hw hw'
    exact hw.2 (image_mono hUE hw'.2)
  have hcover : C ⊆ (H ∩ R ⁻¹' (F '' E)ᶜ) ∪ (H ∩ R ⁻¹' (F '' U)) := by
    intro w hw
    have hwH := (hCsub hw).1
    by_cases hwU : R w ∈ F '' U
    · exact Or.inr ⟨hwH, hwU⟩
    refine Or.inl ⟨hwH, ?_⟩
    rintro ⟨v, hv, hvw⟩
    refine (hCsub hw).2 (hbank w hwH v hv hvw.symm ?_)
    intro hvU
    exact hwU ⟨v, hvU, hvw⟩
  by_contra hzU
  have hzW : z ∈ H ∩ R ⁻¹' (F '' E)ᶜ :=
    (hcover hzC).resolve_right (fun h => hzU h.2)
  have hsub : C ⊆ H ∩ R ⁻¹' (F '' E)ᶜ :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hW hV hdisj hcover
      ⟨z, hzC, hzW⟩
  refine hunb (hfar.subset fun w hw => ⟨(hsub hw).1, fun h => ?_⟩)
  exact (hsub hw).2 (image_mono hUE h)

end IGBlueprint.Lib.N27_4
