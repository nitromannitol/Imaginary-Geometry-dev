import IGBlueprint.Lib.N30_1DiskBlockGeometry

/-! In a disk problem the regular bank of one simple block survives
further closed cuts at physical points with positive clearance from
those cuts. This gives the blockwise geometric induction. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1DiskCutGeometry

/-- A chosen disk face inherits all the regular banks of a simple
block that are away from the other closed cuts. -/
theorem exists_regular_banks_after_closed_cut {w : ℝ → ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hwD : arc w ⊆ closedBall (0 : ℂ) 1)
    {T A : Set ℂ} (hT : IsClosed T) (hA : IsComp ((D \ arc w) \ T) A) :
    ∃ E : Set ℂ, E.Finite ∧
      ∀ p ∈ frontier A ∩ arc w, p ∉ E → p ∉ T →
        ∀ {P : Set ℂ} {f : ℂ → ℂ} {x : ℂ},
          circularDomain P → x ∈ frontier P → ContinuousOn f P →
          ContinuousWithinAt f P x → MapsTo f P A → f x = p →
          ∃ G : ℂ ≃ₜ ℂ, G 0 = p ∧
            MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) ∧
            G '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in 𝓝[P] x, f z ∈ G '' (H ∩ D) := by
  obtain ⟨z,hz,rfl⟩ := hA
  let A := connectedComponentIn ((D \ arc w) \ T) z
  let B := connectedComponentIn (D \ arc w) z
  have hB : IsComp (D \ arc w) B := ⟨z,hz.1,rfl⟩
  have hA : IsComp ((D \ arc w) \ T) A := ⟨z,hz,rfl⟩
  have hAB : A ⊆ B := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hz) ((connectedComponentIn_subset _ _).trans sdiff_subset)
  obtain ⟨E,hE,hbank⟩ := N30_1DiskBlockGeometry.exists_regular_disk_banks hwc hwi hwD hB
  refine ⟨E,hE,fun p hp hpE hpT P f x hP hx hf hfx hfA hxp => ?_⟩
  have hpB : p ∈ frontier B := by
    refine ⟨closure_mono hAB (frontier_subset_closure hp.1),?_⟩
    exact fun h => (connectedComponentIn_subset _ _ (interior_subset h)).2 hp.2
  obtain ⟨G,hG0,hGd,hGs,hGapp⟩ := hbank p ⟨hpB,hp.2⟩ hpE hP hx hf hfx (hfA.mono_right hAB) hxp
  have hdiam : G '' (Complex.ofReal '' Ioo (-1) 1) ⊆ arcInt w := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact hGd (Ioo_subset_Icc_self hu)
  have : NeBot (𝓝[P] x) := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hx)
  exact N30_1DiskBoundaryBanks.exists_shrunk_approach_side hA hT hpT G hG0 hdiam
    (hGs.trans (SphereTopology.isComp_subset hB)) (hxp ▸ hfx.tendsto) hGapp
    (mem_of_superset self_mem_nhdsWithin hfA)

end IGBlueprint.Lib.N30_1DiskCutGeometry
