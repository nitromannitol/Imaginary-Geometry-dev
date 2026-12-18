import IGBlueprint.Lib.N30_1DiskBoundaryBanks

/-! For a simple closed-disk block, every circular source approach to
a nonexceptional bank can be represented by an ambient straightened
recorded subarc and an incident half-disk. This includes arbitrary
interior endpoints and repeated boundary circle contacts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1DiskBlockGeometry

/-- A simple disk block has a finite physical exceptional set in
each face, including boundary circle contacts. -/
theorem exists_regular_disk_banks {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) (hwD : arc w ⊆ closedBall (0 : ℂ) 1)
    {A : Set ℂ} (hA : IsComp (D \ arc w) A) :
    ∃ E : Set ℂ, E.Finite ∧
      ∀ p ∈ frontier A ∩ arc w, p ∉ E →
        ∀ {P : Set ℂ} {f : ℂ → ℂ} {x : ℂ},
          circularDomain P → x ∈ frontier P → ContinuousOn f P →
          ContinuousWithinAt f P x → MapsTo f P A → f x = p →
          ∃ G : ℂ ≃ₜ ℂ, G 0 = p ∧
            MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) ∧
            G '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in 𝓝[P] x, f z ∈ G '' (H ∩ D) := by
  obtain ⟨B,hB,hbanks⟩ := N30_1DiskBoundaryBanks.exists_boundary_banks hwc hwi hwD hA
  let E := B ∪ {w 0,w 1}
  have hE : E.Finite := hB.union (finite_insert.mpr (finite_singleton _))
  refine ⟨E,hE,fun p hp hpE P f x hP hx hf hfx hfA hxp => ?_⟩
  by_cases hpD : p ∈ D
  · have hw : IsArcFrom w (w 0) (w 1) := ⟨hwc,hwi,rfl,rfl⟩
    have hpInt := (hw.mem_arc hp.2).resolve_right (fun h => hpE (Or.inr h))
    obtain ⟨G,hG0,hGd,hGs,hGapp⟩ := N30_1LocalBank.exists_isolated_bank hA hP hx hf hfx hfA
      hwc hwi (hxp.symm ▸ hpInt) isOpen_ball (hxp.symm ▸ hpD)
      subset_rfl (fun _ _ => Iff.rfl)
    exact ⟨G,hG0.trans hxp,hGd,hGs,hGapp⟩
  · have hpS : p ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hwD hp.2))
        (le_of_not_gt (fun h => hpD (mem_ball_zero_iff.2 h))))
    obtain ⟨G,hG0,hGd,hGs,hGapp⟩ := hbanks p ⟨hp,hpS⟩ (fun h => hpE (Or.inl h))
    have hlim : Tendsto f (𝓝[P] x) (𝓝[A] p) := by
      rw [nhdsWithin,← hxp]
      exact le_inf hfx.tendsto (le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin hfA)))
    exact ⟨G,hG0,hGd,hGs,hlim hGapp⟩

end IGBlueprint.Lib.N30_1DiskBlockGeometry
