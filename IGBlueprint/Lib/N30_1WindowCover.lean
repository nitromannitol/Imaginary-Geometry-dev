import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N30_1Puncture

/-! Smooth window boundary curves and simple traces give exactly the finite punctured covers
needed by the circular-chart fiber argument. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N30_1WindowCover

/-- The union of the window boundary and finitely many simple arcs is closed. Removing any
one point leaves a finite union of preconnected sets. -/
theorem closed_punctured_window_cover {V : Window} (hV : smoothBoundary V)
    {n : ℕ} (w : Fin n → ℝ → Sph) (hwc : ∀ i, ContinuousOn (w i) (Icc 0 1))
    (hwi : ∀ i, InjOn (w i) (Icc 0 1)) :
    let L := pt '' frontier (points V) ∪ ⋃ i, w i '' Icc 0 1
    IsClosed L ∧ ∀ p : Sph, ∃ T : Set Region,
      T.Finite ∧ (∀ C ∈ T, IsPreconnected C) ∧ L \ {p} = ⋃₀ T := by
  obtain ⟨l, g, hVeq, -, hgs⟩ := hV
  let q : Fin l → ℝ → Sph := fun i => pt ∘ g i
  let K : Fin l ⊕ Fin n → Region := Sum.elim (fun i => range (q i))
    (fun i => w i '' Icc 0 1)
  let L := pt '' frontier (points V) ∪ ⋃ i, w i '' Icc 0 1
  have hEq : L = ⋃ i, K i := by
    rw [iUnion_sumElim]
    change pt '' frontier (points V) ∪ _ = (⋃ i, range (q i)) ∪ _
    simp only [hVeq, image_iUnion, ← range_comp, q]
  have hT : 0 < fullTurn := Real.two_pi_pos
  have hqc (i : Fin l) : Continuous (q i) := OnePoint.continuous_coe.comp (hgs i).1.continuous
  have hqp (i : Fin l) : Function.Periodic (q i) fullTurn :=
    fun t => congrArg pt ((hgs i).2.1 t)
  have hqi (i : Fin l) : InjOn (q i) (Ico 0 fullTurn) :=
    OnePoint.coe_injective.comp_injOn (hgs i).2.2.2
  have hKc : ∀ i, IsClosed (K i) := by
    rintro (i | i)
    · change IsClosed (range (q i))
      rw [← (hqp i).image_uIcc hT.ne' 0, zero_add, uIcc_of_le hT.le]
      exact (isCompact_Icc.image (hqc i)).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (hwc i)).isClosed
  have hclosed : IsClosed L := hEq.symm ▸ isClosed_iUnion_of_finite hKc
  refine ⟨hclosed, fun p => ?_⟩
  have hpieces : ∀ i, ∃ A B : Region, IsPreconnected A ∧ IsPreconnected B ∧
      K i \ {p} = A ∪ B := by
    rintro (i | i)
    · exact N30_1Puncture.periodic_range_sdiff_singleton hT (hqc i) (hqp i) (hqi i) p
    · exact N30_1Puncture.image_sdiff_singleton (convex_Icc _ _) (hwc i) (hwi i) p
  obtain ⟨Q, hQ, hL⟩ := N30_1Puncture.finite_union_sdiff_singleton hpieces
  refine ⟨range Q, finite_range Q, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hQ i
  · change L \ {p} = ⋃₀ range Q
    rw [hEq, hL, sUnion_range]

end IGBlueprint.Lib.N30_1WindowCover
