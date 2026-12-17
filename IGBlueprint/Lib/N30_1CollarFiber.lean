import IGBlueprint.Lib.N30_1DiskFiber

/-! Cutting a chart collar along an interior crosscut preserves the finite-cover bound. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N30_1CollarFiber

/-- The punctured image of a curve injective on the open parameter interval has a finite
preconnected cover, even if its endpoints map to the same point. -/
theorem punctured_crosscut_cover {Y : Type*} [TopologicalSpace Y] {w : ℝ → Y}
    (hw : ContinuousOn w (Icc 0 1)) (hi : InjOn w (Ioo 0 1)) (p : Y) :
    ∃ L : (Bool ⊕ Bool) → Set Y, (∀ i, IsPreconnected (L i)) ∧
      w '' Icc 0 1 \ {p} = ⋃ i, L i := by
  obtain ⟨A, B, hA, hB, hEq⟩ := N30_1Puncture.image_sdiff_singleton
    (convex_Ioo (0 : ℝ) 1) (hw.mono Ioo_subset_Icc_self) hi p
  let L₁ := fun b : Bool => bif b then A else B
  let L₂ : Bool → Set Y := fun b => {w (bif b then 0 else 1)} \ {p}
  refine ⟨Sum.elim L₁ L₂, ?_, ?_⟩
  · rintro (b | b)
    · cases b
      · exact hB
      · exact hA
    · change IsPreconnected ({w (bif b then 0 else 1)} \ {p})
      have hs : ({w (bif b then 0 else 1)} : Set Y).Subsingleton := subsingleton_singleton
      exact Set.Subsingleton.isPreconnected (fun _ hx _ hy => hs hx.1 hy.1)
  rw [← Ioo_union_both (zero_le_one : (0 : ℝ) ≤ 1), image_union, union_sdiff_distrib,
    image_pair, ← singleton_union, union_sdiff_distrib, hEq, iUnion_sum]
  change _ = (⋃ b, L₁ b) ∪ ⋃ b, L₂ b
  simp [iUnion, iSup_bool_eq, L₁, L₂]

/-- In an extended disk chart for part of a collar, the only new frontier values to cover
are along the cutting arc. The original punctured-boundary cover still gives finite fibers. -/
theorem finite_accesses_of_collar_cut {f : SphereMap} {U F : Region} (hf : Extended f disc U)
    (hF : IsClosed F) {w : ℝ → Sph} (hw : ContinuousOn w (Icc 0 1))
    (hi : InjOn w (Ioo 0 1)) (hdis : Disjoint U (F ∪ w '' Icc 0 1))
    (hfr : frontier U ⊆ F ∪ w '' Icc 0 1)
    {ι : Type*} [Finite ι] (p : Sph) (E : ι → Set Sph)
    (hE : ∀ i, IsPreconnected (E i)) (hc : F \ {p} = ⋃ i, E i) :
    (accesses f p).Finite := by
  obtain ⟨L, hL, hEq⟩ := punctured_crosscut_cover hw hi p
  have hClosed : IsClosed (F ∪ w '' Icc 0 1) :=
    hF.union (isCompact_Icc.image_of_continuousOn hw).isClosed
  refine N30_1DiskFiber.finite_accesses_of_cover hf hClosed hdis hfr p (Sum.elim E L) ?_ ?_
  · rintro (i | i)
    · exact hE i
    · exact hL i
  · rw [union_sdiff_distrib, hc, hEq, iUnion_sumElim]

end IGBlueprint.Lib.N30_1CollarFiber
