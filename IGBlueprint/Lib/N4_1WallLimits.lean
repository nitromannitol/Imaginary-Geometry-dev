import IGBlueprint.Lib.N4_1Mean

/-! Pull one-sided readings through each strictly increasing real wall.
Only finitely many exceptional parameter values have to be removed. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

variable {N : Nest} {A B : Launch} {x q : ℝ}

theorem wall_origin (hA : A.valid N) : A.wall 0 = 0 := by
  unfold Launch.wall realPt
  rw [Complex.ofReal_zero,hA.2.1]
  rfl

theorem wall_continuous (hN : N.valid) (hA : A.valid N)
    (hx : x ∈ Ioo N.outer.l N.outer.r) : ContinuousAt A.wall x := by
  have hs : Continuous realPt :=
    OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hc : ContinuousAt (fun y => A.embed (realPt y)) x := by
    have hmem := realPt_mem_closure hN.2.2.1 (Ioo_subset_Icc_self hx)
    refine (hA.2.2.1 (realPt x) hmem).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨hs.continuousAt,?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact realPt_mem_closure hN.2.2.1 (Ioo_subset_Icc_self hy)
  have hv : ContinuousAt value (A.embed (realPt x)) := by
    rw [hA.2.2.2.2.2.2.2.2.2 x (Ioo_subset_Icc_self hx)]
    exact N1_1.continuousAt_value _
  have he := hv.comp (f := fun y => A.embed (realPt y)) hc
  exact Complex.continuous_re.continuousAt.comp (f := value ∘ fun y => A.embed (realPt y)) he

theorem wall_sides (hN : N.valid) (hA : A.valid N)
    (hx : x ∈ Ioo N.outer.l N.outer.r) :
    Tendsto A.wall (𝓝[<] x) (𝓝[<] (A.wall x)) ∧
    Tendsto A.wall (𝓝[>] x) (𝓝[>] (A.wall x)) := by
  have hm := hA.2.2.2.2.2.2.2.2.1
  have he := (wall_continuous hN hA hx).tendsto
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨he.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)]
      with y (hy : y < x) hy'
    exact hm (Ioo_subset_Icc_self hy') (Ioo_subset_Icc_self hx) hy
  · refine tendsto_nhdsWithin_iff.2 ⟨he.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)]
      with y (hy : x < y) hy'
    exact hm (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy') hy

theorem wall_readings (hA : A.valid N) (hAB : A.matchesOn N q B)
    (hx : x ∈ Ioo N.outer.l N.outer.r) :
    ∀ᶠ y in 𝓝[≠] x, A.word.heights q (A.wall y) = B.word.heights q (B.wall y) := by
  let F := {t | t ∈ Ioo N.outer.l N.outer.r ∧ A.wall t ∈ A.word.marks}
  have hf : F.Finite := by
    refine Set.Finite.of_finite_image (f := A.wall) ((marks_finite A.word).subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.2
    · exact hA.2.2.2.2.2.2.2.2.1.injOn.mono (fun y hy => Ioo_subset_Icc_self hy.1)
  have hn : x ∉ F \ {x} := fun h => h.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (hf.sdiff.isClosed.isOpen_compl.mem_nhds hn),
    self_mem_nhdsWithin] with y hy hF hyx
  exact (hAB y hy).2.2 (fun h => hF ⟨⟨hy,h⟩,hyx⟩)

end IGBlueprint.Lib.N4_1
