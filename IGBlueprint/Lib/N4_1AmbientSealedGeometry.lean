import IGBlueprint.Lib.N4_1MappedFilling

/-! The complement of an actual closed trace is the disjoint union of
its unbounded active part and the open sealed part of its filling.
The latter is carried by the common conformal chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE
namespace IGBlueprint.Lib.N4_1

theorem ambient_split_trace_complement (Γ : Set ℂ) (hΓ : IsClosed Γ) :
    IsOpen (fillH Γ \ Γ) ∧
      H \ Γ = (H \ fillH Γ) ∪ (fillH Γ \ Γ) ∧
      Disjoint (H \ fillH Γ) (fillH Γ \ Γ) := by
  have hΓfill : H ∩ Γ ⊆ fillH Γ := by
    intro z hz
    exact ⟨hz.1,Or.inl (subset_closure hz.2)⟩
  have hfillH : fillH Γ ⊆ H := inter_subset_left
  have he : fillH Γ \ Γ = interior (fillH Γ) \ Γ := by
    ext z
    refine ⟨fun hz => ⟨?_,hz.2⟩,fun hz => ⟨interior_subset hz.1,hz.2⟩⟩
    by_contra hn
    have hfr : z ∈ frontier (fillH Γ) := ⟨subset_closure hz.1,hn⟩
    exact hz.2 (hΓ.closure_eq ▸ InteractingSLE.Theorem14.SB.FinRel.frontier_fillH_inter_H_subset Γ
      ⟨hfr,hfillH hz.1⟩)
  refine ⟨he.symm ▸ isOpen_interior.sdiff hΓ,?_,?_⟩
  · ext z
    constructor
    · intro hz
      by_cases hf : z ∈ fillH Γ
      · exact Or.inr ⟨hf,hz.2⟩
      · exact Or.inl ⟨hz.1,hf⟩
    · rintro (hz|hz)
      · exact ⟨hz.1,fun h => hz.2 (hΓfill ⟨hz.1,h⟩)⟩
      · exact ⟨hfillH hz.1,hz.2⟩
  · exact disjoint_left.2 fun z hz hw => hz.2 hw.1

theorem ambient_sealed_image {Γ D : Set ℂ} {f g : ℂ → ℂ}
    (hΓH : ∀ z ∈ Γ, 0 ≤ z.im) (hΓD : H ∩ Γ ⊆ D) (hfillD : fillH Γ ⊆ D)
    (hfi : InjOn f D) (he : ∀ z ∈ Γ, z ∈ H → g z = f z)
    (hr : ∀ z ∈ Γ, z.im=0 → (g z).im=0) (hfill : fillH (g '' Γ) = f '' fillH Γ) :
    fillH (g '' Γ) \ (g '' Γ) = f '' (fillH Γ \ Γ) := by
  have hfillH : fillH (g '' Γ) ⊆ H := inter_subset_left
  have hfillH' : fillH Γ ⊆ H := inter_subset_left
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (hfill ▸ hy.1)
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    intro hxΓ
    exact hy.2 ⟨x,hxΓ,he x hxΓ (hfillH' hx)⟩
  · rintro ⟨x,hx,rfl⟩
    have hfx : f x ∈ fillH (g '' Γ) := by rw [hfill]; exact ⟨x,hx.1,rfl⟩
    refine ⟨hfx,?_⟩
    rintro ⟨y,hy,hyx⟩
    have hyH : y ∈ H := by
      change 0 < y.im
      rcases (hΓH y hy).eq_or_lt with h|h
      · have hpos : 0 < (f x).im := hfillH hfx
        rw [← hyx,hr y hy h.symm] at hpos
        exact (lt_irrefl _ hpos).elim
      · exact h
    have hyf : f y = f x := (he y hy hyH).symm.trans hyx
    exact hx.2 (hfi (hΓD ⟨hyH,hy⟩) (hfillD hx.1) hyf ▸ hy)

end IGBlueprint.Lib.N4_1
