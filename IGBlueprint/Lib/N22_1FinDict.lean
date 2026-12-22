import IGBlueprint.Lib.N22_1FinCut
import IGBlueprint.Lib.N22_1FinIdx

/-!
# Node 22.1: a countable dictionary of splittings of a test

Fix a test `φ` of a window `U` and a compact set `F ⊆ O ⊆ U`. There are countably many splittings
`φ = Lθ + χ + ξ` with `χ` supported in `O` and `ξ` off `F`, of summable variance under the field on
`U`, such that for *every* connected compact `K ⊆ F` through the origin and every `n` one of the
splittings of rank `n` has `θ` supported off `K` and `χ`, `ξ` of variance at most `4⁻ⁿ` in the
complement of `K` (`exists_dict`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal RealInnerProductSpace ContDiff

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 LQGMetric.MarkovZB LQGMetric.MarkovNorm

/-- the inclusion of functions vanishing off a smaller set -/
def up {A B : Opens ℂ} (h : A ≤ B) (f : zsSub (A : Set ℂ)) : zsSub (B : Set ℂ) := ⟨f.1, zs_mono h f.2⟩

theorem lapT_up {A B : Opens ℂ} (h : A ≤ B) (f : zsSub (A : Set ℂ)) : lapT (up h f) = lapT f := rfl

theorem lapT_congr {A B : Opens ℂ} {f : zsSub (A : Set ℂ)} {g : zsSub (B : Set ℂ)} (h : f.1 = g.1) :
    lapT f = lapT g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  subst h; rfl

theorem en_up {A B : Opens ℂ} (h : A ≤ B) (f : zsSub (A : Set ℂ)) : En B (up h f).1 = En A f.1 := by
  rw [en_eq_grad (up h f).2, en_eq_grad f.2]; rfl

theorem norm_up {A B : Opens ℂ} (h : A ≤ B) (f : zsSub (A : Set ℂ)) :
    ‖gradLin B (up h f)‖ = ‖gradLin A f‖ := by
  have h1 : ‖gradLin B (up h f)‖ ^ 2 = ‖gradLin A f‖ ^ 2 := by rw [ngl, ngl, en_up]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem norm_sub_up {A B : Opens ℂ} (h : A ≤ B) (f g : zsSub (A : Set ℂ)) :
    ‖gradLin B (up h f) - gradLin B (up h g)‖ = ‖gradLin A f - gradLin A g‖ := by
  rw [← map_sub, ← map_sub, ← norm_up h (f - g)]; rfl

/-- **A countable family dense in energy on every open subset.** -/
theorem exists_dense_family (U : Opens ℂ) : ∃ g : ℕ → zsSub (U : Set ℂ),
    ∀ (A : Opens ℂ), A ≤ U → ∀ (f : zsSub (A : Set ℂ)) (ε : ℝ), 0 < ε →
      ∃ᶠ j in atTop, ∃ h : (g j).1 ∈ zeroSpace (A : Set ℂ),
        ‖gradLin A f - gradLin A ⟨(g j).1, h⟩‖ < ε := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis ℂ
  -- finite unions of basic sets
  let W : Finset b → Opens ℂ := fun s => ⟨⋃ V ∈ s, (V : Set ℂ),
    isOpen_biUnion fun V _ => hb.isOpen V.2⟩
  have : Countable b := hbc.to_subtype
  have hsep : ∀ s : Finset b, ∃ D : Set (zsSub (U : Set ℂ)), D.Countable ∧
      (∀ g ∈ D, tsupport g.1 ⊆ W s) ∧
      ∀ f : zsSub (U : Set ℂ), tsupport f.1 ⊆ W s → ∀ ε > 0, ∃ g ∈ D,
        ‖gradLin U f - gradLin U g‖ < ε := fun s => by
    let S : Set (zsSub (U : Set ℂ)) := {f | tsupport f.1 ⊆ W s}
    have h1 : IsSeparable (gradLin U '' S) := IsSeparable.of_separableSpace _
    obtain ⟨c, hcS, hcc, hcd⟩ := h1.exists_countable_dense_subset
    obtain ⟨D, hDS, hDc, hD⟩ : ∃ D : Set (zsSub (U : Set ℂ)), D ⊆ S ∧ D.Countable ∧
        gradLin U '' D = c := by
      choose! r hr using fun x (hx : x ∈ c) => hcS hx
      refine ⟨r '' c, ?_, hcc.image r, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩; exact (hr x hx).1
      · rw [image_image]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩; show gradLin _ (r x) ∈ c; rw [(hr x hx).2]; exact hx
        · exact fun x hx => ⟨x, hx, (hr x hx).2⟩
    refine ⟨D, hDc, hDS, fun f hf ε hε => ?_⟩
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 (hcd (mem_image_of_mem _ hf)) ε hε
    rw [← hD] at hy
    obtain ⟨g, hg, rfl⟩ := hy
    exact ⟨g, hg, by rwa [← dist_eq_norm]⟩
  choose D hDc hDs hDd using hsep
  have hall : (⋃ s, D s ∪ {0}).Countable :=
    countable_iUnion fun s => (hDc s).union (countable_singleton 0)
  obtain ⟨e, he⟩ := hall.exists_eq_range ⟨0, mem_iUnion.2 ⟨∅, Or.inr rfl⟩⟩
  refine ⟨fun j => e j.unpair.1, fun A hAU f ε hε => ?_⟩
  -- a basic neighbourhood of the support
  obtain ⟨s, hs1, hs2⟩ : ∃ s : Finset b, tsupport f.1 ⊆ W s ∧ (W s : Set ℂ) ⊆ A := by
    have hK := f.2.2.1.isCompact
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun V : {V : b // (V : Set ℂ) ⊆ A} => (V.1 : Set ℂ))
      (fun V => hb.isOpen V.1.2) fun z hz => by
        obtain ⟨V, hV, hzV, hVA⟩ := hb.exists_subset_of_mem_open (f.2.2.2 hz) A.isOpen
        exact mem_iUnion.2 ⟨⟨⟨V, hV⟩, hVA⟩, hzV⟩
    refine ⟨t.image Subtype.val, fun z hz => ?_, ?_⟩
    · obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion₂.2 ⟨V.1, Finset.mem_image_of_mem _ hV, hzV⟩
    · refine iUnion₂_subset fun V hV => ?_
      obtain ⟨V', -, rfl⟩ := Finset.mem_image.1 hV
      exact V'.2
  obtain ⟨g, hg, hgd⟩ := hDd s (up hAU f) hs1 ε hε
  obtain ⟨i, hi⟩ : g ∈ range e := he ▸ mem_iUnion.2 ⟨s, Or.inl hg⟩
  have hgA : g.1 ∈ zeroSpace (A : Set ℂ) := ⟨g.2.1, g.2.2.1, (hDs s g hg).trans hs2⟩
  have hnorm : ‖gradLin A f - gradLin A ⟨g.1, hgA⟩‖ < ε := by
    rw [← norm_sub_up hAU]; exact hgd
  refine frequently_atTop.2 fun N => ⟨Nat.pair i N, Nat.right_le_pair _ _, ?_⟩
  simp only [Nat.unpair_pair, hi]
  exact ⟨hgA, hnorm⟩

end IGBlueprint.Lib.N22_1Fin
