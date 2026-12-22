import IGBlueprint.Lib.N34_4DiskFactor

/-! Node 34.4, `bandNoise`, `disk_joint`: the event on which a fixed pushed test lies in
the window and a second test vanishes near it is a measurable set of lens domains. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology TopologicalSpace

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- The windows whose image under an open map contains a compact set form a measurable
set. -/
theorem measurableSet_image_contains {f : ℂ → ℂ} (hf : IsOpenMap f) {K : Set ℂ}
    (hK : IsCompact K) : MeasurableSet {d : Window | K ⊆ f '' points d} := by
  have e : {d : Window | K ⊆ f '' points d}
      = ⋃ F ∈ {F : Set (Set ℂ) | F.Finite ∧ F ⊆ countableBasis ℂ ∧ K ⊆ f '' ⋃₀ F},
          {d : Window | (⋃₀ F \ points d).Nonempty}ᶜ := by
    ext d
    simp only [mem_iUnion, mem_setOf_eq, mem_compl_iff, not_nonempty_iff_eq_empty,
      sdiff_eq_empty, exists_prop]
    constructor
    · intro h
      obtain ⟨b, hb, hfin, hcov⟩ := hK.elim_finite_subcover_image
        (b := {b ∈ countableBasis ℂ | b ⊆ points d}) (c := fun b => f '' b)
        (fun b hb => hf _ (isOpen_of_mem_countableBasis hb.1))
        (fun u hu => by
          obtain ⟨v, hv, rfl⟩ := h hu
          obtain ⟨b, hb, hvb, hbd⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
            hv d.isOpen
          exact mem_biUnion (x := b) ⟨hb, hbd⟩ (mem_image_of_mem f hvb))
      refine ⟨b, ⟨hfin, fun u hu => (hb hu).1, ?_⟩, sUnion_subset fun u hu => (hb hu).2⟩
      rw [sUnion_eq_biUnion, image_iUnion₂]
      exact hcov
    · rintro ⟨F, ⟨-, -, hKF⟩, hFd⟩
      exact hKF.trans (image_mono hFd)
  rw [e]
  have hc : {F : Set (Set ℂ) | F.Finite ∧ F ⊆ countableBasis ℂ ∧ K ⊆ f '' ⋃₀ F}.Countable := by
    have h0 : {t : Set (Set ℂ) | t.Finite ∧ t ⊆ countableBasis ℂ}.Countable :=
      countable_setOf_finite_subset (countable_countableBasis ℂ)
    have hsub : {F : Set (Set ℂ) | F.Finite ∧ F ⊆ countableBasis ℂ ∧ K ⊆ f '' ⋃₀ F}
        ⊆ {t : Set (Set ℂ) | t.Finite ∧ t ⊆ countableBasis ℂ} := fun F hF => ⟨hF.1, hF.2.1⟩
    exact h0.mono hsub
  refine MeasurableSet.biUnion hc fun F hF => ?_
  have h : MeasurableSet {d : Window | (⋃₀ F \ points d).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨⋃₀ F, isOpen_sUnion fun b hb => isOpen_of_mem_countableBasis (hF.2.1 hb), rfl⟩
  exact h.compl

/-- The lens domains for which the first test lies in the window and the second test
vanishes near it form a measurable set. -/
theorem measurableSet_disk_event (z : ℂ) (φ χ : PlaneTest) :
    MeasurableSet {d : Window |
      tsupport φ ⊆ (fun x => x + z) '' (Complex.exp '' points d) ∧
      Disjoint (tsupport χ)
        (closure ((fun x => x + z) '' (Complex.exp '' points d)))} := by
  have hopen : IsOpenMap fun u : ℂ => Complex.exp u + z := by
    have h := (Homeomorph.addRight z).isOpenMap.comp Complex.isOpenMap_exp
    exact h
  have h1 := measurableSet_image_contains hopen φ.hasCompactSupport
  have h2 := (measurable_offWindow z) (measurableSet_window_contains χ.hasCompactSupport)
  convert h1.inter h2 using 1
  ext d
  have hA : (fun x => x + z) '' (Complex.exp '' points d)
      = (fun u => Complex.exp u + z) '' points d := by
    rw [image_image]
  have hAo : IsOpen ((fun x => x + z) '' (Complex.exp '' points d)) := by
    rw [hA]
    exact hopen _ d.isOpen
  have hoff : points (win (closure (points (win
        ((fun x => x + z) '' (Complex.exp '' points d)))))ᶜ)
      = (closure ((fun x => x + z) '' (Complex.exp '' points d)))ᶜ := by
    show interior (closure (interior ((fun x => x + z) '' (Complex.exp '' points d))))ᶜ = _
    rw [hAo.interior_eq, isClosed_closure.isOpen_compl.interior_eq]
  show _ ∧ _ ↔ _ ∧ tsupport χ ⊆ points (win (closure (points (win
        ((fun x => x + z) '' (Complex.exp '' points d)))))ᶜ)
  rw [hoff, subset_compl_iff_disjoint_right, hA]
  exact Iff.rfl

end IGBlueprint.Lib.N34_4
