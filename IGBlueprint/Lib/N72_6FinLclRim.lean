import IGBlueprint.Lib.N66_1FinWsv

/-!
# Node 72.6, `LocalStep`: the germ of a set which touches the frontier of a proper window

`star_of_rim` is `N66_1Fin.star_of_strip` for every proper window `U`: it is enough that the events "the set stays in `O`" are read from the field in `O`
for the windows `O` which contain `U` off a compact part. A smooth function of compact support does not see a thin rim.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N72_6Fin.Lcl

open IGBlueprint IGBlueprint.Lib
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm N22_1Fin N25_1Fin
open IGBlueprint.Lib.N66_1Fin (Star)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℝ} {E : Type} [MeasurableSpace E] {Z : Ω → E} {A : Ω → Window} {U : Window} {μ : ℂ → ℝ} {g : Ω → Fld (Background.proper U μ).U}

omit mΩ in
theorem sees_mono {O O' : Window} (hO : O ≤ O') (hO' : O' ≤ U) : sees (.proper U μ) g O ≤ sees (.proper U μ) g O' := by
  have e : (fun x => (Background.proper U μ).gauge.localize O (g x)) =
      (restrictField O) ∘ fun x => (Background.proper U μ).gauge.localize O' (g x) := by
    funext x
    exact (N28_2Fin.restrict_restrict (U := U) hO hO' (g x)).symm
  refine measurable_iff_comap_le.1 ?_
  rw [e]
  exact (N2_3R.measurable_restrictField hO).comp (comap_measurable _)

omit [IsProbabilityMeasure P] in
/-- **The events of the germ are read from the field on the squares and on a rim.** -/
theorem rim_piece (rd : Recovers P Z A) {O : Window} (hO : O ≤ U) {n : ℕ} {D : Fam} (hcw : cw (.proper U μ) n D.1 ≤ O)
    (hLk : ∀ B : Set E, MeasurableSet B → Known P (sees (.proper U μ) g O) {x | (Background.proper U μ).wall (A x) ⊆ points O ∧ Z x ∈ B})
    {S : Set Ω} (hS : Known P (germ (.proper U μ) P g Z A) S) :
    Known P (sees (.proper U μ) g O) {x | pk ((Background.proper U μ).wall (A x)) n = D ∧ x ∈ S} := by
  obtain ⟨S₁, hS₁, hSS⟩ := hS
  have h1 : MeasurableSet[readSigma P fun x => (Z x, germPatch (Background.proper U μ) (g x) (A x) n)] S₁ := (iInf_le _ n : germ (Background.proper U μ) P g Z A ≤ _) _ hS₁
  rw [readSigma_eq] at h1
  obtain ⟨-, _, ⟨B, hB, rfl⟩, hSB⟩ := h1
  obtain ⟨C, hC, hCA⟩ := known_pk (b := Background.proper U μ) rd n D
  have hY : Measurable[Com (sees (Background.proper U μ) g O) P] fun x => (⟨cw (Background.proper U μ) n D.1, (Background.proper U μ).gauge.localize (cw (Background.proper U μ) n D.1) (g x)⟩ : Patch) := by
    have h2 : Measurable[sees (Background.proper U μ) g (cw (Background.proper U μ) n D.1)] fun x => (⟨cw (Background.proper U μ) n D.1, (Background.proper U μ).gauge.localize (cw (Background.proper U μ) n D.1) (g x)⟩ : Patch) :=
      (N30_2PatchReplay.measurable_patch_mk _).comp (comap_measurable _)
    exact h2.mono ((sees_mono hcw hO).trans le_com) le_rfl
  have h3 := known_pair (P := P) (L := sees (Background.proper U μ) g O) (D := {x | (Background.proper U μ).wall (A x) ⊆ points O}) (Z := Z) hLk hY ((hC.prod MeasurableSet.univ).inter hB)
  refine known_congr ?_ h3
  filter_upwards [hSS, hSB, hCA] with x h4 h5 h6
  show (pk ((Background.proper U μ).wall (A x)) n = D ∧ x ∈ S) ↔ (Background.proper U μ).wall (A x) ⊆ points O ∧ (Z x ∈ C ∧ True) ∧ _ ∈ B
  constructor
  · rintro ⟨h7, h8⟩
    refine ⟨(wall_sub_cw h7).trans hcw, ⟨h6.1 h7, trivial⟩, ?_⟩
    have h9 : (Z x, germPatch (Background.proper U μ) (g x) (A x) n) ∈ B := h5.1 (h4.1 h8)
    rwa [germPatch_eq h7] at h9
  · rintro ⟨-, ⟨h7, -⟩, h8⟩
    have h7' := h6.2 h7
    refine ⟨h7', h4.2 (h5.2 ?_)⟩
    show (Z x, germPatch (Background.proper U μ) (g x) (A x) n) ∈ B
    rw [germPatch_eq h7']; exact h8

/-- **Locality with a rim gives the independence.** -/
theorem star_of_rim (F : Fd (.proper U μ) P g r) (rd : Recovers P Z A)
    (loc : ∀ (Q : Set ℂ) (O : Window), IsCompact Q → Q ⊆ points U → O ≤ U → points U \ Q ⊆ points O → ∀ B : Set E, MeasurableSet B →
      Known P (sees (.proper U μ) g O) {x | (Background.proper U μ).wall (A x) ⊆ points O ∧ Z x ∈ B}) : Star F Z A := by
  intro S hS n D v hv
  refine decor_of_dense F.iso.L (fun f => ?_) hv
  have hK : IsCompact (tsupport f.1) := f.2.2.1
  have hKs : tsupport f.1 ⊆ (offc U n D.1 : Set ℂ) := f.2.2.2
  -- a rim which the function does not see
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_compact_between hK U.isOpen fun z hz => (hKs hz).1
  set T : Set ℂ := cells n D.1 ∪ (interior Q)ᶜ with hT
  have hTc : IsClosed T := (isClosed_cells n D.1).union isOpen_interior.isClosed_compl
  have hf : tsupport f.1 ⊆ (off U T hTc : Set ℂ) := fun z hz =>
    ⟨(hKs hz).1, fun h => h.elim (hKs hz).2 fun h' => h' (hQ1 hz)⟩
  have h1 := F.iso.decor T hTc (gd (up f)) (by
    show gd (up (W := (off U T hTc : Set ℂ)) ⟨f.1, f.2.1, f.2.2.1, hf⟩) ∈ _
    exact gd_mem _)
  set O : Window := win (points U ∩ T) with hOd
  have hO : O ≤ U := fun z hz => (interior_subset hz).1
  have hcw : cw (.proper U μ) n D.1 ≤ O := interior_mono (inter_subset_inter_right _ subset_union_left)
  obtain ⟨S', hS', hSS⟩ := rim_piece rd hO hcw (loc Q O hQ hQ2 hO fun z hz => by
    refine mem_interior.2 ⟨points U \ Q, fun w hw => ⟨hw.1, Or.inr fun h => hw.2 (interior_subset h)⟩, U.isOpen.sdiff hQ.isClosed, hz⟩) hS
  have h2 : {x | pk ((Background.proper U μ).wall (A x)) n = D ∧ x ∈ S} =ᵐ[P] S' := hSS.mono fun x hx => propext hx
  rw [setIntegral_congr_set h2, measureReal_congr h2]
  exact h1 S' hS'

end IGBlueprint.Lib.N72_6Fin.Lcl
