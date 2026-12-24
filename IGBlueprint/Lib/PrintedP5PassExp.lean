import IGBlueprint.Lib.N30_2FinA2

/-!
# A conditional characteristic function passes from the space of the field to every sample space

Let `h` be a random field on a sample space whose law is `Q`, and let `R` be a reading of the field. If the
conditional expectation of a character of the field given the completed reading is `g` on the space of the field,
then on the sample space the conditional expectation of the same character given the completed reading of `h` is
`g ∘ h`. The proof checks the defining integrals on the events of the completed reading of the sample; each such
event agrees, up to a null set, with the preimage under `h` of an event of the completed reading of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- **A conditional characteristic function on the space of the field holds on every sample space.** -/
theorem condExp_on_field {U : Window} {Q : Measure (Fld U)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld U} (hh : HasLawOn P h Q) {X : Type} [MeasurableSpace X]
    {R : Fld U → X} (hR : AEMeasurable R Q) (φ : Test U) {g : Fld U → ℂ}
    (hg : condExp (readSigma Q R) Q (fun f => cis (f φ)) =ᵐ[Q] g) :
    condExp (readSigma P fun x => R (h x)) P (fun x => cis (h x φ)) =ᵐ[P] fun x => g (h x) := by
  obtain ⟨hΦ, hJ⟩ := hh
  subst hJ
  set J := P.map h with hJ
  -- The character is a bounded measurable function of the field, hence integrable for the law.
  have hfm : Measurable fun f : Fld U => cis (f φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have hfi : Integrable (fun f : Fld U => cis (f φ)) J :=
    Integrable.of_bound hfm.aestronglyMeasurable 1
      (ae_of_all _ fun f => (Lib.N27_1Fin.norm_cis_one _).le)
  set v : Fld U → ℂ := J[fun f => cis (f φ) | readSigma J R]
  have hvm : StronglyMeasurable[readSigma J R] v := stronglyMeasurable_condExp
  have hvi : Integrable v J := integrable_condExp
  have hle := Lib.N42_1Fin.readSigma_le (P := P) fun x => R (h x)
  have hleJ := Lib.N42_1Fin.readSigma_le (P := J) R
  have hi1 : Integrable (fun x => cis (h x φ)) P := (integrable_map_measure hfi.1 hΦ).1 hfi
  have hi2 : Integrable (fun x => v (h x)) P := (integrable_map_measure hvi.1 hΦ).1 hvi
  -- The composition of the conditional expectation with the field is a version of the conditional
  -- expectation on the sample space.
  have key : (fun x => v (h x)) =ᵐ[P] P[fun x => cis (h x φ) | readSigma P fun x => R (h x)] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hi1 (fun s _ _ => hi2.integrableOn) ?_ ?_
    · intro s hs _
      obtain ⟨-, C, hC, h3⟩ := Lib.N22_1Fin.mem_readSigma.1 hs
      set C' : Set (Fld U) := toMeasurable J (R ⁻¹' C)
      have hC'm : MeasurableSet C' := measurableSet_toMeasurable _ _
      have hC' : ∀ᵐ y ∂J, y ∈ C' ↔ R y ∈ C := by
        have h5 : NullMeasurableSet (R ⁻¹' C) J := hR.nullMeasurableSet_preimage hC
        filter_upwards [h5.toMeasurable_ae_eq] with y hy
        exact iff_of_eq hy
      have hC'r : MeasurableSet[readSigma J R] C' := Lib.N22_1Fin.mem_readSigma.2 ⟨hC'm, C, hC, hC'⟩
      have h4 : s =ᵐ[P] h ⁻¹' C' := by
        filter_upwards [h3, ae_of_ae_map hΦ hC'] with x h5 h6
        exact propext (h5.trans h6.symm)
      rw [setIntegral_congr_set h4, setIntegral_congr_set h4]
      have e1 : ∫ x in h ⁻¹' C', v (h x) ∂P = ∫ y in C', v y ∂J := by
        rw [setIntegral_map hC'm hvi.1 hΦ]
      have e2 : ∫ x in h ⁻¹' C', cis (h x φ) ∂P = ∫ y in C', cis (y φ) ∂J := by
        rw [setIntegral_map hC'm hfi.1 hΦ]
      rw [e1, e2]
      exact setIntegral_condExp hleJ hfi hC'r
    · refine ⟨fun x => v (hΦ.mk h x), hvm.comp_measurable (Lib.N27_3K1.measurable_pull hΦ rfl), ?_⟩
      filter_upwards [hΦ.ae_eq_mk] with x hx
      show v _ = v _
      rw [hx]
  exact key.symm.trans (ae_of_ae_map hΦ hg)

end IGBlueprint.PrintedP5

