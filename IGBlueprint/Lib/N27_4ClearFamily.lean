import IGBlueprint.Lib.N27_4ClearTransfer
import IGBlueprint.Lib.N27_4LocalRecMeas

/-!
# Node 27.4: the visible cap family from truly clear caps (finding F07)

`localRecCap_family_of_clear` takes measurable events `G j` on which the cap `j` is clear of the
whole held receiver, together with the null test, validity and coverage on those events, and
returns the countable family of visible caps used by `corridor_data_of_mixture`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

theorem localRecCap_family_of_clear {k δ_col : ℝ} {e : Side} {g : GatePair}
    (p : CorridorNestSpec g δ_col)
    {P : Measure HField} [IsFiniteMeasure P] {E : Set HField}
    {T : HField → Fld p.obsWin} (hT : AEMeasurable T (P.restrict E))
    {Ψ : Fld p.obsWin → Curve × Curve} (hΨ_m : Measurable Ψ)
    {L : Measure (Curve × Fld (hCap 2))}
    {G : LocalRecSpec p → Set HField} (hG : ∀ j, MeasurableSet (G j))
    (hGB : ∀ j, ∀ᵐ h ∂P.restrict E, h ∈ G j → T h ∈ localRec_Bobs Ψ e j)
    (hnull : ∀ j S, MeasurableSet S → L S = 0 →
      ∀ᵐ h ∂P.restrict E, h ∈ G j → localRec_segObs Ψ e k j (T h) ∉ S)
    (hval : ∀ j, ∀ᵐ h ∂P.restrict E, h ∈ G j →
      (localRec_Robs Ψ j (T h)).valid e
        (boundaryPassage k g.α (Ψ (T h)).1) (boundaryPassage k g.β (Ψ (T h)).2))
    (hcov : ∀ᵐ h ∂P.restrict E,
      let a := boundaryPassage k g.α (Ψ (T h)).1
      let b := boundaryPassage k g.β (Ψ (T h)).2
      ∀ q ∈ a.gateContacts b, p.captures a b q →
        ∃ j, h ∈ G j ∧ (localRec_Robs Ψ j (T h)).covers a b q.1 q.2) :
    ∃ (B_obs : LocalRecSpec p → Set (Fld p.obsWin))
      (R_obs : LocalRecSpec p → Fld p.obsWin → RecordCap)
      (seg_obs : LocalRecSpec p → Fld p.obsWin → Curve × Fld (hCap 2)),
      (∀ j, MeasurableSet (B_obs j)) ∧
      (∀ j, Measurable (seg_obs j)) ∧
      (∀ j w, w ∈ B_obs j →
        (R_obs j w).valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2) →
        MapsTo (R_obs j w).chart.f (points (hCap 2)) (points p.obsWin) ∧
        (R_obs j w).incoming ∈ unitInterval ∧ (R_obs j w).finish ∈ unitInterval ∧
        seg_obs j w = ((R_obs j w).segment (boundaryPassage k g.β (Ψ w).2),
          coordField (hCap 2) (R_obs j w).chart.f (R_obs j w).arg (chi k)
            (shift w (g.β * chi k)))) ∧
      (∀ j, (P.restrict (E ∩ T ⁻¹' B_obs j)).map (seg_obs j ∘ T) ≪ L) ∧
      (∀ j, ∀ᵐ h ∂P.restrict E, T h ∈ B_obs j →
        (R_obs j (T h)).valid e
          (boundaryPassage k g.α (Ψ (T h)).1) (boundaryPassage k g.β (Ψ (T h)).2)) ∧
      (∀ᵐ h ∂P.restrict E,
        let a := boundaryPassage k g.α (Ψ (T h)).1
        let b := boundaryPassage k g.β (Ψ (T h)).2
        ∀ q ∈ a.gateContacts b, p.captures a b q →
          ∃ j, T h ∈ B_obs j ∧ (R_obs j (T h)).covers a b q.1 q.2) := by
  obtain ⟨B, hBm, hBC, hBac, hBval, hGBv⟩ :=
    exists_visible_of_clear (P := P.restrict E) hT hG
      (C := fun j => localRec_Bobs Ψ e j)
      (fun j => measurableSet_localRec_Bobs Ψ hΨ_m j) hGB
      (obs := fun j => localRec_segObs Ψ e k j)
      (fun j => measurable_localRec_segObs Ψ hΨ_m j)
      (V := fun j w => (localRec_Robs Ψ j w).valid e
        (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2))
      hnull hval
  refine ⟨B, localRec_Robs Ψ, localRec_segObs Ψ e k, hBm,
    fun j => measurable_localRec_segObs Ψ hΨ_m j,
    fun j w hw hv => localRec_segObs_eq Ψ j (hBC j hw) hv,
    fun j => map_restrict_preimage_ac hT (hBm j) (measurable_localRec_segObs Ψ hΨ_m j)
      (hBac j),
    hBval, ?_⟩
  haveI : Countable (LocalRecSpec p) := inferInstance
  filter_upwards [hcov, ae_all_iff.2 hGBv] with h hc hvis
  intro a b q hq hcap
  obtain ⟨j, hj, hjc⟩ := hc q hq hcap
  exact ⟨j, hvis j hj, hjc⟩

end IGBlueprint.Lib.N27_4
