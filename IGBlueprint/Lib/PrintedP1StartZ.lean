import IGBlueprint.Lib.PrintedP1Closed
import IGBlueprint.Lib.PrintedIV1_1Domain

/-!
# Theorem 1.1 in a proper domain, for any start point, by translation

`printed_domain` is stated for the start point `0`. For a start `z` of `U` the field is read from `z`
(`moveField (around U z) z 0`), the window of exit is a window of the translated domain `around U z`,
and the stored path starts at `0`: the path from `z` is `η + z`. This is the convention of
`flowLine_domain`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

/-- The coupling on `U` seen from `z`. -/
def seenExit (U : Window) (z : ℂ) (x : ExitPair U) : ExitPair (around U z) :=
  (x.1, moveField (around U z) z 0 x.2)

/-- The printed property of a coupling of the field on `U` and the path from `z`, up to the exit of
the window `V` of the translated domain. -/
def PrintedAt (p : Seed) (U : Window) (m : ℂ → ℝ) (z : ℂ) (V : Window) (J : Measure (ExitPair U)) :
    Prop :=
  AEMeasurable (seenExit U z) J ∧
  PrintedExitPrescription p (fun w => m (w+z)) V (J.map (seenExit U z))

/-- Existence (with the field a free field with mean `m` on `U`) and uniqueness of the law of the path
without its lift and the field, for every start point. -/
def PrintedStartStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ →
    IsConnected (points U) → Harmonic (points U) m → z ∈ points U →
    ∀ V : Window, exitWindow V (around U z) →
      (∃ J : Measure (ExitPair U), PrintedAt p U m z V J ∧ GFF J Prod.snd m) ∧
      (∀ J J' : Measure (ExitPair U), PrintedAt p U m z V J → PrintedAt p U m z V J' →
        let q := fun x : ExitPair U => (x.1.noLift (x.1.exitTime V), x.2)
        AEMeasurable q J ∧ AEMeasurable q J' ∧ J.map q = J'.map q)

theorem printed_start : PrintedStartStmt := by
  intro p hp U m z hG hU hc hm hz V hV
  set D := around U z with hDdef
  set m' : ℂ → ℝ := fun w => m (w+z) with hm'
  have hD : properData D m' := by
    have h := Lib.N30_2Around.properData_around (m := m) (z := z) 0 hG hU hc hm hz
    simpa only [add_zero] using h
  let pairE : ExitPair D ≃ᵐ ExitPair U :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl PlaneRay) (fieldFrom U z)
  have hsym : ⇑pairE.symm = seenExit U z := rfl
  refine ⟨?_, fun J J' hJ hJ' => ?_⟩
  · set K := exitJoint p m' V D with hK
    have hmem : PrintedExitPrescription p m' V K := printed_domain.1 p hp D m' hD V hV
    have hGK : GFF K Prod.snd m' := hmem.1
    have hprob : IsProbabilityMeasure K := hGK.1
    set J := K.map pairE with hJ
    have hseen : J.map (seenExit U z) = K := by
      rw [← hsym]
      exact pairE.map_symm_map
    refine ⟨J, ⟨?_, by rw [hseen]; exact hmem⟩, ?_⟩
    · rw [← hsym]
      exact pairE.symm.measurable.aemeasurable
    have hmc : ContinuousOn m (points U) := fun w hw =>
      (hm w hw).1.continuousAt.continuousWithinAt
    have hml : LocallyIntegrableOn m (points U) := hmc.locallyIntegrableOn U.isOpen.measurableSet
    have hm'l : LocallyIntegrableOn m' (points D) := Lib.N22_1Fin.locallyIntegrableOn_of_proper hD
    have h0 : K.map Prod.snd = gffLaw D m' := Lib.N27_4.link_gff_law hD.1.2 hm'l hGK
    have h1 : (gffLaw U m).map (moveField D z 0) = gffLaw D m' := by
      have h := Lib.N28_2Fin.moveField_law (z := z) (c := 0) hG hmc
      simpa only [add_zero] using h
    have h2 : J.map Prod.snd = gffLaw U m := by
      have e : J.map Prod.snd = (K.map Prod.snd).map (fieldFrom U z) := by
        rw [hJ, Measure.map_map measurable_snd pairE.measurable,
          Measure.map_map (fieldFrom U z).measurable measurable_snd]
        rfl
      rw [e, h0, ← h1]
      exact (fieldFrom U z).map_map_symm
    refine Lib.N22_1Fin.gff_map hml (Lib.N25_2.gff_gffLaw hG.2 hml)
      ((Measure.isProbabilityMeasure_map_iff pairE.measurable.aemeasurable).2 hprob)
      measurable_snd ?_
    rw [h2, Measure.map_id]
  · intro q
    have h := printed_domain.2 p hp D m' hD V hV (J.map (seenExit U z)) (J'.map (seenExit U z))
      hJ.2 hJ'.2
    dsimp only at h
    obtain ⟨ha, ha', he⟩ := h
    set q0 := fun x : ExitPair D => (x.1.noLift (x.1.exitTime V), x.2) with hq0
    set g : PlaneRay × Fld D ≃ᵐ PlaneRay × Fld U :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl PlaneRay) (fieldFrom U z) with hg
    have hq : q = g ∘ q0 ∘ seenExit U z := by
      funext x
      have hx : fieldFrom U z (moveField D z 0 x.2) = x.2 := (fieldFrom U z).apply_symm_apply x.2
      exact Prod.ext rfl hx.symm
    have key : ∀ L : Measure (ExitPair U), AEMeasurable (seenExit U z) L →
        AEMeasurable q0 (L.map (seenExit U z)) →
        AEMeasurable q L ∧ L.map q = ((L.map (seenExit U z)).map q0).map g := by
      intro L hs h0
      have h1 : AEMeasurable (q0 ∘ seenExit U z) L := h0.comp_aemeasurable hs
      refine ⟨hq ▸ g.measurable.comp_aemeasurable h1, ?_⟩
      rw [AEMeasurable.map_map_of_aemeasurable h0 hs, hq,
        AEMeasurable.map_map_of_aemeasurable g.measurable.aemeasurable h1]
    obtain ⟨k1, e1⟩ := key J hJ.1 ha
    obtain ⟨k2, e2⟩ := key J' hJ'.1 ha'
    exact ⟨k1, k2, by rw [e1, e2, he]⟩

end IGBlueprint.PrintedIV
