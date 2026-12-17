import IGBlueprint.Lib.N4_5StageRead
import IGBlueprint.Lib.N4_5ZR
import InteractingSLE.Spec.Sec7.Lemma71PinNull
import InteractingSLE.Spec.Restart.DomainMarkov

/-! The stopped driving observation at the end agrees, after null augmentation, with the
observation of the whole directed chord. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5EndChord

open IGBlueprint

/-- A regular stage of the ordinary ready coupling is read by a measurable function of the
directed chord. -/
theorem exists_stage_of_chord {Ω : Type} [mΩ : MeasurableSpace Ω]
    {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField} {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) :
    ∃ G : Curve → Stage, Measurable G ∧ ∀ᵐ ω ∂P, X ω = G (X ω).path := by
  obtain ⟨G, hGm, hG⟩ := N4_5StageRead.exists_stage_read w
  have hlaw := N4_5ZN.map_stageLaw hk.1 hw.1 hC hXm hfg
  have hsimple := n2_8 k w hk hw
  rw [← hlaw] at hsimple
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X)
    (F := F) (B := B) ⟨hC.1, hC.2.1.1⟩
  refine ⟨G, hGm, ?_⟩
  filter_upwards [hfg, hC.2.1.1.2.2.2.2, ae_of_ae_map hXm.aemeasurable hsimple, htr]
    with ω hω hr hs ht
  exact (hG (X ω) ⟨hω.1, hω.2, hr.1, hr.2.1, hr.2.2.1⟩ hs ht.2).symm

/-- Every finite-time driving observation is measurable for the chord observation after null
augmentation whenever a measurable stage is recovered from the chord almost surely. -/
theorem driveInfo_le_chord_null {Ω : Type} [mΩ : MeasurableSpace Ω]
    {w : Word} {P : Measure Ω} {X : Ω → Stage} (hXm : Measurable X)
    (r : RecordedDrive w X) {Z : Ω → Curve} (hZm : Measurable Z)
    {G : Curve → Stage} (hGm : Measurable G) (hGZ : X =ᵐ[P] G ∘ Z) :
    ∀ t : ℝ≥0, driveInfo P w X r t ≤ MeasurableSpace.comap Z inferInstance ⊔
      InteractingSLE.Ito.nullSets P := by
  let D : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
  let D' := D ⊔ InteractingSLE.Ito.nullSets P
  letI : MeasurableSpace Ω := mΩ
  have hD' : D' ≤ mΩ := sup_le hZm.comap_le (InteractingSLE.Ito.nullSets_le P)
  have hXobs : Measurable[D'] X := by
    refine N4_5N.measurable_of_ae_eq hD' (fun N hN h0 => ?_) hXm
      ((hGm.comp (comap_measurable Z)).mono le_sup_left le_rfl) hGZ
    exact (le_sup_right : InteractingSLE.Ito.nullSets P ≤ D') N
      (MeasurableSpace.measurableSet_generateFrom ⟨hN, h0⟩)
  have hbase (t : ℝ≥0) : InteractingSLE.killedDrivingFiltration r t ≤ D' := by
    change InteractingSLE.killedDrivingSigma _ _ _ _ t ≤ D'
    refine MeasurableSpace.generateFrom_le fun _ ⟨s, _, E, hE, he⟩ => ?_
    have hobs := @N2_3.isMeasurableKilledDriving_of w Ω D' (Stage.toDrive ∘ X)
      (N2_3.measurable_toDrive.comp hXobs)
    exact he ▸ hobs s E hE
  have hfil (t : ℝ≥0) : driveInfo P w X r t ≤ D' := by
    unfold driveInfo InteractingSLE.drivingFiltration
    refine (InteractingSLE.Restart.DomainMarkov.usualAugmentation_le_nullAugmented
      (P := P) (InteractingSLE.killedDrivingFiltration r) (show t < t + 1 by simp)).trans ?_
    rw [InteractingSLE.Ito.nullAugmented_apply]
    exact sup_le (hbase _) le_sup_right
  exact hfil

/-- Conditioning on the increasing stopped driving observations at the lifetime agrees with
conditioning on a measurable version of the chord. -/
theorem condExp_end_eq_chord {Ω : Type} [mΩ : MeasurableSpace Ω]
    {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField} {k : ℝ} (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (r : RecordedDrive w X) {S : ℕ → Ω → ℝ≥0∞}
    (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    {Z : Ω → Curve} (hZA : Measurable[⨆ n, (hS n).measurableSpace] Z)
    (hZe : ∀ᵐ ω ∂P, Z ω = (X ω).path)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → E} (hf : Integrable f P) :
    P[f | ⨆ n, (hS n).measurableSpace] =ᵐ[P] P[f | MeasurableSpace.comap Z inferInstance] := by
  have : IsProbabilityMeasure P := hC.1
  let A := ⨆ n, (hS n).measurableSpace
  let D : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
  let D' := D ⊔ InteractingSLE.Ito.nullSets P
  letI : MeasurableSpace Ω := mΩ
  have hA : A ≤ mΩ := iSup_le fun n => (hS n).measurableSpace_le
  have hDA : D ≤ A := hZA.comap_le
  obtain ⟨G, hGm, hG⟩ := exists_stage_of_chord hk hw hC hXm hfg
  have hGZ : X =ᵐ[P] G ∘ Z := by
    filter_upwards [hG, hZe] with ω hω he
    change X ω = G (Z ω)
    rw [he]
    exact hω
  have hfil := driveInfo_le_chord_null hXm r (hZA.mono hA le_rfl) hGm hGZ
  have hAD : A ≤ D' := iSup_le fun n => (hS n).measurableSpace_le'.trans (iSup_le hfil)
  exact InteractingSLE.Sec7.Lemma71S.condExp_ae_eq_of_le_sup_nullSets hDA hAD hA hf

end IGBlueprint.Lib.N4_5EndChord
