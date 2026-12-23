import IGBlueprint.Lib.N79_1RulPts
import IGBlueprint.Lib.N7_4BayesRestrict
import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N7_3FinRec
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N22_1FinRsQ
import IGBlueprint.Lib.N1_1RestartJoin

/-!
# Node 79.1, step 1b: selection of the pairs which cross

`rules_side`: if for almost every held line the moving line has the law `FreeLaw`, then the selected pair has the conditional law
`crossingKernel`. The event of a crossing is, up to a null set, the event that both lines land in their receivers, and this one is
measurable and splits into a condition on the held line and one on the moving line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

attribute [local instance] N22_1Fin.fldStd

theorem measurable_held (second : Bool) : Measurable (held second) := by
  cases second
  · exact measurable_snd
  · exact measurable_fst

theorem measurable_moved (second : Bool) : Measurable (moved second) := by
  cases second
  · exact measurable_fst
  · exact measurable_snd

theorem pair_eq (second : Bool) (x : DirectedPair) : pair second (held second x) (moved second x) = x := by
  cases second <;> rfl

theorem crossing_iff (I : AnnularCut) (second : Bool) (x : DirectedPair) : I.crossing x ↔
    I.ordered x ∧ (held second x).finish ∈ I.receive (!second) ∧ (moved second x).finish ∈ I.receive second := by
  cases second
  · exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
  · exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem measurable_finish : Measurable fun c : Curve => c.finish :=
  N1_1.measurable_finish

/-- An almost sure property passes to the image law, without a measurability condition on it. -/
theorem push {Ω C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C] [StandardBorelSpace C] {P : Measure Ω}
    [IsFiniteMeasure P] {E : Ω → C} (hE : AEMeasurable E P) {T : C → Prop} (h : ∀ᵐ ω ∂P, T (E ω)) : ∀ᵐ x ∂P.map E, T x := by
  rw [Measure.map_congr hE.ae_eq_mk]
  refine AeFactor.ae_map_of_ae hE.measurable_mk ?_
  filter_upwards [h, hE.ae_eq_mk] with ω h2 h3
  rwa [← h3]

/-- A conditional law of functions of `f` is one under the image law of `f`. -/
theorem given_image {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {f : Ω → Ω'} (hf : AEMeasurable f P) {F : Ω' → X} {G : Ω' → Y} (hF : Measurable F) (hG : Measurable G)
    {k : X → Measure Y} (h : Given P (fun ω => F (f ω)) (fun ω => G (f ω)) k) : Given (P.map f) F G k := by
  have e : (P.map f).map F = P.map fun ω => F (f ω) := AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hf
  refine ⟨hF.aemeasurable, hG.aemeasurable, e ▸ h.2.2.1, e ▸ h.2.2.2.1, fun A B hA hB => ?_⟩
  have hs : MeasurableSet {ω | F ω ∈ A ∧ G ω ∈ B} := (hF hA).inter (hG hB)
  rw [Measure.map_apply_of_aemeasurable hf hs]
  refine (h.2.2.2.2 A B hA hB).trans ?_
  have hk : AEMeasurable (fun x => k x B) ((P.map f).map F) := (Measure.measurable_coe hB).comp_aemeasurable (e ▸ h.2.2.1)
  have h1 : AEMeasurable (fun ω' => k (F ω') B) (P.map f) := hk.comp_aemeasurable hF.aemeasurable
  rw [Measure.restrict_map_of_aemeasurable hf (hF hA), lintegral_map' (Measure.restrict_map_of_aemeasurable hf (hF hA) ▸
    h1.restrict) hf.restrict]
  rfl

/-- **`FreeLaw` conditioned on the landing is `crossingKernel`.** -/
theorem kernel_of_free {p : PairParameters} {I : AnnularCut} {second : Bool} {A : Curve} {ν : Measure Curve}
    (h : FreeLaw p I second A ν) (hA : A.finish ∈ I.receive (!second)) (h0 : 0 < ν {B | B.finish ∈ I.receive second}) :
    I.crossingKernel p A second (normalize (ν.restrict {B | B.finish ∈ I.receive second})) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hh : ∀ B, held second (pair second A B) = A := fun B => by cases second <;> rfl
  have hv : ∀ B, moved second (pair second A B) = B := fun B => by cases second <;> rfl
  have e : {B | (∃ D ∈ I.disks A second, I.firstMatch D second B) ∧ I.crossing (pair second A B)} =ᵐ[ν]
      {B | B.finish ∈ I.receive second} := by
    filter_upwards [h5, h6] with B h7 h8
    refine propext ⟨fun h9 => ?_, fun h9 => ?_⟩
    · have := ((crossing_iff I second _).1 h9.2).2.2
      rw [hv] at this; exact this
    · have h10 : I.crossing (pair second A B) := (crossing_iff I second _).2 ⟨h7, by rw [hh]; exact hA, by rw [hv]; exact h9⟩
      exact ⟨h8 h10, h10⟩
  exact ⟨ν, h1, h2, h3, h4, h5, by rw [← measure_congr e] at h0; exact h0, by rw [← Measure.restrict_congr_set e]; rfl⟩

/-- **The selected pair from the law of the moving line for almost every held line.** -/
theorem rules_side (hR : ReceiveStep) {p : PairParameters} {I : AnnularCut} (hI : I.marked) (second : Bool)
    (hP : IsProbabilityMeasure (I.gaussian p)) (hE : AEMeasurable (I.experiment p) (I.gaussian p))
    (hpos : 0 < I.successProbability p) {K : Curve → Measure (Fld I.window)} (hK : Version p I second K)
    (hord : ∀ᵐ h ∂onHeld p I second, (moved second (I.experiment p h)).finish ∈ I.oneEdge → I.ordered (I.experiment p h))
    (hfree : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      FreeLaw p I second A ((K A).map fun h => moved second (I.experiment p h))) :
    IsProbabilityMeasure (I.selected p) ∧ (∀ᵐ x ∂I.selected p, I.crossing x) ∧
      Conditional (I.selected p) (held second) (moved second) (fun A => I.crossingKernel p A second) := by
  set P := I.gaussian p with hPd
  set E := I.experiment p with hEd
  have mH := measurable_held second
  have mV := measurable_moved second
  have sH : MeasurableSet {x : DirectedPair | (held second x).finish ∈ I.receive (!second)} := (measurable_finish.comp mH) (hR I hI _)
  have sB : MeasurableSet {B : Curve | B.finish ∈ I.receive second} := measurable_finish (hR I hI _)
  have sV : MeasurableSet {x : DirectedPair | (moved second x).finish ∈ I.receive second} := mV sB
  have hsub : ∀ z ∈ I.receive second, z ∈ I.oneEdge := fun z hz => hz.1
  have hE1 : AEMeasurable E (onHeld p I second) := hE.restrict
  -- crossing is the landing of both lines
  have h1 : ∀ᵐ x ∂P.map E, (held second x).finish ∈ I.receive (!second) → (moved second x).finish ∈ I.oneEdge → I.ordered x := by
    refine push hE ?_
    exact (ae_restrict_iff'₀ (hE.nullMeasurableSet_preimage sH)).1 hord
  have h2 : {x | I.crossing x} =ᵐ[P.map E] ({x | (moved second x).finish ∈ I.receive second} ∩
      {x | (held second x).finish ∈ I.receive (!second)} : Set DirectedPair) := by
    filter_upwards [h1] with x h3
    exact propext ⟨fun h4 => ⟨((crossing_iff I second x).1 h4).2.2, ((crossing_iff I second x).1 h4).2.1⟩,
      fun h4 => (crossing_iff I second x).2 ⟨h3 h4.2 (hsub _ h4.1), h4.2, h4.1⟩⟩
  have hon : (onHeld p I second).map E = (P.map E).restrict {x | (held second x).finish ∈ I.receive (!second)} :=
    (Measure.restrict_map_of_aemeasurable hE sH).symm
  have hsel : I.selected p =
      normalize (((onHeld p I second).map E).restrict {x | (held second x, moved second x) ∈ {z : Curve × Curve | z.2.finish ∈ I.receive second}}) := by
    unfold AnnularCut.selected
    rw [Measure.restrict_congr_set h2, hon]
    exact congrArg normalize (Measure.restrict_restrict sV).symm
  -- the conditional law before the selection
  have hK1 := N73_1Fin.given_map_right hK (φ := fun h => moved second (hE.mk E h)) (mV.comp hE.measurable_mk)
  have hmk : (fun h => moved second (hE.mk E h)) =ᵐ[onHeld p I second] fun h => moved second (E h) :=
    (ae_restrict_of_ae hE.ae_eq_mk).mono fun h h3 => congrArg (moved second) h3.symm
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hNe : Nonempty (Fld I.window) := ⟨0⟩
  have hk : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (E h)),
      (K A).map (fun h => moved second (hE.mk E h)) = (K A).map fun h => moved second (E h) := by
    have h3 := N8_1Fin.given_ae hK (p := fun z => moved second (hE.mk E z.2) = moved second (E z.2)) hmk
    exact push (T := fun A => (K A).map (fun h => moved second (hE.mk E h)) = (K A).map fun h => moved second (E h)) hK.1
      (h3.mono fun ω h4 => Measure.map_congr h4)
  have hK2 : Given ((onHeld p I second).map E) (held second) (moved second) fun A => (K A).map fun h => moved second (E h) := by
    refine given_image hE1 mH mV ?_
    exact N7_3Fin.given_congr (RMk.given_congr hK1 .rfl hmk) hk
  have hm : (onHeld p I second).map (fun h => held second (E h)) = ((onHeld p I second).map E).map (held second) :=
    (AEMeasurable.map_map_of_aemeasurable mH.aemeasurable hE1).symm
  have hp1 : 0 < ((onHeld p I second).map E) {x | (held second x, moved second x) ∈ {z : Curve × Curve | z.2.finish ∈ I.receive second}} := by
    rw [hon]
    refine lt_of_lt_of_eq ?_ (Measure.restrict_apply sV).symm
    refine hpos.trans_le ?_
    rw [Measure.map_apply_of_aemeasurable hE (sV.inter sH)]
    exact measure_mono fun h h3 => ⟨((crossing_iff I second _).1 h3).2.2, ((crossing_iff I second _).1 h3).2.1⟩
  have hNc : Nonempty Curve := ⟨default⟩
  have hfin2 : IsFiniteMeasure ((onHeld p I second).map E) := Measure.isFiniteMeasure_map _ _
  obtain ⟨g1, g2, g3⟩ := N7_4.given_normalize_restrict mH mV hK2 (Q := {z : Curve × Curve | z.2.finish ∈ I.receive second})
    (measurable_snd sB) hp1
  rw [← hsel] at g1 g2 g3
  have hac : I.selected p ≪ ((onHeld p I second).map E) := by
    rw [hsel]; exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
  refine ⟨g1, ?_, _, g3, ?_⟩
  · have h3 : ∀ᵐ x ∂I.selected p, x ∈ ({x | (moved second x).finish ∈ I.receive second} ∩
        {x | (held second x).finish ∈ I.receive (!second)} : Set DirectedPair) := by
      unfold AnnularCut.selected
      rw [Measure.restrict_congr_set h2]
      exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (sV.inter sH))
    have h4 : I.selected p ≪ P.map E := hac.trans (by rw [hon]; exact Measure.restrict_le_self.absolutelyContinuous)
    filter_upwards [h3, h4.ae_le h1] with x h5 h6
    exact (crossing_iff I second x).2 ⟨h6 h5.2 (hsub _ h5.1), h5.2, h5.1⟩
  · have h3 : ∀ᵐ A ∂((onHeld p I second).map E).map (held second), A.finish ∈ I.receive (!second) := by
      refine (ae_map_iff mH.aemeasurable (measurable_finish (hR I hI _))).2 ?_
      rw [hon]; exact ae_restrict_mem sH
    rw [hm] at hfree
    have hac2 := hac.map mH
    filter_upwards [g2, hac2.ae_le hfree, hac2.ae_le h3] with A h4 h5 h6
    exact kernel_of_free h5 h6 h4.1

end IGBlueprint.Lib.N79_1Rul
