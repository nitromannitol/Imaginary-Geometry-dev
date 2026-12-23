import IGBlueprint.Lib.N57_2FinTwr
import IGBlueprint.Lib.N72_4FinAsm

/-!
# Node 72.6: two observations, one finer than the other

`two_level`: for a space with a code in a standard Borel space there are conditional laws given `Z` and given `(Z, T)`, and the laws given `Z` are the
averages of the laws given `(Z, T)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (cond_tower)

variable {Ω O S Y : Type} [MeasurableSpace Ω] [MeasurableSpace O] [StandardBorelSpace O] [Nonempty O] [MeasurableSpace S] [MeasurableSpace Y]
variable {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → O} {e : O → Ω}

/-- The law given `F`, read in the code. -/
def cdl (Q : Measure O) [IsFiniteMeasure Q] (e : O → Ω) (F : Ω → S) (s : S) : Measure Ω :=
  (condDistrib (id : O → O) (F ∘ e) Q s).map e

omit [StandardBorelSpace O] [Nonempty O] [IsProbabilityMeasure P] in
theorem dec_map (hc : Measurable c) (he : Measurable e) (h : ∀ᵐ x ∂P, e (c x) = x) : (P.map c).map e = P := by
  rw [Measure.map_map he hc]
  exact (Measure.map_congr h).trans Measure.map_id

theorem cdl_given (hc : Measurable c) (he : Measurable e) (h : ∀ᵐ x ∂P, e (c x) = x) {F F1 : Ω → S} (hF1 : Measurable F1) (hF : F =ᵐ[P] F1) :
    Given P F id (cdl (P.map c) e F1) := by
  have hp : IsProbabilityMeasure (P.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hV : Measurable (F1 ∘ e) := hF1.comp he
  have hl : Measurable (cdl (P.map c) e F1) := (Measure.measurable_map _ he).comp (condDistrib (id : O → O) (F1 ∘ e) (P.map c)).measurable
  refine ⟨hF1.aemeasurable.congr hF.symm, aemeasurable_id, hl.aemeasurable,
    ae_of_all _ fun s => (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance, fun A B hA hB => ?_⟩
  have e1 : (F ⁻¹' A : Set Ω) =ᵐ[P] F1 ⁻¹' A := by
    filter_upwards [hF] with x hx
    refine propext ?_
    show F x ∈ A ↔ F1 x ∈ A
    rw [hx]
  have e2 : ({x | F x ∈ A ∧ id x ∈ B} : Set Ω) =ᵐ[P] F1 ⁻¹' A ∩ B := e1.inter (ae_eq_refl _)
  rw [measure_congr e2, Measure.restrict_congr_set e1]
  have h1 : ∫⁻ x in F1 ⁻¹' A, cdl (P.map c) e F1 (F x) B ∂P = ∫⁻ x in F1 ⁻¹' A, cdl (P.map c) e F1 (F1 x) B ∂P :=
    lintegral_congr_ae (ae_restrict_of_ae (hF.mono fun x hx => by show cdl (P.map c) e F1 (F x) B = _; rw [hx]))
  have hm : Measurable fun x => cdl (P.map c) e F1 (F1 x) B := (Measure.measurable_coe hB).comp (hl.comp hF1)
  have h3 : ∀ f : Ω → ℝ≥0∞, Measurable f → ∫⁻ x in F1 ⁻¹' A, f x ∂P = ∫⁻ o in (F1 ∘ e) ⁻¹' A, f (e o) ∂P.map c := fun f hf => by
    conv_lhs => rw [← dec_map hc he h]
    rw [Measure.restrict_map he (hF1 hA), lintegral_map hf he]
    rfl
  have h4 : P (F1 ⁻¹' A ∩ B) = P.map c (e ⁻¹' (F1 ⁻¹' A ∩ B)) := by
    conv_lhs => rw [← dec_map hc he h]
    exact Measure.map_apply he ((hF1 hA).inter hB)
  rw [h1, h3 _ hm, h4]
  have h2 := setLIntegral_preimage_condDistrib (μ := P.map c) hV (aemeasurable_id (α := O)) (he hB) hA
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · rfl
  · refine lintegral_congr fun o => ?_
    exact (Measure.map_apply he hB).symm

/-- **Two levels of observation.** -/
theorem two_level [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace Y] [Nonempty Y] (hc : Measurable c) (he : Measurable e)
    (h : ∀ᵐ x ∂P, e (c x) = x) {Z : Ω → S} {T : Ω → Y} (hZ : AEMeasurable Z P) (hT : AEMeasurable T P) :
    ∃ (κ : S → Measure Ω) (ν : S × Y → Measure Ω), Given P Z id κ ∧ Given P (fun x => (Z x, T x)) id ν ∧ (∀ z, IsProbabilityMeasure (κ z)) ∧
      (∀ v, IsProbabilityMeasure (ν v)) ∧ ∀ᵐ z ∂P.map Z, ∀ B, MeasurableSet B → ∫⁻ y, ν (Z y, T y) B ∂κ z = κ z B := by
  have hp : IsProbabilityMeasure (P.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  set Z1 := hZ.mk Z
  set T1 := hT.mk T
  have hZ1 : Measurable Z1 := hZ.measurable_mk
  have hT1 : Measurable T1 := hT.measurable_mk
  let V1 : Ω → S × Y := fun x => (Z1 x, T1 x)
  have hV1 : Measurable V1 := hZ1.prodMk hT1
  have eV : (fun x => (Z x, T x)) =ᵐ[P] V1 := by
    filter_upwards [hZ.ae_eq_mk, hT.ae_eq_mk] with x h1 h2
    exact Prod.ext h1 h2
  have g1 := cdl_given hc he h hZ1 hZ.ae_eq_mk
  have g2 := cdl_given hc he h hV1 eV
  refine ⟨cdl (P.map c) e Z1, cdl (P.map c) e V1, g1, g2, fun z => (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance,
    fun z => (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance, ?_⟩
  have ht := cond_tower (P := P.map c) (hV1.comp he) (hZ1.comp he) (ψ := Prod.fst) (ae_of_all _ fun _ => rfl)
  have e1 : P.map Z = (P.map c).map (Z1 ∘ e) := by
    rw [Measure.map_congr hZ.ae_eq_mk]
    exact (congrArg (Measure.map Z1) (dec_map hc he h)).symm.trans (Measure.map_map hZ1 he)
  have ht' : ∀ᵐ z ∂P.map Z, ∀ B, MeasurableSet B → ∫⁻ y, cdl (P.map c) e V1 (V1 y) B ∂cdl (P.map c) e Z1 z = cdl (P.map c) e Z1 z B := by
    rw [e1]
    refine AeFactor.ae_map_of_ae (hZ1.comp he) ?_
    filter_upwards [ht] with o ho B hB
    have h3 := ho _ (he hB)
    have hm : Measurable fun y => cdl (P.map c) e V1 (V1 y) B :=
      (Measure.measurable_coe hB).comp (((Measure.measurable_map _ he).comp (condDistrib (id : O → O) (V1 ∘ e) (P.map c)).measurable).comp hV1)
    unfold cdl at hm ⊢
    rw [lintegral_map hm he, Measure.map_apply he hB, ← h3]
    exact lintegral_congr fun o' => Measure.map_apply he hB
  filter_upwards [ht', N72_4Fin.fibre_map g1 eV] with z h1 h2 B hB
  rw [← h1 B hB]
  exact lintegral_congr_ae (h2.mono fun y hy => by show cdl (P.map c) e V1 (Z y, T y) B = _; rw [show (Z y, T y) = V1 y from hy])

end IGBlueprint.Lib.N72_6Fin
