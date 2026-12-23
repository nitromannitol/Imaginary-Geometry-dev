import IGBlueprint.Lib.N43_1FinCell
import IGBlueprint.Lib.N25_7FinLaw
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N36_2FinWidGiv

/-!
# Node 36.2, step `RealizeStep`: an independent field, with the record held fixed

`of_cond`: an event which is almost sure under almost every conditional law is almost sure. `hold`: the field `F` is independent of the
record `Z`. If for almost every value of the record with the condition `C` a property of the field `F` is almost sure, and this property
with the actual record gives the event `E`, then `C` gives `E` almost surely. Only `E` has to be measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

variable {Ω X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] {P : Measure Ω}

/-- **From the conditional laws back**, under a condition which need not be measurable. -/
theorem of_cond [Nonempty Ω] [IsFiniteMeasure P] {old : Ω → X} {Q : X → Measure Ω} (hG : Given P old id Q) {E : Set Ω}
    (hE : NullMeasurableSet E P) {C : Ω → Prop} (h : ∀ᵐ x ∂P, C x → ∀ᵐ y ∂Q (old x), y ∈ E) : ∀ᵐ x ∂P, C x → x ∈ E := by
  obtain ⟨M, -, hM, hME⟩ := hE.compl.exists_measurable_superset_ae_eq
  have h1 : ∀ᵐ x ∂P, (x ∈ M ↔ x ∈ Eᶜ) := hME.mono fun x hx => iff_of_eq hx
  have h2 := ae_of_ae_map hG.1 (N43_1Fin.given_all hG h1)
  have hq := hG.2.2.1
  have hqe := ae_of_ae_map hG.1 hq.ae_eq_mk
  set A : Set X := {a | hq.mk Q a M = 0} with hA
  have hAm : MeasurableSet A := (Measure.measurable_coe hM).comp hq.measurable_mk (measurableSet_singleton 0)
  have h3 := hG.2.2.2.2 A M hAm hM
  have h4 : ∫⁻ ω in old ⁻¹' A, Q (old ω) M ∂P = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    refine (ae_restrict_iff'₀ (hG.1.nullMeasurableSet_preimage hAm)).2 ?_
    filter_upwards [hqe] with x hx hxA
    rw [hx]; exact hxA
  rw [h4] at h3
  filter_upwards [h1, h, h2, hqe, measure_eq_zero_iff_ae_notMem.1 h3] with x a b a2 a3 a4 hC
  by_contra hx
  refine a4 ⟨?_, a.2 hx⟩
  show hq.mk Q (old x) M = 0
  rw [← a3]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [b hC, a2] with y c d hy using (d.1 hy) c

/-- The case of a probability. -/
theorem hold_prob [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P] [StandardBorelSpace X'] {Z : Ω → X} {F : Ω → Y} {μ : Measure Y}
    [IsProbabilityMeasure μ] (hG : Given P Z F fun _ => μ) (hs : StdAe (P.map F)) {enc : X → X'} (henc : Measurable enc) {dec : X' → X}
    (hd : ∀ᵐ x ∂P, dec (enc (Z x)) = Z x) {Good : Ω → Y → Prop} {C : Ω → Prop} (h1 : ∀ᵐ x ∂P, C x → ∀ᵐ g ∂μ, Good x g) {E : Set Ω}
    (hE : NullMeasurableSet E P) (h2 : ∀ᵐ y ∂P, ∀ x, Z y = Z x → Good x (F y) → y ∈ E) : ∀ᵐ x ∂P, C x → x ∈ E := by
  have hF := hG.2.1
  have hoA : AEMeasurable (fun x => enc (Z x)) P := henc.comp_aemeasurable hG.1
  set old := hoA.mk _ with hold
  have hom : Measurable old := hoA.measurable_mk
  have hoe : ∀ᵐ x ∂P, enc (Z x) = old x := hoA.ae_eq_mk
  have hG' : Given P old F fun _ => μ := RMk.given_congr (given_less hG henc) hoe (EventuallyEq.refl _ _)
  have hQ := given_condDistrib (F := old) (G := (id : Ω → Ω)) hom.aemeasurable aemeasurable_id (P := P)
  set Q := condDistrib (id : Ω → Ω) old P with hQd
  -- the conditional law of the field
  have hP2 := (N25_7Fin.given_push (P := P) (F := old) hom.aemeasurable (R := (id : Ω → Ω)) aemeasurable_id
    (Φ := fun p => hF.mk F p.2) (hF.measurable_mk.comp measurable_snd) (G := F) hF.ae_eq_mk).1
  have h3 := N27_1Fin.given_unique hP2 hG' hs
  have h4 := ae_of_ae_map hom.aemeasurable (N43_1Fin.given_all hQ hF.ae_eq_mk)
  have h5 := ae_of_ae_map hom.aemeasurable (N43_1Fin.given_all hQ (hoe.and hd))
  have h6 := ae_of_ae_map hom.aemeasurable (N43_1Fin.given_all hQ h2)
  have h7 : ∀ᵐ x ∂P, ∀ᵐ y ∂Q (old x), old y = old x := by
    have hS : MeasurableSet {p : X' × Ω | old p.2 = p.1} := measurableSet_eq_fun (hom.comp measurable_snd) measurable_fst
    exact ae_of_ae_map hom.aemeasurable (N5_2Fin.ae_kernel_of_ae hQ hS (ae_of_all _ fun x => rfl))
  refine of_cond hQ hE ?_
  filter_upwards [h1, h3, h4, h5, h6, h7, hoe, hd] with x a1 a3 a4 a5 a6 a7 a8 a9 hC
  have b1 : ∀ᵐ y ∂Q (old x), Good x (hF.mk F y) := by
    have a3' : (Q (old x)).map (fun y => hF.mk F y) = μ := a3
    have a1 := a1 hC
    rw [← a3'] at a1
    exact ae_of_ae_map hF.measurable_mk.aemeasurable a1
  filter_upwards [b1, a4, a5, a6, a7] with y c1 c4 c5 c6 c7
  refine c6 x ?_ (c4 ▸ c1)
  rw [← c5.2, c5.1, c7, ← a8, a9]

theorem given_smul [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) (c : ℝ≥0∞) : Given (c • P) F G K := by
  refine ⟨h.1.smul_measure c, h.2.1.smul_measure c, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [Measure.map_smul (hf := h.1)]; exact h.2.2.1.smul_measure c
  · rw [Measure.map_smul (hf := h.1)]; exact Measure.ae_smul_measure h.2.2.2.1 c
  · rw [Measure.smul_apply, h.2.2.2.2 A B hA hB, Measure.restrict_smul, lintegral_smul_measure]

/-- **The record held fixed.** -/
theorem hold [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure P] [StandardBorelSpace X'] {Z : Ω → X} {F : Ω → Y} {μ : Measure Y}
    [IsProbabilityMeasure μ] (hG : Given P Z F fun _ => μ) (hs : ∀ Q : Measure Y, StdAe Q) {enc : X → X'} (henc : Measurable enc)
    {dec : X' → X} (hd : ∀ᵐ x ∂P, dec (enc (Z x)) = Z x) {Good : Ω → Y → Prop} {C : Ω → Prop} (h1 : ∀ᵐ x ∂P, C x → ∀ᵐ g ∂μ, Good x g) {E : Set Ω}
    (hE : NullMeasurableSet E P) (h2 : ∀ᵐ y ∂P, ∀ x, Z y = Z x → Good x (F y) → y ∈ E) : ∀ᵐ x ∂P, C x → x ∈ E := by
  by_cases h0 : P = 0
  · rw [h0]; exact ae_zero.symm ▸ Filter.eventually_bot
  have : NeZero P := ⟨h0⟩
  have ha : (P univ)⁻¹ • P ≪ P := Measure.smul_absolutelyContinuous
  have hb : P ≪ (P univ)⁻¹ • P := Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  exact hb.ae_le (hold_prob (given_smul hG _) (hs _) henc (ha.ae_le hd) (ha.ae_le h1) (hE.mono_ac ha) (ha.ae_le h2))

end IGBlueprint.Lib.N36_2Fin
