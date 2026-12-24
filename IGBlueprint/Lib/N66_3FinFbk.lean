import IGBlueprint.Lib.N66_3FinJnt
import IGBlueprint.Lib.N57_2FinTwr
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N14_4Fiber
import IGBlueprint.Lib.N29_8FinProc

/-!
# Node 66.3: free boundary kernels on the fibres

`Z` is read from a record `F`, and `κ` is a conditional law of the field given `Z`. `fib_ae`, `fib_same`: facts on almost every fibre. `fib_kern`: a
kernel given `F` is a kernel given `F` under the law on almost every fibre.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)

variable {P : Measure HField} [IsProbabilityMeasure P] {A : Type} [MeasurableSpace A] [StandardBorelSpace A] {Z : HField → A} {κ : A → Measure HField}

theorem std_ae {Q : Measure HField} : N22_1Fin.StdAe Q := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  exact ⟨HField, inferInstance, hsb, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

/-- The conditional law is the regular one. -/
theorem fib_reg (h : Given P Z id κ) : ∀ᵐ g ∂P, κ (Z g) = condDistrib (id : HField → HField) (h.1.mk Z) P (h.1.mk Z g) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  set Z1 := h.1.mk Z with hZ1
  have m1 : Measurable Z1 := h.1.measurable_mk
  have e1 : ∀ᵐ g ∂P, Z g = Z1 g := h.1.ae_eq_mk
  have h2 : Given P Z id fun z => condDistrib (id : HField → HField) Z1 P z := by
    refine ⟨h.1, aemeasurable_id, (condDistrib (id : HField → HField) Z1 P).measurable.aemeasurable, ae_of_all _ fun z => inferInstance, fun B C hB hC => ?_⟩
    have a1 : (Z ⁻¹' B : Set HField) =ᵐ[P] Z1 ⁻¹' B := by
      filter_upwards [e1] with g hg
      refine propext ?_
      show Z g ∈ B ↔ Z1 g ∈ B
      rw [hg]
    have a2 : ({g | Z g ∈ B ∧ id g ∈ C} : Set HField) =ᵐ[P] Z1 ⁻¹' B ∩ id ⁻¹' C := a1.inter (ae_eq_refl _)
    rw [measure_congr a2, Measure.restrict_congr_set a1, ← setLIntegral_preimage_condDistrib m1 aemeasurable_id hC hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e1] with g hg
    rw [hg]
  filter_upwards [N27_1Fin.given_unique h h2 std_ae, e1] with g a1 a2
  rw [a1, a2]

/-- **An almost sure fact on almost every fibre.** -/
theorem fib_ae (h : Given P Z id κ) {p : HField → Prop} (hp : ∀ᵐ g ∂P, p g) : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (Z g), p g' := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  filter_upwards [fib_reg h, N57_2Fin.cond_ae h.1.measurable_mk hp] with g a1 a2
  rw [a1]; exact a2

/-- **The record is constant on almost every fibre.** -/
theorem fib_same (h : Given P Z id κ) : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (Z g), Z g' = Z g := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have hnA : Nonempty A := ⟨Z 0⟩
  have e1 := h.1.ae_eq_mk
  filter_upwards [fib_reg h, N57_2Fin.cond_fibre h.1.measurable_mk (P := P), N57_2Fin.cond_ae h.1.measurable_mk e1, e1] with g a1 a2 a3 a4
  rw [a1]
  filter_upwards [a2, a3] with g' b1 b2
  rw [b2, b1, a4]

theorem fib_prob (h : Given P Z id κ) : ∀ᵐ g ∂P, IsProbabilityMeasure (κ (Z g)) := ae_of_ae_map h.1 h.2.2.2.1

theorem fib_read {J : Measure HField} {Y : Type} [MeasurableSpace Y] {F F' : HField → Y} (h : ∀ᵐ g ∂J, F g = F' g) : readSigma J F = readSigma J F' :=
  le_antisymm (N26_1Fin.readSigma_mono (f := id) measurable_id (by filter_upwards [h] with g hg using hg.symm))
    (N26_1Fin.readSigma_mono (f := id) measurable_id h)

/-- **A kernel on almost every fibre.** -/
theorem fib_kern (h : Given P Z id κ) {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {F : HField → Y} {S : Y → Set ℂ} {M : HField → HField}
    (hF : Kern P F S M) {p : Y → A} (hp : Measurable p) (hpF : ∀ᵐ g ∂P, p (F g) = Z g) :
    ∀ᵐ g ∂P, AEMeasurable F (κ (Z g)) ∧ ∀ φ : HTest, ∀ᵐ g' ∂κ (Z g),
      condExp (readSigma (κ (Z g)) F) (κ (Z g)) (fun x : HField => cis (x φ)) g' = charGaussian (M g' φ) (greenCov (H \ S (F g')) φ φ) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have hnY : Nonempty Y := ⟨F 0⟩
  set F1 := hF.meas.mk F with hF1
  have m1 : Measurable F1 := hF.meas.measurable_mk
  have e1 : ∀ᵐ g ∂P, F g = F1 g := hF.meas.ae_eq_mk
  let L : Y → Measure HField := fun y => condDistrib (id : HField → HField) F1 P y
  have hL1 : Given P F1 id L := by
    refine ⟨m1.aemeasurable, aemeasurable_id, (condDistrib (id : HField → HField) F1 P).measurable.aemeasurable, ae_of_all _ fun z => inferInstance, fun B C hB hC => ?_⟩
    exact (setLIntegral_preimage_condDistrib m1 aemeasurable_id hC hB).symm
  -- the characters
  have hgr : GreenGiven P (readSigma P F1) id M fun g => H \ S (F g) := by rw [← fib_read e1]; exact hF.green
  have hch := N27_3K1.fib_char (U := hWin) N29_8Fin.adm hL1 (A := fun g => H \ S (F g)) (by filter_upwards [hF.isOpen] with g hg using ⟨hg, sdiff_subset⟩) hgr
  -- the conditional law given the coarser record
  have m2 : Measurable (p ∘ F1) := hp.comp m1
  have e2 : ∀ᵐ g ∂P, p (F1 g) = Z g := by filter_upwards [e1, hpF] with g a1 a2; rw [← a1, a2]
  have hK2 : Given P (p ∘ F1) id κ := by
    obtain ⟨-, a2, a3, a4, a5⟩ := h
    have em : P.map (p ∘ F1) = P.map Z := Measure.map_congr e2
    refine ⟨m2.aemeasurable, a2, em ▸ a3, em ▸ a4, fun B C hB hC => ?_⟩
    have b1 : ((p ∘ F1) ⁻¹' B : Set HField) =ᵐ[P] Z ⁻¹' B := by
      filter_upwards [e2] with g hg
      refine propext ?_
      show p (F1 g) ∈ B ↔ Z g ∈ B
      rw [hg]
    have b2 : ({g | (p ∘ F1) g ∈ B ∧ id g ∈ C} : Set HField) =ᵐ[P] ({g | Z g ∈ B ∧ id g ∈ C} : Set HField) := b1.inter (ae_eq_refl _)
    rw [measure_congr b2, a5 B C hB hC, Measure.restrict_congr_set b1]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e2] with g hg
    show _ = κ (p (F1 g)) C
    rw [hg]
  have hK3 : Given P (p ∘ F1) id fun z => condDistrib (id : HField → HField) (p ∘ F1) P z :=
    ⟨m2.aemeasurable, aemeasurable_id, (condDistrib (id : HField → HField) (p ∘ F1) P).measurable.aemeasurable, ae_of_all _ fun z => inferInstance,
      fun B C hB hC => (setLIntegral_preimage_condDistrib m2 aemeasurable_id hC hB).symm⟩
  have h1 := ae_of_ae_map m2.aemeasurable (N14_4.ae_given_condDistrib m1 measurable_id hp hL1)
  filter_upwards [h1, N27_1Fin.given_unique hK2 hK3 std_ae, e2, fib_ae h e1, fib_ae h hch, fib_prob h] with g a1 a2 a3 a4 a5 a6
  have e3 : κ (Z g) = condDistrib (id : HField → HField) (p ∘ F1) P ((p ∘ F1) g) := by rw [← a2]; show _ = κ (p (F1 g)); rw [a3]
  have a1' : Given (κ (Z g)) F1 id L := by rw [e3]; exact a1
  refine ⟨⟨F1, m1, a4⟩, fun φ => ?_⟩
  have hm : Measurable fun x : HField => cis (x φ) := N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have h2 := N27_3K1.fib_condExp a1' hm fun x => (N29_8Fin.norm_cis _).le
  rw [fib_read a4]
  filter_upwards [h2, a5] with g' b1 b2
  exact b1.trans (b2 φ)

end IGBlueprint.Lib.N66_3Fin
