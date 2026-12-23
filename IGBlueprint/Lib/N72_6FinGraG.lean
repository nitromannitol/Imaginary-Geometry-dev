import IGBlueprint.Lib.N66_3FinFbk

/-!
# Node 72.6, `GraphStep`: free boundary kernels on the fibres, for a field on any probability space

`KernO` is `N43_5Fin.Kern` for a field `h` on a space `Ω`, so that the record may contain more than the field. `fib_kern` as in `N66_3FinFbk`: a kernel given the
record `F` is a kernel given `F` under almost every conditional law given a function `Z` of the record.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint IGBlueprint.Lib

/-- A record `F` with a removed set `S` read from it, a mean `T` and the free boundary kernel of the field `h` off `S`. -/
structure KernO {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → HField) {Y : Type} [MeasurableSpace Y] (F : Ω → Y) (S : Y → Set ℂ) (T : Ω → HField) :
    Prop where
  meas : AEMeasurable F P
  sets : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O}
  isOpen : ∀ᵐ ω ∂P, IsOpen (H \ S (F ω))
  green : GreenGiven P (readSigma P F) h T (fun ω => H \ S (F ω))
  harm : ∀ᵐ ω ∂P, HarmonicDist (T ω) (H \ S (F ω))

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Type} [MeasurableSpace A] [StandardBorelSpace A]
  {Z : Ω → A} {κ : A → Measure Ω}

theorem std_ae {Q : Measure Ω} : N22_1Fin.StdAe Q := ⟨Ω, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P] in
/-- The conditional law of a function. -/
theorem given_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F : Ω → X} {L : X → Measure Ω} {h : Ω → Y} (hh : Measurable h) (hL : Given P F id L) :
    Given P F h fun x => (L x).map h := by
  refine ⟨hL.1, hh.aemeasurable, (Measure.measurable_map _ hh).comp_aemeasurable hL.2.2.1, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [hL.2.2.2.1] with s hs
    exact (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 hs
  · refine (hL.2.2.2.2 A (h ⁻¹' B) hA (hh hB)).trans (lintegral_congr fun x => ?_)
    exact (Measure.map_apply hh hB).symm

/-- The conditional law is the regular one. -/
theorem fib_reg (h : Given P Z id κ) : ∀ᵐ g ∂P, κ (Z g) = condDistrib (id : Ω → Ω) (h.1.mk Z) P (h.1.mk Z g) := by

  set Z1 := h.1.mk Z with hZ1
  have m1 : Measurable Z1 := h.1.measurable_mk
  have e1 : ∀ᵐ g ∂P, Z g = Z1 g := h.1.ae_eq_mk
  have h2 : Given P Z id fun z => condDistrib (id : Ω → Ω) Z1 P z := by
    refine ⟨h.1, aemeasurable_id, (condDistrib (id : Ω → Ω) Z1 P).measurable.aemeasurable, ae_of_all _ fun z => inferInstance, fun B C hB hC => ?_⟩
    have a1 : (Z ⁻¹' B : Set Ω) =ᵐ[P] Z1 ⁻¹' B := by
      filter_upwards [e1] with g hg
      refine propext ?_
      show Z g ∈ B ↔ Z1 g ∈ B
      rw [hg]
    have a2 : ({g | Z g ∈ B ∧ id g ∈ C} : Set Ω) =ᵐ[P] Z1 ⁻¹' B ∩ id ⁻¹' C := a1.inter (ae_eq_refl _)
    rw [measure_congr a2, Measure.restrict_congr_set a1, ← setLIntegral_preimage_condDistrib m1 aemeasurable_id hC hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e1] with g hg
    rw [hg]
  filter_upwards [N27_1Fin.given_unique h h2 std_ae, e1] with g a1 a2
  rw [a1, a2]

/-- **An almost sure fact on almost every fibre.** -/
theorem fib_ae (h : Given P Z id κ) {p : Ω → Prop} (hp : ∀ᵐ g ∂P, p g) : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (Z g), p g' := by

  filter_upwards [fib_reg h, N57_2Fin.cond_ae h.1.measurable_mk hp] with g a1 a2
  rw [a1]; exact a2

/-- **The record is constant on almost every fibre.** -/
theorem fib_same (h : Given P Z id κ) : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (Z g), Z g' = Z g := by

  have hnA : Nonempty A := ⟨Z (Classical.arbitrary Ω)⟩
  have e1 := h.1.ae_eq_mk
  filter_upwards [fib_reg h, N57_2Fin.cond_fibre h.1.measurable_mk (P := P), N57_2Fin.cond_ae h.1.measurable_mk e1, e1] with g a1 a2 a3 a4
  rw [a1]
  filter_upwards [a2, a3] with g' b1 b2
  rw [b2, b1, a4]

theorem fib_prob (h : Given P Z id κ) : ∀ᵐ g ∂P, IsProbabilityMeasure (κ (Z g)) := ae_of_ae_map h.1 h.2.2.2.1

theorem fib_read {J : Measure Ω} {Y : Type} [MeasurableSpace Y] {F F' : Ω → Y} (h : ∀ᵐ g ∂J, F g = F' g) : readSigma J F = readSigma J F' :=
  le_antisymm (N26_1Fin.readSigma_mono (f := id) measurable_id (by filter_upwards [h] with g hg using hg.symm))
    (N26_1Fin.readSigma_mono (f := id) measurable_id h)

/-- **A kernel on almost every fibre.** -/
theorem fib_kern (h : Given P Z id κ) {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {h' : Ω → HField} (hh : Measurable h') {F : Ω → Y} {S : Y → Set ℂ}
    {M : Ω → HField} (hF : KernO P h' F S M) {p : Y → A} (hp : Measurable p) (hpF : ∀ᵐ g ∂P, p (F g) = Z g) :
    ∀ᵐ g ∂P, AEMeasurable F (κ (Z g)) ∧ ∀ φ : HTest, ∀ᵐ g' ∂κ (Z g),
      condExp (readSigma (κ (Z g)) F) (κ (Z g)) (fun x => cis (h' x φ)) g' = charGaussian (M g' φ) (greenCov (H \ S (F g')) φ φ) := by

  have hnY : Nonempty Y := ⟨F (Classical.arbitrary Ω)⟩
  set F1 := hF.meas.mk F with hF1
  have m1 : Measurable F1 := hF.meas.measurable_mk
  have e1 : ∀ᵐ g ∂P, F g = F1 g := hF.meas.ae_eq_mk
  let L : Y → Measure Ω := fun y => condDistrib (id : Ω → Ω) F1 P y
  have hL1 : Given P F1 id L := by
    refine ⟨m1.aemeasurable, aemeasurable_id, (condDistrib (id : Ω → Ω) F1 P).measurable.aemeasurable, ae_of_all _ fun z => inferInstance, fun B C hB hC => ?_⟩
    exact (setLIntegral_preimage_condDistrib m1 aemeasurable_id hC hB).symm
  -- the characters
  have hgr : GreenGiven P (readSigma P F1) h' M fun g => H \ S (F g) := by rw [← fib_read e1]; exact hF.green
  have hch := N27_3K1.fib_char (U := hWin) N29_8Fin.adm (given_map hh hL1) (A := fun g => H \ S (F g)) (by filter_upwards [hF.isOpen] with g hg using ⟨hg, sdiff_subset⟩) hgr
  -- the conditional law given the coarser record
  have m2 : Measurable (p ∘ F1) := hp.comp m1
  have e2 : ∀ᵐ g ∂P, p (F1 g) = Z g := by filter_upwards [e1, hpF] with g a1 a2; rw [← a1, a2]
  have hK2 : Given P (p ∘ F1) id κ := by
    obtain ⟨-, a2, a3, a4, a5⟩ := h
    have em : P.map (p ∘ F1) = P.map Z := Measure.map_congr e2
    refine ⟨m2.aemeasurable, a2, em ▸ a3, em ▸ a4, fun B C hB hC => ?_⟩
    have b1 : ((p ∘ F1) ⁻¹' B : Set Ω) =ᵐ[P] Z ⁻¹' B := by
      filter_upwards [e2] with g hg
      refine propext ?_
      show p (F1 g) ∈ B ↔ Z g ∈ B
      rw [hg]
    have b2 : ({g | (p ∘ F1) g ∈ B ∧ id g ∈ C} : Set Ω) =ᵐ[P] ({g | Z g ∈ B ∧ id g ∈ C} : Set Ω) := b1.inter (ae_eq_refl _)
    rw [measure_congr b2, a5 B C hB hC, Measure.restrict_congr_set b1]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e2] with g hg
    show _ = κ (p (F1 g)) C
    rw [hg]
  have hK3 : Given P (p ∘ F1) id fun z => condDistrib (id : Ω → Ω) (p ∘ F1) P z :=
    ⟨m2.aemeasurable, aemeasurable_id, (condDistrib (id : Ω → Ω) (p ∘ F1) P).measurable.aemeasurable, ae_of_all _ fun z => inferInstance,
      fun B C hB hC => (setLIntegral_preimage_condDistrib m2 aemeasurable_id hC hB).symm⟩
  have h1 := ae_of_ae_map m2.aemeasurable (N14_4.ae_given_condDistrib m1 measurable_id hp hL1)
  filter_upwards [h1, N27_1Fin.given_unique hK2 hK3 std_ae, e2, fib_ae h e1, fib_ae h hch, fib_prob h] with g a1 a2 a3 a4 a5 a6
  have e3 : κ (Z g) = condDistrib (id : Ω → Ω) (p ∘ F1) P ((p ∘ F1) g) := by rw [← a2]; show _ = κ (p (F1 g)); rw [a3]
  have a1' : Given (κ (Z g)) F1 id L := by rw [e3]; exact a1
  refine ⟨⟨F1, m1, a4⟩, fun φ => ?_⟩
  have hc : Measurable fun x : HField => cis (x φ) := N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have hm : Measurable fun x : Ω => cis (h' x φ) := hc.comp hh
  have h2 := N27_3K1.fib_condExp a1' hm fun x => (N29_8Fin.norm_cis _).le
  rw [fib_read a4]
  filter_upwards [h2, a5] with g' b1 b2
  refine b1.trans (Eq.trans ?_ (b2 φ))
  exact (integral_map (μ := L (F1 g')) hh.aemeasurable hc.aestronglyMeasurable).symm

end IGBlueprint.Lib.N72_6Fin.Gra
