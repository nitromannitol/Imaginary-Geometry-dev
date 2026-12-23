import IGBlueprint.Lib.N69_2FinGapCel
import IGBlueprint.Lib.N69_2FinGapVee

/-!
# Node 69.2, `GapStep`: a coarser record of the banks

`V` is a function of the banks `Z`. `nest`: under the conditional law given `V`, the conditional law given `Z` is the same. `cell_law`: if given the banks the mean
in the chart of a cell is that of the word `v`, the field of the cell has the law of `v`. `factor`: a record which is the same for equal banks is a measurable
function of the banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_3Fin
open IGBlueprint.Lib.N42_1Fin (Conf)

section Nest

variable {P : Measure HField} [IsFiniteMeasure P] {A B : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B] [StandardBorelSpace B]
  [Nonempty B] {Z : HField → A} {V : HField → B} {κ : A → Measure HField} {κ' : B → Measure HField} {b : A → B}

/-- **The banks under the conditional law given a coarser record.** -/
theorem nest (hZ : Given P Z id κ) (hV : Given P V id κ') (hb : Measurable b) (e : ∀ᵐ g ∂P, V g = b (Z g)) : ∀ᵐ g ∂P, Given (κ' (V g)) Z id κ := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  set Z1 := hZ.1.mk Z with hZ1
  have m1 : Measurable Z1 := hZ.1.measurable_mk
  have e1 : ∀ᵐ g ∂P, Z g = Z1 g := hZ.1.ae_eq_mk
  have h1 : Given P Z1 id κ := N27_1Fin.given_congr hZ e1
  have m2 : Measurable (b ∘ Z1) := hb.comp m1
  have e2 : ∀ᵐ g ∂P, V g = (b ∘ Z1) g := by filter_upwards [e, e1] with g a1 a2; rw [a1, a2]; rfl
  have h2 := ae_of_ae_map m2.aemeasurable (N14_4.ae_given_condDistrib m1 measurable_id hb h1)
  filter_upwards [h2, fin_reg hV m2 e2, given_fib hV e1] with g a1 a2 a3
  rw [← a2] at a1
  exact N27_1Fin.given_congr a1 (by filter_upwards [a3] with g' h using h.symm)

omit [Nonempty A] in
/-- **A record which is the same for equal banks is a measurable function of the banks.** -/
theorem factor (hZ : AEMeasurable Z P) (hV : AEMeasurable V P) {G : Set HField} (hG : ∀ᵐ g ∂P, g ∈ G) (h : ∀ g ∈ G, ∀ g' ∈ G, Z g = Z g' → V g = V g') :
    ∃ b : A → B, Measurable b ∧ ∀ᵐ g ∂P, V g = b (Z g) := by
  classical
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  let ψ : A → B := fun z => if hz : ∃ g ∈ G, Z g = z then V hz.choose else Classical.arbitrary B
  obtain ⟨b, h1, -, h2⟩ := AeFactor.ae_factor (P := P) hZ.measurable_mk hV.measurable_mk (ψ := ψ) (by
    filter_upwards [hG, hZ.ae_eq_mk, hV.ae_eq_mk] with g a1 a2 a3
    rw [← a2, ← a3]
    have hz : ∃ g' ∈ G, Z g' = Z g := ⟨g, a1, rfl⟩
    show V g = dite _ _ _
    rw [dite_eq_left hz]
    exact h g a1 _ hz.choose_spec.1 hz.choose_spec.2.symm)
  refine ⟨b, h1, ?_⟩
  filter_upwards [h2, hZ.ae_eq_mk, hV.ae_eq_mk] with g a1 a2 a3
  rw [a3, a1, a2]

end Nest

variable {J : Measure HField} [IsProbabilityMeasure J] {Y : Type} [MeasurableSpace Y] {F : HField → Y} {T : HField → HField} {A : HField → Set ℂ}
  {ρ : ℂ → ℂ} {a : ℂ → ℝ} {K : ℝ} {v : Word}

/-- **The law of the field of a cell from the mean given the banks.** The converse of `bank_mean`. -/
theorem cell_law (hρ : Conf ρ) (ha : Lift H ρ a) (hF : readSigma J F ≤ (inferInstance : MeasurableSpace HField))
    (hch : ∀ φ : HTest, ∀ᵐ g ∂J, condExp (readSigma J F) J (fun x : HField => cis (x φ)) g = charGaussian (T g φ) (greenCov (A g) φ φ))
    (hA : ∀ᵐ g ∂J, IsOpen (A g) ∧ ρ '' H ⊆ A g ∧ IsComp (A g) (ρ '' H))
    (hm : ∀ᵐ g ∂J, coordField hWin ρ a (chi K) (T g) = regular hWin (v.mean K)) : HasLawOn J (coordField hWin ρ a (chi K)) (v.field K) := by
  obtain ⟨E, hE⟩ := tgtG K hρ ha
  have hl := N7_1F.locInt_mean K v
  have hpv : IsProbabilityMeasure (v.field K) := N7_1F.isProb_word K v
  refine ⟨hE.meas.aemeasurable, ?_⟩
  have hp : IsProbabilityMeasure (J.map (coordField hWin ρ a (chi K))) := (Measure.isProbabilityMeasure_map_iff hE.meas.aemeasurable).2 inferInstance
  have hcov : ∀ᵐ g ∂J, ∀ φ, greenCov (A g) (E φ) (E φ) = greenCov H φ φ := by
    filter_upwards [hA] with g ⟨h1, h2, h3⟩ φ
    rw [← hE.cov H QuantumZipper.isOpen_H Subset.rfl φ]
    exact N44_2Fin.green_part h1 h3 ((hE.supp φ).trans (image_mono φ.tsupport_subset))
  refine N37_4Fin.law_ext fun φ => ?_
  rw [integral_map hE.meas.aemeasurable (N48_2Fin.meas_cis_apply φ).aestronglyMeasurable]
  refine Eq.trans ?_ (N48_2Fin.char_gff hl φ).symm
  have e1 : ∀ g : HField, cis (coordField hWin ρ a (chi K) g φ) = cis (∫ z, -chi K * a z * φ z) * cis (g (E φ)) := fun g => by
    rw [hE.val]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e1]
  rw [integral_const_mul, ← integral_condExp hF, integral_congr_ae (hch (E φ)), ← integral_const_mul]
  have e2 : ∀ᵐ g ∂J, cis (∫ z, -chi K * a z * φ z) * charGaussian (T g (E φ)) (greenCov (A g) (E φ) (E φ)) =
      charGaussian (∫ z, v.mean K z * φ z) (greenCov H φ φ) := by
    filter_upwards [hcov, hm] with g h1 h2
    have h3 : T g (E φ) + ∫ z, -chi K * a z * φ z = ∫ z, v.mean K z * φ z := by
      rw [← hE.val, h2, N25_2.regular_apply hl]
    rw [h1, ← h3]
    unfold charGaussian cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [integral_congr_ae e2]
  simp

end IGBlueprint.Lib.N69_2Fin
