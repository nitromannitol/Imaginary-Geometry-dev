import IGBlueprint.RadialMarkov
import IGBlueprint.DiskMean
import IGBlueprint.Laws
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N21_3Char

/-!
# From a sample space to the space of what is observed

Stops, conditional laws and conditional expectations on the space of `Z`, read on any sample
space which carries `Z` with its law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- A stopping time of a record which is read from `Z` is a function of `Z`, up to a null set, and
that function is a stopping time of the record on the space of `Z`. -/
theorem stop_pull {Ω S Y : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Y]
    {P : Measure Ω} {Q : Measure S} {Z : Ω → S} (hZ : HasLawOn P Z Q) {R : S → ℝ → Y}
    (hR : ∀ t, Measurable fun s => R s t) {τ : Ω → ℝ} (hτ : RecordStop P (fun x => R (Z x)) τ) :
    ∃ T : S → ℝ, Measurable T ∧ RecordStop Q R T ∧ ∀ᵐ x ∂P, T (Z x) = τ x := by
  obtain ⟨_, hk⟩ := hτ
  have h1 : ∀ t : ℝ, ∃ C : Set Y, MeasurableSet C ∧ ∀ᵐ x ∂P, τ x ≤ t ↔ R (Z x) t ∈ C :=
    fun t => IGBlueprint.Lib.N22_1Fin.known_iff.1 (hk t)
  choose C hC hCa using h1
  set T : S → ℝ := fun s => (⨅ q : ℚ, if R s q ∈ C q then ((q : ℝ) : EReal) else ⊤).toReal
    with hT
  have hTm : Measurable T := by
    refine measurable_ereal_toReal.comp (Measurable.iInf fun q => ?_)
    exact Measurable.ite (hR q (hC q)) measurable_const measurable_const
  have hTZ : ∀ᵐ x ∂P, T (Z x) = τ x := by
    have h2 : ∀ᵐ x ∂P, ∀ q : ℚ, τ x ≤ (q : ℝ) ↔ R (Z x) (q : ℝ) ∈ C (q : ℝ) :=
      ae_all_iff.2 fun q => hCa q
    filter_upwards [h2] with x hx
    have e : (⨅ q : ℚ, if R (Z x) q ∈ C q then ((q : ℝ) : EReal) else ⊤) = (τ x : EReal) := by
      refine le_antisymm ?_ (le_iInf fun q => ?_)
      · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
        obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt ha
        refine le_trans (iInf_le _ q) ?_
        rw [ite_eq_left ((hx q).1 (EReal.coe_lt_coe_iff.1 hq1).le)]
        exact hq2.le
      · split_ifs with h
        · exact EReal.coe_le_coe_iff.2 ((hx q).2 h)
        · exact le_top
    show (⨅ q : ℚ, if R (Z x) q ∈ C q then ((q : ℝ) : EReal) else ⊤).toReal = τ x
    rw [e, EReal.toReal_coe]
  refine ⟨T, hTm, ⟨hTm.aemeasurable, fun t => ?_⟩, hTZ⟩
  refine IGBlueprint.Lib.N22_1Fin.known_iff.2 ⟨C t, hC t, ?_⟩
  have hm : MeasurableSet {s : S | T s ≤ t ↔ R s t ∈ C t} :=
    ((hTm measurableSet_Iic).mem.iff (hR t (hC t)).mem).setOf
  show ∀ᵐ s ∂Q, T s ≤ t ↔ R s t ∈ C t
  rw [← hZ.2]
  refine (ae_map_iff hZ.1 hm).2 ?_
  filter_upwards [hTZ, hCa t] with x h3 h4
  rw [h3]
  exact h4

/-- A conditional law on the space of `Z` holds on every sample space. -/
theorem given_pull {Ω S X Y : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {Q : Measure S} {Z : Ω → S} (hZ : HasLawOn P Z Q)
    {H : S → X} {J : S → Y} {ν : X → Measure Y} (hG : Given Q H J ν) :
    Given P (fun x => H (Z x)) (fun x => J (Z x)) ν := by
  obtain ⟨hH, hJ, hν, hp, h⟩ := hG
  obtain ⟨hZm, rfl⟩ := hZ
  have hmap : P.map (fun x => H (Z x)) = (P.map Z).map H :=
    (AEMeasurable.map_map_of_aemeasurable hH hZm).symm
  have hHZ : AEMeasurable (fun x => H (Z x)) P := hH.comp_aemeasurable hZm
  refine ⟨hHZ, hJ.comp_aemeasurable hZm, by rw [hmap]; exact hν, by rw [hmap]; exact hp,
    fun A B hA hB => ?_⟩
  set H' := hH.mk H with hH'
  set J' := hJ.mk J with hJ'
  set ν' := hν.mk ν with hν'
  have hH'm : Measurable H' := hH.measurable_mk
  have hJ'm : Measurable J' := hJ.measurable_mk
  have hK : Measurable fun s => ν' (H' s) B :=
    (Measure.measurable_coe hB).comp (hν.measurable_mk.comp hH'm)
  have eH : ∀ᵐ x ∂P, H (Z x) = H' (Z x) := ae_of_ae_map hZm hH.ae_eq_mk
  have eJ : ∀ᵐ x ∂P, J (Z x) = J' (Z x) := ae_of_ae_map hZm hJ.ae_eq_mk
  have eν : ∀ᵐ s ∂(P.map Z), ν (H s) B = ν' (H' s) B := by
    filter_upwards [ae_of_ae_map hH hν.ae_eq_mk, hH.ae_eq_mk] with s h1 h2
    rw [h1, h2]
  have hE : MeasurableSet {s : S | H' s ∈ A ∧ J' s ∈ B} := (hH'm hA).inter (hJ'm hB)
  have h1 : P {x | H (Z x) ∈ A ∧ J (Z x) ∈ B} = (P.map Z) {s | H s ∈ A ∧ J s ∈ B} := by
    have e1 : (P.map Z) {s | H s ∈ A ∧ J s ∈ B} = (P.map Z) {s | H' s ∈ A ∧ J' s ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hH.ae_eq_mk, hJ.ae_eq_mk] with s h2 h3
      show (H s ∈ A ∧ J s ∈ B) = (H' s ∈ A ∧ J' s ∈ B)
      rw [h2, h3]
    rw [e1, Measure.map_apply_of_aemeasurable hZm hE]
    refine measure_congr ?_
    filter_upwards [eH, eJ] with x h2 h3
    show (H (Z x) ∈ A ∧ J (Z x) ∈ B) = (H' (Z x) ∈ A ∧ J' (Z x) ∈ B)
    rw [h2, h3]
  rw [h1, h A B hA hB]
  have h2 : ∫⁻ s in H ⁻¹' A, ν (H s) B ∂(P.map Z) =
      ∫⁻ s in H' ⁻¹' A, ν' (H' s) B ∂(P.map Z) := by
    have e1 : H ⁻¹' A =ᵐ[P.map Z] H' ⁻¹' A := by
      filter_upwards [hH.ae_eq_mk] with s h2
      show (H s ∈ A) = (H' s ∈ A)
      rw [h2]
    rw [setLIntegral_congr e1]
    exact lintegral_congr_ae (ae_restrict_of_ae eν)
  rw [h2, Measure.restrict_map_of_aemeasurable hZm (hH'm hA),
    lintegral_map' hK.aemeasurable hZm.restrict]
  have eνP : ∀ᵐ x ∂P, ν (H (Z x)) B = ν' (H' (Z x)) B := ae_of_ae_map hZm eν
  have e2 : Z ⁻¹' (H' ⁻¹' A) =ᵐ[P] (fun x => H (Z x)) ⁻¹' A := by
    filter_upwards [eH] with x h3
    show (H' (Z x) ∈ A) = (H (Z x) ∈ A)
    rw [h3]
  rw [setLIntegral_congr e2]
  exact lintegral_congr_ae (ae_restrict_of_ae (eνP.mono fun x hx => hx.symm))

/-- A conditional expectation on the space of `Z` holds on every sample space. -/
theorem condExp_pull {Ω S X : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} {Z : Ω → S} (hZ : HasLawOn P Z Q)
    {R : S → X} (hR : AEMeasurable R Q) {f g : S → ℂ} (hf : Integrable f Q)
    (hg : condExp (readSigma Q R) Q f =ᵐ[Q] g) :
    condExp (readSigma P fun x => R (Z x)) P (fun x => f (Z x)) =ᵐ[P] fun x => g (Z x) := by
  obtain ⟨hZm, rfl⟩ := hZ
  set Q := P.map Z with hQ
  have hQp : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hZm).2 inferInstance
  set F := condExp (readSigma Q R) Q f with hF
  have hle : readSigma Q R ≤ (inferInstance : MeasurableSpace S) := IGBlueprint.Lib.N21_3.readSigma_le Q R
  have hleP : readSigma P (fun x => R (Z x)) ≤ (inferInstance : MeasurableSpace Ω) :=
    IGBlueprint.Lib.N21_3.readSigma_le P _
  have hFm : Measurable[readSigma Q R] F := stronglyMeasurable_condExp.measurable
  have hFi : Integrable F Q := integrable_condExp
  obtain ⟨k, hk, hFk⟩ := IGBlueprint.Lib.N22_1Fin.known_factor (P := Q) (F := R) (M := F)
    fun B hB => (IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 (hFm hB)).2
  set R' := hR.mk R with hR'
  set Z' := hZm.mk Z with hZ'
  have hR'm : Measurable R' := hR.measurable_mk
  have hZ'm : Measurable Z' := hZm.measurable_mk
  have eR : ∀ᵐ x ∂P, R (Z x) = R' (Z x) := ae_of_ae_map hZm hR.ae_eq_mk
  have eZ : ∀ᵐ x ∂P, Z x = Z' x := hZm.ae_eq_mk
  have eF : ∀ᵐ x ∂P, F (Z x) = k (R' (Z' x)) := by
    filter_upwards [ae_of_ae_map hZm hFk, eR, eZ] with x h1 h2 h3
    rw [h1, h2, h3]
  have hkm : Measurable[readSigma P (fun x => R (Z x))] fun x => k (R' (Z' x)) := by
    intro B hB
    refine IGBlueprint.Lib.N22_1Fin.mem_readSigma.2
      ⟨(hk.comp (hR'm.comp hZ'm)) hB, k ⁻¹' B, hk hB, ?_⟩
    filter_upwards [eR, eZ] with x h1 h2
    show k (R' (Z' x)) ∈ B ↔ k (R (Z x)) ∈ B
    rw [h1, h2]
  have hfZ : Integrable (fun x => f (Z x)) P := hf.comp_aemeasurable hZm
  have hFZ : Integrable (fun x => F (Z x)) P := hFi.comp_aemeasurable hZm
  have key : (fun x => F (Z x)) =ᵐ[P]
      condExp (readSigma P fun x => R (Z x)) P (fun x => f (Z x)) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hleP hfZ (fun s _ _ => hFZ.integrableOn)
      (fun A hA _ => ?_) ⟨_, hkm.stronglyMeasurable, eF⟩
    obtain ⟨hAm, C, hC, hAC⟩ := IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hA
    have hBm : MeasurableSet (R' ⁻¹' C) := hR'm hC
    have hB : MeasurableSet[readSigma Q R] (R' ⁻¹' C) := by
      refine IGBlueprint.Lib.N22_1Fin.mem_readSigma.2 ⟨hBm, C, hC, ?_⟩
      filter_upwards [hR.ae_eq_mk] with s h1
      show R' s ∈ C ↔ R s ∈ C
      rw [h1]
    have hAB : A =ᵐ[P] Z ⁻¹' (R' ⁻¹' C) := by
      filter_upwards [hAC, eR] with x h1 h2
      refine propext ?_
      show x ∈ A ↔ R' (Z x) ∈ C
      rw [h1, h2]
    have hpull : ∀ u : S → ℂ, AEStronglyMeasurable u Q →
        ∫ x in A, u (Z x) ∂P = ∫ s in R' ⁻¹' C, u s ∂Q := fun u hu => by
      rw [setIntegral_congr_set hAB, hQ, setIntegral_map hBm (hQ ▸ hu) hZm]
    rw [hpull F hFi.aestronglyMeasurable, hpull f hf.aestronglyMeasurable]
    exact setIntegral_condExp hle hf hB
  have eg : ∀ᵐ x ∂P, F (Z x) = g (Z x) := ae_of_ae_map hZm hg
  exact key.symm.trans eg

end IGBlueprint.PrintedIV
