import IGBlueprint.Lib.N79_1RulLawOff
import IGBlueprint.Lib.N79_1RulLawKer
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N37_2FinHar

/-!
# `LawStep`: the conditional law of the field off the held line

`offStep_of`: `OffStep` from `LocStep` and `SureStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Law

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul LQGMetric
open IGBlueprint.Lib.N25_3Fin (wt)
open IGBlueprint.Lib.N25_1Fin (egau)
open IGBlueprint.QMarkov (comb asTest_coe' tsupport_comb law_ext norm_cis' measurable_cis_apply)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {second : Bool}

theorem admissible_off (hI : I.marked) (A : Curve) : ZBAdmissible (off I A) :=
  InteractingSLE.GFF.zbAdmissible_mono (off_le I A) (N79_1PosSta.greenian_window hI).2

theorem val_eq (m : Curve → ℂ → ℝ) (φ : Test I.window) (A : Curve) :
    val I m φ A = charGaussian (∫ z, m A z * φ z) (greenCov (points (off I A)) φ φ) := by
  unfold val charGaussian cis egau
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_val (hI : I.marked) (m : Curve → ℂ → ℝ) (φ : Test I.window) (A : Curve) : ‖val I m φ A‖ ≤ 1 := by
  unfold val egau
  rw [norm_mul, norm_cis', one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  have := N26_1Fin.greenCov_nonneg (N79_1PosSta.greenian_window hI).2 (off_le I A) φ
  linarith

theorem wt_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S L : Set Ω} (hS : NullMeasurableSet S P) (hSL : S ⊆ L) (g : Ω → ℂ) : ∫ ω in S, g ω ∂P.restrict L = ∫ ω, wt S ω * g ω ∂P := by
  have h1 : (P.restrict L).restrict S = P.restrict S := by
    rw [Measure.restrict_restrict₀ (hS.mono_ac Measure.restrict_le_self.absolutelyContinuous), inter_eq_left.2 hSL]
  rw [h1, ← integral_indicator₀ hS]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases h : ω ∈ S <;> simp [wt, h]

/-- **The conditional law off the held line.** -/
theorem offStep_of (hLo : LocStep) (hSu : SureStep) : OffStep := by
  intro p hp hL I hI hs hma second K hK
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  set P := I.gaussian p with hPd
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  obtain ⟨m, hm⟩ := hSu p hp hL I hI hs hma second
  have hloc := hLo p hp hL I hI hs hma second
  have hℓP : AEMeasurable (line p I second) P := aemeasurable_line (hL I hI hs)
  set L : Set (Fld I.window) := {h | line p I second h ∈ lands I second} with hLd
  have hLn : NullMeasurableSet L P :=
    hℓP.nullMeasurableSet_preimage (N1_1.measurable_finish (receiveStep I hI (!second)))
  set Q := onHeld p I second with hQd
  have hQ : Q = P.restrict L := rfl
  have hQf : IsFiniteMeasure Q := by rw [hQ]; infer_instance
  have hℓ : AEMeasurable (line p I second) Q := hℓP.mono_measure Measure.restrict_le_self
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  replace hj : Q.map (fun h => (line p I second h, h)) = (Q.map (line p I second)) ⊗ₘ κ := hj
  change ∀ᵐ A ∂Q.map (line p I second), κ A = K A at hκK
  change ∀ᵐ A ∂Q.map (line p I second), _
  -- the characters
  have hchar : ∀ φ : Test I.window, (tsupport (φ : ℂ → ℝ)).Nonempty → ∀ᵐ A ∂Q.map (line p I second), A ∈ free I second φ →
      ∫ h, cis (h φ) ∂κ A = val I m φ A := by
    intro φ hφ
    have hE := fun E (hE : MeasurableSet E) =>
      char_event hI (hloc E hE).choose_spec (hm E hE _ (hloc E hE).choose_spec) hφ
    have hsub : ∀ E, {h | line p I second h ∈ E ∩ free I second φ} ⊆ L := fun E h hh => hh.2.1
    refine kernel_eq hℓ hj ?_ (fun A _ => norm_val hI m φ A) ?_ (measurable_cis_apply φ) (fun h => (norm_cis' _).le) fun E hEm => ?_
    · have := (hE univ MeasurableSet.univ).1
      simp only [univ_inter] at this
      exact this.mono_ac Measure.restrict_le_self.absolutelyContinuous
    · have := (hE univ MeasurableSet.univ).2.1
      refine (this.mono_measure (Measure.restrict_le_self (s := L))).congr (Eventually.of_forall fun h => ?_)
      by_cases hh : line p I second h ∈ free I second φ <;> simp [wt, hh]
    · obtain ⟨h1, -, h3⟩ := hE E hEm
      rw [hQ, wt_integral h1 (hsub E), wt_integral h1 (hsub E)]
      exact h3
  have hall : ∀ᵐ A ∂Q.map (line p I second), ∀ c : N79_1Field.Index →₀ ℚ,
      (tsupport (asTest I.window (comb c) : ℂ → ℝ)).Nonempty → A ∈ free I second (asTest I.window (comb c)) →
      ∫ h, cis (h (asTest I.window (comb c))) ∂κ A = val I m (asTest I.window (comb c)) A := ae_all_iff.2 fun c => by
    by_cases h : (tsupport (asTest I.window (comb c) : ℂ → ℝ)).Nonempty
    · exact (hchar _ h).mono fun A hA _ => hA
    · exact Eventually.of_forall fun A h' => absurd h' h
  -- the lines land and the mean is harmonic
  have hland : ∀ᵐ A ∂Q.map (line p I second), A ∈ lands I second :=
    N79_1Image.ae_map_of_standard hℓ (ae_restrict_mem₀ hLn)
  have hharm : ∀ᵐ A ∂Q.map (line p I second), Harmonic (points (off I A)) (m A) := by
    refine N79_1Image.ae_map_of_standard hℓ ?_
    obtain ⟨M, hM⟩ := hloc univ MeasurableSet.univ
    filter_upwards [ae_restrict_of_ae (hm univ MeasurableSet.univ M hM), ae_restrict_of_ae hM.2.2.2.1, ae_restrict_mem₀ hLn] with h h1 h2 h3
    have h4 : seenOff I second univ (line p I second h) = off I (line p I second h) := ite_eq_left ⟨mem_univ _, h3⟩
    obtain ⟨g, hg, hr⟩ := h2
    rw [h4] at hg hr
    have e : EqOn (m (line p I second h)) g (points (off I (line p I second h))) := fun z hz => by
      rw [← h1 (mem_univ _) h3 hz, N26_2.hvalue_eq (off I _).isOpen (off_le I _) hg hr hz]
    exact N37_2Fin.harmonic_congr (off I _).isOpen e hg
  filter_upwards [hκK, hall, hland, hharm] with A h1 h2 h3 h4
  rw [← h1]
  refine ⟨inferInstance, m A, h4, ?_⟩
  have hle := off_le I A
  have hres := N2_3R.measurable_restrictField (U := I.window) hle
  refine ⟨hres.aemeasurable, ?_⟩
  have i1 : IsProbabilityMeasure ((κ A).map (restrictField (off I A))) :=
    (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).2 inferInstance
  have hli : LocallyIntegrableOn (m A) (points (off I A)) := h4.continuousOn.locallyIntegrableOn (off I A).isOpen.measurableSet
  have hz := admissible_off hI A
  have i2 := N25_2.isProbabilityMeasure_gffLaw hz hli
  refine law_ext (off I A) _ _ fun c hfit => ?_
  have hsupp := tsupport_comb c hfit
  have hsupp' := hsupp.trans hle
  have e1 : ⇑(asTest (off I A) (comb c)) = comb c := asTest_coe' _ hsupp
  have e2 : ⇑(asTest I.window (comb c)) = comb c := asTest_coe' _ hsupp'
  have e3 : asTest I.window (asTest (off I A) (comb c)) = asTest I.window (comb c) := by rw [e1]
  rw [integral_map hres.aemeasurable (measurable_cis_apply _).aestronglyMeasurable]
  have e4 : ∫ k, cis (k (asTest (off I A) (comb c))) ∂gffLaw (off I A) (m A) = _ :=
    N26_1Fin.gff_char hz (N25_2.gff_gffLaw hz hli) _
  simp only [N2_3R.restrictField_apply hle, e3]
  by_cases hne : (tsupport (comb c : ℂ → ℝ)).Nonempty
  · rw [e4, h2 c (by rwa [e2]) ⟨h3, by rwa [e2]⟩, val_eq, e1, e2]
  · have h0 : (comb c : ℂ → ℝ) = 0 := tsupport_eq_empty_iff.1 (not_nonempty_iff_eq_empty.1 hne)
    have h0' : asTest I.window (comb c) = 0 := by ext z; rw [e2, h0]; rfl
    have h0'' : asTest (off I A) (comb c) = 0 := by ext z; rw [e1, h0]; rfl
    simp [h0', h0'', cis]

end IGBlueprint.Lib.N79_1Rul.Law
