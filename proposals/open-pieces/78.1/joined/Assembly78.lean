import HeldFreeJ
import IGBlueprint.Lib.N78_1FinObs
import IGBlueprint.Lib.N78_1FinOnc
import IGBlueprint.Lib.N78_1FinHru
import IGBlueprint.Lib.N78_1FinHdt
import IGBlueprint.Lib.N78_1FinRul
import IGBlueprint.Lib.N78_KerFin
import IGBlueprint.Lib.N78_TrlFin
import IGBlueprint.Lib.N78_TipSingle

/-! Node 78.1 from two open statements, `DecorLaw` (lem:annobserver (4)) and `Opening` (lem:openingmoves), and the
earlier node 77.1. Every other piece is a proved theorem of a library module of 78.1 (`Lib/N78_*`)
or of `HeldFreeJ`. The conclusion of `n78_1_of_two` is the text of the node, word for word. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_KerFin in
/-- `source_exists` of the farm (`N78_KerFin`) under a name of its own: `J78/E3Words` holds a `sorry` copy under the
farm's name, which takes its place when both are imported. -/
theorem sourceExists_farm : SourceExists := by
  intro p P J hp hP u hu hJ e
  subst hJ
  have : IsProbabilityMeasure J := hP.1
  obtain ⟨κ, hκ, h⟩ := exists_codes hp hP e
  have i0 : StandardBorelSpace Curve := IGBlueprint.Lib.N56_3Fin.borel_curve
  have i1 : StandardBorelSpace DirectedPair := inferInstanceAs (StandardBorelSpace (Curve × Curve))
  have i2 : Nonempty DirectedPair := ⟨(default, default)⟩
  refine ⟨Source.ofPairs (J ⊗ₘ κ) Prod.fst (fun ω => Prod.map dec dec ω.2) measurable_fst.aemeasurable
    (measurable_dec2.comp measurable_snd).aemeasurable (Measure.fst_compProd J κ) fun B C hB hC => ?_⟩
  have e1 : {ω : DirectedPair × (Codes × Codes) | ω.1 ∈ B ∧ Prod.map dec dec ω.2 ∈ C} =
      B ×ˢ (Prod.map dec dec ⁻¹' C) := rfl
  rw [e1, Measure.compProd_apply_prod hB (measurable_dec2 hC)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h] with x hx
  rw [← hx, Measure.map_apply measurable_dec2 hC]

/-- The inner crossing: `inner_of_pieces`. -/
theorem innerIndependent : InnerIndependent :=
  fun p P J hp hP u hu hJ δ hδ e S D h hh hae K hK =>
    inner_of_pieces p P J hp hP u hu hJ δ hδ e S D h hh hae K hK

/-- **Open** (lem:openingmoves, the mathematics of E6). Over every set of retained data of positive mass, a set of
paths of positive mass has one of the countably many experiments succeeding with positive probability over its rays. -/
def Opening : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (_ : p.good)
    (_ : OrderedResampling p P) (u : ℝ) (_ : SingleTips P u),
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
          ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩
            {x | ∃ e : Exp, 0 < ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | Base e x γ}})

/-- `positive` from `Opening`, with the law of the two rays (`aux_kernel`) and the measurability of `Base`
(`base_measurable`). -/
theorem positive_of_opening (opening : Opening) : Positive := by
  intro p P hp hP u hu
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨N, hN⟩ := opening p P hp hP u hu
  refine ⟨N, fun s t hs ht B hB hpos => ?_⟩
  have hopen := hN s t hs ht B hB hpos
  set J := P.restrict {x | singleEnds x.1 (u + s) (u + t)} with hJ
  set F := fun x : DirectedPair => retainedPair x.1 (u + s) (u + t) with hF
  have hJP : J ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hFm : AEMeasurable F J := (retained_measurable p P hp hP u hu s t).2
  rw [Measure.map_apply_of_aemeasurable hFm hB] at hpos
  choose κ hκm hκ using aux_kernel p P hp hP u hu
  have (e : Exp) : IsMarkovKernel (κ e) := hκm e
  -- one experiment serves a part of `F ⁻¹' B` of positive mass
  have hex : ∃ e : Exp, 0 < J (F ⁻¹' B ∩
      {x | 0 < ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | Base e x γ}}) := by
    by_contra h
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at h
    refine hopen.ne' (measure_mono_null ?_ (measure_iUnion_null h))
    rintro x ⟨hxB, e, he⟩
    exact mem_iUnion.2 ⟨e, hxB, he⟩
  obtain ⟨e, he⟩ := hex
  refine ⟨e, fun S => ?_⟩
  have hXΓ : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  have hκJ : ∀ᵐ x ∂J, κ e x = (auxLaw p e x false).prod (auxLaw p e x true) := hJP.ae_le (hκ e)
  have : IsFiniteMeasure J := by rw [hJ]; infer_instance
  have hlaw : S.μ.map (fun ω => (S.X ω, S.Γ ω)) = J ⊗ₘ κ e := by
    refine Measure.ext_prod fun {A C} hA hC => ?_
    rw [Measure.map_apply_of_aemeasurable hXΓ (hA.prod hC), Measure.compProd_apply_prod hA hC]
    have h : (fun ω => (S.X ω, S.Γ ω)) ⁻¹' A ×ˢ C = {ω | S.X ω ∈ A ∧ S.Γ ω ∈ C} := rfl
    rw [h, S.auxiliaries A C hA hC]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hκJ] with x hx
    rw [hx]
  have hbase : NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (J ⊗ₘ κ e) :=
    (base_measurable p P hp hP u hu e (κ e) (hκ e)).mono_ac (hJP.compProd_left (κ e))
  obtain ⟨A, hAsub, hAm, hAe⟩ := hbase.exists_measurable_subset_ae_eq
  obtain ⟨C, hCsub, hCm, hCe⟩ :=
    (hFm.nullMeasurableSet_preimage hB).exists_measurable_subset_ae_eq
  have hsec : ∀ᵐ x ∂J, κ e x (Prod.mk x ⁻¹' A)
      = ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | Base e x γ} := by
    have h := Measure.ae_ae_of_ae_compProd (p := fun q : DirectedPair × (Ray × Ray) =>
      (q ∈ A) = (q ∈ {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2})) hAe
    filter_upwards [h, hκJ] with x hx hxk
    rw [← hxk]
    exact measure_congr hx
  have hpos' : 0 < (J ⊗ₘ κ e) (A ∩ C ×ˢ univ) := by
    have h : (J ⊗ₘ κ e) (A ∩ C ×ˢ univ) = ∫⁻ x in C, κ e x (Prod.mk x ⁻¹' A) ∂J := by
      rw [Measure.compProd_apply (hAm.inter (hCm.prod MeasurableSet.univ)),
        ← lintegral_indicator hCm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]
        congr 1
        ext γ; simp [hx]
      · rw [indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' (A ∩ C ×ˢ univ) = ∅ := by
          ext γ; simp [hx]
        rw [this, measure_empty]
    rw [h]
    refine (setLIntegral_pos_iff (Kernel.measurable_kernel_prodMk_left hAm)).2 ?_
    refine lt_of_lt_of_le he (measure_mono_ae ?_)
    filter_upwards [hsec, hCe] with x hx hxC hmem
    have hxC' : x ∈ C := (Iff.of_eq hxC).2 hmem.1
    refine ⟨?_, hxC'⟩
    rw [Function.mem_support, hx]
    exact hmem.2.ne'
  refine lt_of_lt_of_le hpos' ?_
  rw [← hlaw]
  have hm : MeasurableSet (A ∩ C ×ˢ (univ : Set (Ray × Ray))) := hAm.inter (hCm.prod MeasurableSet.univ)
  rw [Measure.map_apply_of_aemeasurable hXΓ hm]
  refine measure_mono fun ω hω => ?_
  exact ⟨hAsub hω.1, hCsub hω.2.1⟩

/-- The experiments of 78.1 end well, from the two open statements. -/
theorem experimentsEndWell_of_two (decor : DecorLaw) (opening : Opening) : ExperimentsEndWell :=
  experimentsEndWell_of_open sourceExists_farm trial_measurable decor onceStep heldRules
    (heldDetermines trial_measurable) innerIndependent (positive_of_opening opening)

/-- **Node 78.1** from node 77.1, `DecorLaw` and `Opening`. -/
theorem n78_1_of_two
    (h771 : ∀ p : PairParameters, p.good → ProbKernelOn univ (canonicalPair p) ∧
      ∀ P, OrderedResampling p P ↔ ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p))
    (decor : DecorLaw) (opening : Opening) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) :
    ∃ N : ℕ,
      (∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 s t}) ∧
      ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 s t
      let J := P.restrict {x | singleEnds x.1 s t}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ ∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.test = true} := by
  have hu : SingleTips P 0 := ae_all_iff.2 fun r =>
    IGBlueprint.Lib.N78_TipSingle.ae_singleTip hp hP h771 (0 + (r : ℝ))
  obtain ⟨N, hex, h⟩ := experimentsEndWell_of_two decor opening p P hp hP 0 hu
  refine ⟨N, ?_, fun s t hs ht => ?_⟩
  · obtain ⟨s, t, hs, ht, hpos⟩ := hex
    exact ⟨s, t, hs, ht, by simpa only [zero_add] using hpos⟩
  · have h' := h s t hs ht
    simp only [zero_add] at h' ⊢
    obtain ⟨R, L, hR, hpos⟩ := h'
    exact ⟨R, L, fun n => ⟨(hR n).1, (hR n).2.1, (hR n).2.2.1, (hR n).2.2.2.1⟩, hpos⟩

end IGBlueprint.E3

#print axioms IGBlueprint.E3.innerIndependent
#print axioms IGBlueprint.E3.sourceExists_farm
#print axioms IGBlueprint.E3.trial_measurable
#print axioms IGBlueprint.E3.onceStep
#print axioms IGBlueprint.E3.heldRules
#print axioms IGBlueprint.E3.heldDetermines
#print axioms IGBlueprint.E3.positive_of_opening
#print axioms IGBlueprint.E3.n78_1_of_two
