import IGBlueprint.Lib.N78_1FinGeo
import IGBlueprint.Lib.N78_1FinRotDef
import IGBlueprint.Lib.N78_KerFin
import IGBlueprint.Lib.N78_TrlFin

/-! Node 78.1: `positive` (E6) from `opening` alone (`BaseMeasurable.lean` of the other group, l. 1428 to 1507, text and names unchanged). `aux_kernel` and
`base_measurable` are proved (`N78_KerFin`, `N78_TrlFin`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- **Open.** The words of `opening`. -/
def Opening : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u),
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
          ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩
            {x | ∃ e : Exp, 0 < ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | Base e x γ}})

variable (opening : Opening)
include opening
variable (p : PairParameters) (P : Measure DirectedPair)

/-- The statement of `positive`. -/
theorem positive_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        ∃ e : Exp, ∀ S : Source p (P.restrict {x | singleEnds x.1 (u + s) (u + t)}) e,
          0 < S.μ {ω | Base e (S.X ω) (S.Γ ω) ∧ retainedPair (S.X ω).1 (u + s) (u + t) ∈ B} := by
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
  have hκJ : ∀ᵐ x ∂ J, κ e x = (auxLaw p e x false).prod (auxLaw p e x true) := hJP.ae_le (hκ e)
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
  have hsec : ∀ᵐ x ∂ J, κ e x (Prod.mk x ⁻¹' A)
      = ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | Base e x γ} := by
    have h := Measure.ae_ae_of_ae_compProd (p := fun q : DirectedPair × (Ray × Ray) =>
      (q ∈ A) = (q ∈ {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2})) hAe
    filter_upwards [h, hκJ] with x hx hxk
    rw [← hxk]
    exact measure_congr hx
  have hpos' : 0 < (J ⊗ₘ κ e) (A ∩ C ×ˢ univ) := by
    have h : (J ⊗ₘ κ e) (A ∩ C ×ˢ univ) = ∫⁻ x in C, κ e x (Prod.mk x ⁻¹' A) ∂ J := by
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

omit p P in
/-- The piece `Positive` of the root. -/
theorem positive_of : Positive := fun p P hp hP u hu => positive_of_pieces opening p P hp hP u hu

end IGBlueprint.E3
