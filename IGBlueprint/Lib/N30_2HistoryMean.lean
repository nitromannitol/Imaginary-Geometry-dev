import IGBlueprint.Lib.N30_2CondExpTransport
import IGBlueprint.Fields
import LQGMetric.Field.StandardBorelDist

/-! Reading a record and a germ mean on the joint history law retains
both the conditional mean and the conditional smooth-noise centering
on any event determined by the record. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N30_2HistoryMean

variable {Ω Ω' X : Type} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'} [IsFiniteMeasure P']
  {U : Window}

/-- The retained history sigma algebra observes only the record and
mean coordinates. -/
@[instance_reducible] def historySigma (X : Type) [MeasurableSpace X] (U : Window) : MeasurableSpace (X × (Fld U × Fld U)) :=
  observed (fun p : X × (Fld U × Fld U) => (p.1,p.2.2))

theorem historySigma_le (X : Type) [MeasurableSpace X] (U : Window) :
    historySigma X U ≤ (inferInstance : MeasurableSpace (X × (Fld U × Fld U))) :=
  (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).comap_le

/-- Restricting to the record and its mean stays within the original
labelled germ sigma algebra. -/
theorem historySigma_comap_le {G : MeasurableSpace Ω} {R : Ω → X} {h M : Ω → Fld U}
    (hR : Measurable[G] R) (hM : Measurable[G] M) :
    (historySigma X U).comap (fun ω => (R ω,(h ω,M ω))) ≤ G := by
  unfold historySigma observed
  rw [MeasurableSpace.comap_comp]
  exact (hR.prodMk hM).comap_le

/-- Given the joint law of the full record, field and mean, the mean
remains the conditional expectation after passing to the smaller
observation and changing the sample space. -/
theorem history_condExp {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {R : Ω → X} {h M : Ω → Fld U} (hR : Measurable[G] R) (hh : Measurable[mΩ] h) (hM : Measurable[G] M)
    {T' : Ω' → X × (Fld U × Fld U)} (hT' : Measurable[mΩ'] T')
    (hlaw : P'.map T' = @Measure.map Ω (X × (Fld U × Fld U)) mΩ _ (fun ω => (R ω,(h ω,M ω))) P) (φ : Test U)
    (hi : Integrable (fun ω => h ω φ) P)
    (hmean : (fun ω => M ω φ) =ᵐ[P] condExp G P (fun ω => h ω φ)) :
    (fun ω => (T' ω).2.2 φ) =ᵐ[P'] condExp ((historySigma X U).comap T') P' (fun ω => (T' ω).2.1 φ) := by
  letI := mΩ
  let T (ω : Ω) := (R ω,(h ω,M ω))
  let J := (historySigma X U).comap T
  have hT : Measurable[mΩ] T := (hR.mono hG le_rfl).prodMk (hh.prodMk (hM.mono hG le_rfl))
  have hJG : J ≤ G := historySigma_comap_le hR hM
  have hJ : J ≤ mΩ := hJG.trans hG
  have hMs : StronglyMeasurable[J] (fun ω => M ω φ) := by
    apply Measurable.stronglyMeasurable
    have hm : Measurable[J] M := by
      intro s hs
      exact ⟨{p : X × (Fld U × Fld U) | p.2.2 ∈ s},⟨Set.univ ×ˢ s,MeasurableSet.univ.prod hs,by ext p; simp⟩,rfl⟩
    exact (measurable_distOn_apply φ).comp hm
  have hMi : Integrable (fun ω => M ω φ) P := integrable_condExp.congr hmean.symm
  have hmeanJ : condExp J P (fun ω => h ω φ) =ᵐ[P] (fun ω => M ω φ) := by
    exact (condExp_condExp_of_le hJG hG).symm.trans
      ((condExp_congr_ae (m := J) hmean.symm).trans (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hJ hMs hMi)))
  have hg : Measurable (fun p : X × (Fld U × Fld U) => p.2.1 φ) := (measurable_distOn_apply φ).comp (measurable_fst.comp measurable_snd)
  have ha : Measurable (fun p : X × (Fld U × Fld U) => p.2.2 φ) := (measurable_distOn_apply φ).comp (measurable_snd.comp measurable_snd)
  letI := mΩ
  have h := N30_2CondExpTransport.condExp_agrees_of_map_eq (P := P) (P' := P') hT hT' hlaw (historySigma_le X U) hg ha hi
    (C := Set.univ) MeasurableSet.univ (hmeanJ.mono fun _ hw _ => hw)
  exact h.mono fun ω hw => (hw (mem_univ (T' ω))).symm

/-- Conditional centering on a measurable record event also survives
this restriction to the history sigma algebra and transport. -/
theorem history_condExp_zero_on {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {R : Ω → X} {h M : Ω → Fld U} (hR : Measurable[G] R) (hh : Measurable[mΩ] h) (hM : Measurable[G] M)
    {T' : Ω' → X × (Fld U × Fld U)} (hT' : Measurable[mΩ'] T')
    (hlaw : P'.map T' = @Measure.map Ω (X × (Fld U × Fld U)) mΩ _ (fun ω => (R ω,(h ω,M ω))) P) (φ : Test U)
    (hi : Integrable (fun ω => h ω φ) P) {C : Set X} (hC : MeasurableSet C)
    (hzero : condExp G P (fun ω => h ω φ) =ᵐ[P.restrict (R ⁻¹' C)] 0) :
    condExp ((historySigma X U).comap T') P' (fun ω => (T' ω).2.1 φ) =ᵐ[P'.restrict {ω | (T' ω).1 ∈ C}] 0 := by
  letI := mΩ
  let T (ω : Ω) := (R ω,(h ω,M ω))
  let J := (historySigma X U).comap T
  have hT : Measurable[mΩ] T := (hR.mono hG le_rfl).prodMk (hh.prodMk (hM.mono hG le_rfl))
  have hJG : J ≤ G := historySigma_comap_le hR hM
  have hCj : MeasurableSet[J] (R ⁻¹' C) := by
    exact ⟨{p : X × (Fld U × Fld U) | p.1 ∈ C},⟨C ×ˢ Set.univ,hC.prod MeasurableSet.univ,by ext p; simp⟩,rfl⟩
  have hz := N30_2CondExpTransport.condExp_zero_on_of_le hG hJG hi hCj hzero
  have hz' := (ae_restrict_iff' (hJG.trans hG _ hCj)).1 hz
  have hg : Measurable (fun p : X × (Fld U × Fld U) => p.2.1 φ) := (measurable_distOn_apply φ).comp (measurable_fst.comp measurable_snd)
  have hs : MeasurableSet {p : X × (Fld U × Fld U) | p.1 ∈ C} := measurable_fst hC
  letI := mΩ
  have h := N30_2CondExpTransport.condExp_agrees_of_map_eq (P := P) (P' := P') hT hT' hlaw (historySigma_le X U) hg measurable_const hi hs hz'
  exact (ae_restrict_iff' ((measurable_fst.comp hT') hC)).2 h

end IGBlueprint.Lib.N30_2HistoryMean
