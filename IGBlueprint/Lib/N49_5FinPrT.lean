import IGBlueprint.Lib.N49_5FinPrA
import IGBlueprint.Lib.N8_1FinSb

/-!
# Node 49.5, `ProdStep`: from countably many events to the law

`evB`: countably many events of a curve. `gen_pull`: a σ-algebra from the preimages. `tests_law`: if the pieces and the fields of finitely many cells
give the right probability to all events from two generating families, then the fields are independent with the right laws and each piece is the path of its field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped ENNReal

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib

/-- The event of a finite list. -/
def evB (l : List ℕ) : Set Curve := {c | ∀ k ∈ l, c ∈ natGeneratingSequence Curve k}

theorem evB_append (l l' : List ℕ) : evB (l ++ l') = evB l ∩ evB l' := by
  ext g; simp only [evB, List.mem_append, mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩, fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem evB_nil : evB [] = univ := by ext g; simp [evB]

theorem meas_evB (l : List ℕ) : MeasurableSet (evB l) := by
  have e : evB l = ⋂ k ∈ {k | k ∈ l}, natGeneratingSequence Curve k := by ext c; simp [evB]
  rw [e]
  exact MeasurableSet.biInter (List.finite_toSet l).countable fun k _ => measurableSet_natGeneratingSequence k

theorem gen_evB : generateFrom (range evB) = (inferInstance : MeasurableSpace Curve) := by
  apply le_antisymm
  · refine generateFrom_le ?_
    rintro _ ⟨l, rfl⟩; exact meas_evB l
  · refine le_of_eq_of_le (generateFrom_natGeneratingSequence Curve).symm (generateFrom_mono ?_)
    rintro _ ⟨k, rfl⟩; exact ⟨[k], by ext c; simp [evB]⟩

theorem pi_evB : IsPiSystem (range evB) := by
  rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩ -
  exact ⟨l ++ l', evB_append l l'⟩

variable {Ω : Type} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- **A σ-algebra from the preimages.** -/
theorem gen_pull {Y : Type} [mY : MeasurableSpace Y] {F : Ω → Y} {𝒜 : Set (Set Ω)} (h0 : ∅ ∈ 𝒜) (hg : MeasurableSpace.comap F mY = generateFrom 𝒜) :
    generateFrom {E | MeasurableSet E ∧ F ⁻¹' E ∈ 𝒜} = mY := by
  have hle : generateFrom {E | MeasurableSet E ∧ F ⁻¹' E ∈ 𝒜} ≤ mY := generateFrom_le fun E h => h.1
  refine le_antisymm hle fun E hE => ?_
  have key : ∀ A, MeasurableSet[generateFrom 𝒜] A → ∃ E', MeasurableSet[generateFrom {E | MeasurableSet E ∧ F ⁻¹' E ∈ 𝒜}] E' ∧ F ⁻¹' E' = A := by
    intro A hA
    refine generateFrom_induction (C := 𝒜) (p := fun A _ => ∃ E', MeasurableSet[generateFrom {E | MeasurableSet E ∧ F ⁻¹' E ∈ 𝒜}] E' ∧ F ⁻¹' E' = A)
      ?_ ?_ ?_ ?_ A hA
    · intro A hA h1
      rw [← hg] at h1
      obtain ⟨E', h2, h3⟩ := h1
      exact ⟨E', measurableSet_generateFrom ⟨h2, by rw [h3]; exact hA⟩, h3⟩
    · exact ⟨∅, @MeasurableSet.empty _ (generateFrom _), preimage_empty⟩
    · rintro A - ⟨E', h1, h2⟩; exact ⟨E'ᶜ, h1.compl, by rw [preimage_compl, h2]⟩
    · intro f _ h1
      choose E' h2 h3 using h1
      exact ⟨⋃ n, E' n, MeasurableSet.iUnion h2, by rw [preimage_iUnion]; exact iUnion_congr h3⟩
  obtain ⟨E', h1, h2⟩ := key (F ⁻¹' E) (hg ▸ ⟨E, hE, rfl⟩)
  have h3 : MeasurableSet E' := hle _ h1
  have n1 : MeasurableSet[generateFrom {E | MeasurableSet E ∧ F ⁻¹' E ∈ 𝒜}] (E \ E') :=
    measurableSet_generateFrom ⟨hE.diff h3, by rw [preimage_sdiff, h2, sdiff_self]; exact h0⟩
  have n2 : MeasurableSet[generateFrom {E | MeasurableSet E ∧ F ⁻¹' E ∈ 𝒜}] (E' \ E) :=
    measurableSet_generateFrom ⟨h3.diff hE, by rw [preimage_sdiff, h2, sdiff_self]; exact h0⟩
  have e : E = (E' \ (E' \ E)) ∪ (E \ E') := by
    ext x; simp only [mem_union, Set.mem_sdiff, not_and, not_not]; tauto
  rw [e]; exact (h1.diff n2).union n1

/-- **The law from the tests.** -/
theorem tests_law {ι : Type} [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ι → Ω → Curve} {F : ι → Ω → HField} {J : ι → Measure HField}
    [∀ i, IsProbabilityMeasure (J i)] {Ψ : ι → HField → Curve} (hP : ∀ i, AEMeasurable (P i) μ) (hF : ∀ i, Measurable (F i))
    (hΨ : ∀ i, AEMeasurable (Ψ i) (J i)) {𝒜 : ι → Set (Set Ω)} (a1 : ∀ i, IsPiSystem (𝒜 i)) (a2 : ∀ i, univ ∈ 𝒜 i) (a3 : ∀ i, ∅ ∈ 𝒜 i)
    (a4 : ∀ i, MeasurableSpace.comap (F i) inferInstance = generateFrom (𝒜 i))
    (h : ∀ (B : ι → List ℕ) (E : ι → Set HField), (∀ i, MeasurableSet (E i) ∧ F i ⁻¹' E i ∈ 𝒜 i) →
      μ (⋂ i, P i ⁻¹' evB (B i) ∩ F i ⁻¹' E i) = ∏ i, J i (Ψ i ⁻¹' evB (B i) ∩ E i)) :
    (∀ i, HasLawOn μ (F i) (J i)) ∧ (∀ i, ∀ᵐ ω ∂μ, P i ω = Ψ i (F i ω)) ∧ iIndepFun F μ := by
  classical
  have hg : ∀ i, AEMeasurable (fun h => (Ψ i h, h)) (J i) := fun i => (hΨ i).prodMk aemeasurable_id
  let ν : ι → Measure (Curve × HField) := fun i => (J i).map fun h => (Ψ i h, h)
  have hν : ∀ i, IsProbabilityMeasure (ν i) := fun i => (Measure.isProbabilityMeasure_map_iff (hg i)).2 inferInstance
  have hT : ∀ i, AEMeasurable (fun ω => (P i ω, F i ω)) μ := fun i => (hP i).prodMk (hF i).aemeasurable
  let 𝓔 : ι → Set (Set HField) := fun i => {E | MeasurableSet E ∧ F i ⁻¹' E ∈ 𝒜 i}
  have hE : ∀ i, generateFrom (𝓔 i) = (inferInstance : MeasurableSpace HField) := fun i => gen_pull (a3 i) (a4 i)
  have hEu : ∀ i, univ ∈ 𝓔 i := fun i => ⟨MeasurableSet.univ, by rw [preimage_univ]; exact a2 i⟩
  have hEpi : ∀ i, IsPiSystem (𝓔 i) := fun i => by
    rintro E ⟨h1, h2⟩ E' ⟨h1', h2'⟩ -
    refine ⟨h1.inter h1', ?_⟩
    rw [preimage_inter]
    rcases (F i ⁻¹' E ∩ F i ⁻¹' E').eq_empty_or_nonempty with e | e
    · rw [e]; exact a3 i
    · exact a1 i _ h2 _ h2' e
  have hBu : univ ∈ range evB := ⟨[], evB_nil⟩
  let 𝒞 : ι → Set (Set (Curve × HField)) := fun i => image2 (· ×ˢ ·) (range evB) (𝓔 i)
  have hC : ∀ i, generateFrom (𝒞 i) = (inferInstance : MeasurableSpace (Curve × HField)) := fun i => by
    have h1 := generateFrom_prod_eq (C := range evB) (D := 𝓔 i) ⟨fun _ => univ, fun _ => hBu, iUnion_const _⟩ ⟨fun _ => univ, fun _ => hEu i, iUnion_const _⟩
    rw [gen_evB, hE i] at h1; exact h1.symm
  have hCu : ∀ i, univ ∈ 𝒞 i := fun i => ⟨univ, hBu, univ, hEu i, univ_prod_univ⟩
  have main : Measure.pi ν = μ.map fun ω i => (P i ω, F i ω) := by
    refine Measure.pi_eq_generateFrom hC (fun i => pi_evB.prod (hEpi i))
      (fun i => ⟨fun _ => univ, fun _ => hCu i, fun _ => measure_lt_top _ _, iUnion_const _⟩) fun s hs => ?_
    choose B hB E hE' e using hs
    choose l hl using hB
    have hms : ∀ i, MeasurableSet (s i) := fun i => by rw [← e i, ← hl i]; exact (meas_evB _).prod (hE' i).1
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hT) (MeasurableSet.univ_pi hms)]
    have e2 : (fun ω i => (P i ω, F i ω)) ⁻¹' univ.pi s = ⋂ i, P i ⁻¹' evB (l i) ∩ F i ⁻¹' E i := by
      ext ω; simp only [mem_preimage, mem_univ_pi, mem_iInter, mem_inter_iff]
      exact forall_congr' fun i => by rw [← e i, ← hl i]; rfl
    rw [e2, h l E hE']
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.map_apply_of_aemeasurable (hg i) (hms i), ← e i, ← hl i]; rfl
  have marg : ∀ i, μ.map (fun ω => (P i ω, F i ω)) = ν i := fun i => by
    have h1 := (measurePreserving_eval ν i).map_eq
    rw [main, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable (aemeasurable_pi_iff.2 hT)] at h1
    exact h1
  refine ⟨fun i => ⟨(hF i).aemeasurable, ?_⟩, fun i => ?_, ?_⟩
  · have h1 := congrArg (Measure.map Prod.snd) (marg i)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hT i), AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hg i)] at h1
    exact h1.trans Measure.map_id
  · have hm : MeasurableSet {p : Curve × HField | p.1 = (hΨ i).mk (Ψ i) p.2} := measurableSet_eq_fun measurable_fst ((hΨ i).measurable_mk.comp measurable_snd)
    have h1 : ∀ᵐ p ∂ν i, p.1 = (hΨ i).mk (Ψ i) p.2 := (ae_map_iff (hg i) hm).2 (hΨ i).ae_eq_mk
    have h2 : ∀ᵐ p ∂ν i, Ψ i p.2 = (hΨ i).mk (Ψ i) p.2 := by
      have h3 : (ν i).map Prod.snd = J i := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hg i)]; exact Measure.map_id
      have h4 : ∀ m : HField → Curve, (∀ᵐ h ∂J i, Ψ i h = m h) → ∀ᵐ p ∂ν i, Ψ i p.2 = m p.2 := fun m h4 => by
        rw [← h3] at h4; exact ae_of_ae_map measurable_snd.aemeasurable h4
      exact h4 _ (hΨ i).ae_eq_mk
    have h3 := h1.and h2
    rw [← marg i] at h3
    exact (ae_of_ae_map (hT i) h3).mono fun ω hω => hω.1.trans hω.2.symm
  · have h1 : iIndepFun (fun i ω => (P i ω, F i ω)) μ := by
      rw [iIndepFun_iff_map_fun_eq_pi_map hT, ← main]
      exact congrArg _ (funext fun i => (marg i).symm)
    exact h1.comp (fun _ => Prod.snd) fun _ => measurable_snd

end IGBlueprint.Lib.N49_5Fin
