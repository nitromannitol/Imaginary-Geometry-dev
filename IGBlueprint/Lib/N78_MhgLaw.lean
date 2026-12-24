import IGBlueprint.Lib.N29_8PlaneMeasRel

/-!
# Node 78.1, the graph of the flow law: conditions on laws are Borel

For a family of probability laws `ν ω` which is measurable in `ω`: the image under a map which depends on `ω`, equality of two laws, independence of a
countable family of functions, a law of a pair which is a product, and "almost surely" are measurable in `ω`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace

namespace IGBlueprint.Lib.N78_Mhg

variable {Ω Z T T' : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace T] [MeasurableSpace T']

/-- A countable π-system which generates the space. -/
theorem exists_pi (T : Type) [MeasurableSpace T] [CountablyGenerated T] : ∃ A : ℕ → Set T, (∀ n, MeasurableSet (A n)) ∧ IsPiSystem (range A) ∧
    ‹MeasurableSpace T› = generateFrom (range A) := by
  obtain ⟨b, hb, hb'⟩ := CountablyGenerated.isCountablyGenerated (α := T)
  have h1 : (generateSetAlgebra b).Countable := countable_generateSetAlgebra hb
  obtain ⟨A, hA⟩ := h1.exists_eq_range ⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩
  have hg : ‹MeasurableSpace T› = generateFrom (range A) := by rw [← hA, generateFrom_generateSetAlgebra_eq]; exact hb'
  refine ⟨A, fun n => ?_, ?_, hg⟩
  · rw [hg]; exact measurableSet_generateFrom (mem_range_self n)
  · rw [← hA]
    rintro s hs t ht -
    exact isSetAlgebra_generateSetAlgebra.isSetRing.inter_mem hs ht

/-- The law as a kernel. -/
def ker {ν : Ω → Measure Z} (hν : Measurable ν) : Kernel Ω Z := ⟨ν, hν⟩

theorem mass_meas {ν : Ω → Measure Z} (hν : Measurable ν) [∀ ω, IsProbabilityMeasure (ν ω)] {S : Set (Ω × Z)} (hS : MeasurableSet S) :
    Measurable fun ω => ν ω {z | (ω, z) ∈ S} := by
  have : IsMarkovKernel (ker hν) := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (ν ω))⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := ker hν) hS

theorem sure_meas {ν : Ω → Measure Z} (hν : Measurable ν) [∀ ω, IsProbabilityMeasure (ν ω)] {P : Ω × Z → Prop} (hP : MeasurableSet {y | P y}) :
    MeasurableSet {ω | ∀ᵐ z ∂ν ω, P (ω, z)} :=
  measurableSet_eq_fun (mass_meas hν hP.compl) measurable_const

theorem map_meas {ν : Ω → Measure Z} (hν : Measurable ν) [∀ ω, IsProbabilityMeasure (ν ω)] {g : Ω × Z → T} (hg : Measurable g) :
    Measurable fun ω => (ν ω).map fun z => g (ω, z) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h : ∀ ω, (ν ω).map (fun z => g (ω, z)) s = ν ω {z | (ω, z) ∈ g ⁻¹' s} := fun ω => Measure.map_apply (hg.comp measurable_prodMk_left) hs
  simp only [h]
  exact mass_meas hν (hg hs)

/-- **Equality of laws.** -/
theorem eq_meas [CountablyGenerated T] {κ η : Ω → Measure T} (hκ : Measurable κ) (hη : Measurable η) [∀ ω, IsProbabilityMeasure (κ ω)]
    [∀ ω, IsProbabilityMeasure (η ω)] : MeasurableSet {ω | κ ω = η ω} := by
  obtain ⟨A, hA, hpi, hg⟩ := exists_pi T
  have e : {ω | κ ω = η ω} = ⋂ n, {ω | κ ω (A n) = η ω (A n)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n => by rw [h], fun h => ext_of_generate_finite _ hg hpi ?_ (by simp)⟩
    rintro _ ⟨n, rfl⟩; exact h n
  rw [e]
  exact .iInter fun n => measurableSet_eq_fun ((Measure.measurable_coe (hA n)).comp hκ) ((Measure.measurable_coe (hA n)).comp hη)

theorem prod_meas {κ : Ω → Measure T} {η : Ω → Measure T'} (hκ : Measurable κ) (hη : Measurable η) [∀ ω, IsProbabilityMeasure (κ ω)]
    [∀ ω, IsProbabilityMeasure (η ω)] : Measurable fun ω => (κ ω).prod (η ω) := by
  have : IsMarkovKernel (ker hκ) := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (κ ω))⟩
  have : IsMarkovKernel (ker hη) := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (η ω))⟩
  have h : (fun ω => (κ ω).prod (η ω)) = fun ω => (ker hκ ×ₖ ker hη) ω := by
    funext ω; rw [Kernel.prod_apply]; rfl
  rw [h]; exact Kernel.measurable _

/-- **Independence of countably many functions.** -/
theorem indep_meas {ι : Type} [Countable ι] [CountablyGenerated T] {ν : Ω → Measure Z} (hν : Measurable ν) [∀ ω, IsProbabilityMeasure (ν ω)]
    {g : ι → Ω × Z → T} (hg : ∀ i, Measurable (g i)) : MeasurableSet {ω | iIndepFun (fun i z => g i (ω, z)) (ν ω)} := by
  obtain ⟨A, hA, hpi, hgen⟩ := exists_pi T
  have hs : ∀ ω i, Measurable fun z => g i (ω, z) := fun ω i => (hg i).comp measurable_prodMk_left
  have e : {ω | iIndepFun (fun i z => g i (ω, z)) (ν ω)} = ⋂ q : (s : Finset ι) × (s → ℕ),
      {ω | ν ω {z | (ω, z) ∈ ⋂ i : q.1, g i ⁻¹' A (q.2 i)} = ∏ i : q.1, ν ω {z | (ω, z) ∈ g i ⁻¹' A (q.2 i)}} := by
    ext ω
    rw [mem_iInter]
    show iIndepFun _ _ ↔ _
    constructor
    · rintro h ⟨s, k⟩
      classical
      have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 h) s (sets := fun i => if h : i ∈ s then A (k ⟨i, h⟩) else univ) fun i hi => by
        simp only [hi, dite_true]; exact hA _
      have e1 : {z | (ω, z) ∈ ⋂ i : s, g i ⁻¹' A (k i)} = ⋂ i ∈ s, (fun z => g i (ω, z)) ⁻¹' (if h : i ∈ s then A (k ⟨i, h⟩) else univ) := by
        ext z
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage, Subtype.forall]
        exact forall_congr' fun i => forall_congr' fun hi => by simp [hi]
      show ν ω {z | (ω, z) ∈ ⋂ i : s, g i ⁻¹' A (k i)} = ∏ i : s, ν ω {z | (ω, z) ∈ g i ⁻¹' A (k i)}
      rw [e1, h1, ← Finset.prod_coe_sort s]
      exact Finset.prod_congr rfl fun i _ => by simp [i.2]; rfl
    · intro h
      refine iIndepSets.iIndep (m := fun i => MeasurableSpace.comap (fun z => g i (ω, z)) inferInstance) (fun i => (hs ω i).comap_le)
        (fun i => preimage (fun z => g i (ω, z)) '' range A) (fun i => ?_) (fun i => ?_) ?_
      · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hn
        exact ⟨s ∩ t, hpi s hs t ht (hn.elim fun z hz => ⟨g i (ω, z), hz⟩), rfl⟩
      · conv_lhs => rw [hgen]
        rw [comap_generateFrom]
      · refine (iIndepSets_iff _ _).2 fun s f hf => ?_
        choose! B hB hB' using hf
        choose! k hk using hB
        have h1 := h ⟨s, fun i => k i⟩
        have e1 : {z | (ω, z) ∈ ⋂ i : s, g i ⁻¹' A (k i)} = ⋂ i ∈ s, f i := by
          ext z
          simp only [mem_ofPred_eq, mem_iInter, mem_preimage, Subtype.forall]
          refine forall_congr' fun i => forall_congr' fun hi => ?_
          rw [← hB' i hi, ← hk i hi]; rfl
        have h2 : ν ω {z | (ω, z) ∈ ⋂ i : s, g i ⁻¹' A (k i)} = ∏ i : s, ν ω {z | (ω, z) ∈ g i ⁻¹' A (k i)} := h1
        rw [e1] at h2
        rw [h2, ← Finset.prod_coe_sort s]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← hB' i i.2, ← hk i i.2]; rfl
  rw [e]
  refine .iInter fun q => measurableSet_eq_fun (mass_meas hν (.iInter fun i => hg i (hA _))) ?_
  exact Finset.measurable_prod _ fun i _ => mass_meas hν (hg i (hA _))

end IGBlueprint.Lib.N78_Mhg
