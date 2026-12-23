import IGBlueprint.Laws
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The clauses about a law are Borel in the law

Coding lemmas for the analytic graph of the flow laws (node 78.1). The law of the moving path, with whatever is
chosen beside it, is a point of `ProbabilityMeasure Z`; the data `w` of the cut is a parameter. Then the a.e.
clauses, equality of laws, products (conditional laws which do not depend on the past), independence and "the
second coordinate is a function of the first" are Borel in `(w, law)`, and a standard Borel witness can be coded
by a real number.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter Function
open scoped ENNReal Topology symmDiff

namespace IGBlueprint.Lib.N78_1LawCode

variable {W X Y Z V : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace V]

/-- The law as a Markov kernel of the pair (parameter, law). -/
def lawKernel : Kernel (W × ProbabilityMeasure Z) Z :=
  ⟨fun p => (p.2 : Measure Z), measurable_subtype_coe.comp measurable_snd⟩

instance : IsMarkovKernel (lawKernel (W := W) (Z := Z)) := ⟨fun p => p.2.2⟩

/-- The measure of a section of a Borel set is Borel in the parameter and the law. -/
theorem measurable_section {S : Set (W × Z)} (hS : MeasurableSet S) :
    Measurable (fun p : W × ProbabilityMeasure Z => (p.2 : Measure Z) (Prod.mk p.1 ⁻¹' S)) := by
  have h : MeasurableSet {q : (W × ProbabilityMeasure Z) × Z | (q.1.1, q.2) ∈ S} :=
    hS.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact Kernel.measurable_kernel_prodMk_left (κ := lawKernel (W := W) (Z := Z)) h

/-- An a.e. clause is Borel. -/
theorem measurableSet_ae {S : Set (W × Z)} (hS : MeasurableSet S) :
    MeasurableSet {p : W × ProbabilityMeasure Z | ∀ᵐ z ∂(p.2 : Measure Z), (p.1, z) ∈ S} := by
  have h : {p : W × ProbabilityMeasure Z | ∀ᵐ z ∂(p.2 : Measure Z), (p.1, z) ∈ S}
      = {p | (p.2 : Measure Z) (Prod.mk p.1 ⁻¹' Sᶜ) = 0} := by
    ext p
    exact ae_iff
  rw [h]
  exact measurable_section hS.compl (measurableSet_singleton 0)

/-- The law of a map with a parameter is Borel. -/
theorem measurable_mapLaw {F : W → Z → V} (hF : Measurable (uncurry F)) :
    Measurable (fun p : W × ProbabilityMeasure Z => (p.2 : Measure Z).map (F p.1)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun p : W × ProbabilityMeasure Z => ((p.2 : Measure Z).map (F p.1)) s)
      = fun p => (p.2 : Measure Z) (Prod.mk p.1 ⁻¹' (uncurry F ⁻¹' s)) := by
    funext p
    rw [Measure.map_apply (show Measurable (F p.1) from hF.comp measurable_prodMk_left) hs]
    rfl
  rw [e]
  exact measurable_section (hF hs)

/-- Equality of two finite measures which depend measurably on a parameter is Borel. -/
theorem measurableSet_measure_eq [CountablyGenerated V] {m₁ m₂ : W → Measure V} (h1 : Measurable m₁)
    (h2 : Measurable m₂) [∀ w, IsFiniteMeasure (m₁ w)] : MeasurableSet {w | m₁ w = m₂ w} := by
  set C : Finset ℕ → Set V := fun t => ⋂ i ∈ t, natGeneratingSequence V i with hC
  have hCm : ∀ t, MeasurableSet (C t) := fun t =>
    t.measurableSet_biInter fun i _ => measurableSet_natGeneratingSequence i
  have hpi : IsPiSystem (range C) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨a ∪ b, Finset.set_biInter_inter a b _⟩
  have hgen : ‹MeasurableSpace V› = generateFrom (range C) := by
    refine le_antisymm ?_ (generateFrom_le (by rintro _ ⟨t, rfl⟩; exact hCm t))
    conv_lhs => rw [← generateFrom_natGeneratingSequence V]
    refine generateFrom_mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨{n}, Finset.set_biInter_singleton n _⟩
  have h : {w | m₁ w = m₂ w} = ⋂ t : Finset ℕ, {w | m₁ w (C t) = m₂ w (C t)} := by
    ext w
    simp only [mem_iInter]
    constructor
    · intro e t
      show m₁ w (C t) = m₂ w (C t)
      rw [show m₁ w = m₂ w from e]
    · intro e
      refine ext_of_generate_finite (range C) hgen hpi (by rintro _ ⟨t, rfl⟩; exact e t) ?_
      have := e ∅
      simpa [hC] using this
  rw [h]
  exact MeasurableSet.iInter fun t => measurableSet_eq_fun ((Measure.measurable_coe (hCm t)).comp h1)
    ((Measure.measurable_coe (hCm t)).comp h2)

/-- "`Y'` is independent of `X'` and has law `F w`" is Borel. -/
theorem measurableSet_prodLaw [CountablyGenerated X] [CountablyGenerated Y] {X' : W → Z → X} {Y' : W → Z → Y}
    (hX : Measurable (uncurry X')) (hY : Measurable (uncurry Y')) {F : W → Measure Y} (hF : Measurable F)
    [∀ w, IsProbabilityMeasure (F w)] :
    MeasurableSet {p : W × ProbabilityMeasure Z |
      (p.2 : Measure Z).map (fun z => (X' p.1 z, Y' p.1 z)) = ((p.2 : Measure Z).map (X' p.1)).prod (F p.1)} := by
  have hXY : Measurable (uncurry fun w z => (X' w z, Y' w z)) := hX.prodMk hY
  let κ₁ : Kernel (W × ProbabilityMeasure Z) X := ⟨fun p => (p.2 : Measure Z).map (X' p.1), measurable_mapLaw hX⟩
  let κ₂ : Kernel (W × ProbabilityMeasure Z) Y := ⟨fun p => F p.1, hF.comp measurable_fst⟩
  have : IsMarkovKernel κ₁ := ⟨fun p => by
    have : IsProbabilityMeasure (p.2 : Measure Z) := p.2.2
    show IsProbabilityMeasure ((p.2 : Measure Z).map (X' p.1))
    infer_instance⟩
  have : IsMarkovKernel κ₂ := ⟨fun p => show IsProbabilityMeasure (F p.1) from inferInstance⟩
  have h2 : Measurable fun p : W × ProbabilityMeasure Z => ((p.2 : Measure Z).map (X' p.1)).prod (F p.1) := by
    have e : (fun p : W × ProbabilityMeasure Z => ((p.2 : Measure Z).map (X' p.1)).prod (F p.1))
        = fun p => (κ₁ ×ₖ κ₂) p := by
      funext p
      rw [Kernel.prod_apply]
      rfl
    rw [e]
    exact (κ₁ ×ₖ κ₂).measurable
  have : ∀ p : W × ProbabilityMeasure Z,
      IsFiniteMeasure ((p.2 : Measure Z).map (fun z => (X' p.1 z, Y' p.1 z))) := fun p => by
    have := p.2.2
    infer_instance
  exact measurableSet_measure_eq (measurable_mapLaw hXY) h2

/-- `Given` with a kernel which does not depend on the past is the product law. -/
theorem given_const_iff {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X}
    {G : Ω → Y} (hF : Measurable F) (hG : Measurable G) (ν : Measure Y) [IsProbabilityMeasure ν] :
    Given P F G (fun _ => ν) ↔ P.map (fun ω => (F ω, G ω)) = (P.map F).prod ν := by
  have key : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      (∫⁻ _ in F ⁻¹' A, ν B ∂P) = ((P.map F).prod ν) (A ×ˢ B)
        ∧ P {ω | F ω ∈ A ∧ G ω ∈ B} = P.map (fun ω => (F ω, G ω)) (A ×ˢ B) := by
    intro A B hA hB
    refine ⟨?_, ?_⟩
    · rw [setLIntegral_const, Measure.prod_prod, Measure.map_apply hF hA, mul_comm]
    · rw [Measure.map_apply (hF.prodMk hG) (hA.prod hB)]
      rfl
  constructor
  · intro h
    refine (Measure.prod_eq fun A B hA hB => ?_).symm
    rw [← (key A B hA hB).2, h.2.2.2.2 A B hA hB, (key A B hA hB).1, Measure.prod_prod]
  · intro h
    refine ⟨hF.aemeasurable, hG.aemeasurable, aemeasurable_const, Eventually.of_forall fun _ => inferInstance,
      fun A B hA hB => ?_⟩
    rw [(key A B hA hB).2, h, (key A B hA hB).1]

/-- Independence of countably many maps with a parameter is Borel. -/
theorem measurableSet_iIndepFun {ι : Type*} [Countable ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    [∀ i, CountablyGenerated (β i)] {F : ∀ i, W → Z → β i} (hF : ∀ i, Measurable (uncurry (F i))) :
    MeasurableSet {p : W × ProbabilityMeasure Z | iIndepFun (fun i => F i p.1) (p.2 : Measure Z)} := by
  classical
  set C : ∀ i, Finset ℕ → Set (β i) := fun i t => ⋂ n ∈ t, natGeneratingSequence (β i) n with hC
  have hCm : ∀ i t, MeasurableSet (C i t) := fun i t =>
    t.measurableSet_biInter fun n _ => measurableSet_natGeneratingSequence n
  have hpi : ∀ i, IsPiSystem (range (C i)) := by
    rintro i _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨a ∪ b, Finset.set_biInter_inter a b _⟩
  have hgen : ∀ i, (inferInstance : MeasurableSpace (β i)) = generateFrom (range (C i)) := by
    intro i
    refine le_antisymm ?_ (generateFrom_le (by rintro _ ⟨t, rfl⟩; exact hCm i t))
    conv_lhs => rw [← generateFrom_natGeneratingSequence (β i)]
    refine generateFrom_mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨{n}, Finset.set_biInter_singleton n _⟩
  have hFm : ∀ (i) (w : W), Measurable (F i w) := fun i w => (hF i).comp measurable_prodMk_left
  have h : {p : W × ProbabilityMeasure Z | iIndepFun (fun i => F i p.1) (p.2 : Measure Z)}
      = ⋂ s : Finset ι, ⋂ t : (∀ i : s, Finset ℕ),
        {p | (p.2 : Measure Z) (⋂ i : s, F i p.1 ⁻¹' C i (t i))
          = ∏ i : s, (p.2 : Measure Z) (F i p.1 ⁻¹' C i (t i))} := by
    ext p
    simp only [mem_iInter]
    constructor
    · intro hp s t
      have := hp.precomp (g := fun i : s => (i : ι)) Subtype.val_injective
      have := this.measure_inter_preimage_eq_mul Finset.univ
        (sets := fun i : s => C i (t i)) (fun i _ => hCm _ _)
      simpa using this
    · intro e
      have : IsProbabilityMeasure (p.2 : Measure Z) := p.2.2
      refine iIndepSets.iIndep (m := fun i => MeasurableSpace.comap (F i p.1) inferInstance)
        (fun i => (hFm i p.1).comap_le) (fun i => preimage (F i p.1) '' range (C i))
        (fun i => ?_) (fun i => ?_) ?_
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact ⟨a ∩ b, hpi i a ha b hb (let ⟨z, hz⟩ := hne; ⟨F i p.1 z, hz⟩), rfl⟩
      · conv_lhs => rw [hgen i]
        rw [MeasurableSpace.comap_generateFrom]
      · rw [iIndepSets_iff]
        intro s f hf
        have : ∀ i : s, ∃ t, F i p.1 ⁻¹' C i t = f i := fun i => by
          obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hf i i.2
          exact ⟨t, ht⟩
        choose t ht using this
        have h1 : (p.2 : Measure Z) (⋂ i : s, F i p.1 ⁻¹' C i (t i))
            = ∏ i : s, (p.2 : Measure Z) (F i p.1 ⁻¹' C i (t i)) := e s t
        rw [iInter_congr ht, Finset.prod_congr rfl (fun (i : s) _ => congrArg (p.2 : Measure Z) (ht i))] at h1
        rw [Finset.prod_coe_sort s (fun i => (p.2 : Measure Z) (f i))] at h1
        rw [← h1]
        congr 1
        ext z
        simp
  rw [h]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => ?_
  have h1 : ∀ i : s, MeasurableSet {q : W × Z | F i q.1 q.2 ∈ C i (t i)} := fun i =>
    hF i (hCm _ _)
  have h2 : MeasurableSet {q : W × Z | ∀ i : s, F i q.1 q.2 ∈ C i (t i)} := by
    have : {q : W × Z | ∀ i : s, F i q.1 q.2 ∈ C i (t i)} = ⋂ i : s, {q | F i q.1 q.2 ∈ C i (t i)} := by
      ext q
      simp
    rw [this]
    exact MeasurableSet.iInter h1
  refine measurableSet_eq_fun ?_ (Finset.measurable_prod _ fun i _ => measurable_section (h1 i))
  have e : (fun p : W × ProbabilityMeasure Z => (p.2 : Measure Z) (⋂ i : s, F i p.1 ⁻¹' C i (t i)))
      = fun p => (p.2 : Measure Z) (Prod.mk p.1 ⁻¹' {q : W × Z | ∀ i : s, F i q.1 q.2 ∈ C i (t i)}) := by
    funext p
    congr 1
    ext z
    simp
  rw [e]
  exact measurable_section h2

/-! ### The second coordinate as a function of the first -/

/-- The countable algebra which approximates the Borel sets of the first coordinate. -/
def algebra (X : Type*) [MeasurableSpace X] [CountablyGenerated X] : Set (Set X) :=
  generateSetAlgebra (range (natGeneratingSequence X))

theorem algebra_countable [CountablyGenerated X] : (algebra X).Countable :=
  countable_generateSetAlgebra (countable_range _)

theorem algebra_generates [CountablyGenerated X] : ‹MeasurableSpace X› = generateFrom (algebra X) := by
  rw [algebra, generateFrom_generateSetAlgebra_eq, generateFrom_natGeneratingSequence]

theorem algebra_measurable [CountablyGenerated X] {A : Set X} (hA : A ∈ algebra X) : MeasurableSet A := by
  have := measurableSet_generateFrom hA
  rwa [← algebra_generates] at this

/-- A finite measure lives on a graph iff every set of the second coordinate is, up to small sets, a set of the
first one. -/
theorem graph_iff [CountablyGenerated X] [CountablyGenerated Y] [SeparatesPoints Y] [StandardBorelSpace Y]
    [Nonempty Y] (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    (∃ f : X → Y, Measurable f ∧ ∀ᵐ z ∂μ, z.2 = f z.1) ↔
      ∀ n k : ℕ, ∃ A ∈ algebra X,
        μ ((Prod.fst ⁻¹' A) ∆ (Prod.snd ⁻¹' natGeneratingSequence Y n)) < 2⁻¹ ^ k := by
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k
  constructor
  · rintro ⟨f, hf, h⟩ n k
    have hB : MeasurableSet (f ⁻¹' natGeneratingSequence Y n) := hf (measurableSet_natGeneratingSequence n)
    have hfull : (algebra X).Countable ∧ (algebra X) ⊆ algebra X ∧ (μ.map Prod.fst) (⋃₀ algebra X)ᶜ = 0 := by
      refine ⟨algebra_countable, subset_rfl, ?_⟩
      have : (⋃₀ algebra X) = univ :=
        eq_univ_of_univ_subset (subset_sUnion_of_mem isSetAlgebra_generateSetAlgebra.univ_mem)
      rw [this, compl_univ, measure_empty]
    obtain ⟨A, hA, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ.map Prod.fst) isSetAlgebra_generateSetAlgebra.isSetRing ⟨_, hfull⟩ algebra_generates hB (hpos k)
    refine ⟨A, hA, ?_⟩
    have e : ((Prod.fst ⁻¹' A) ∆ (Prod.snd ⁻¹' natGeneratingSequence Y n) : Set (X × Y))
        =ᵐ[μ] Prod.fst ⁻¹' (A ∆ (f ⁻¹' natGeneratingSequence Y n)) := by
      filter_upwards [h] with z hz
      refine propext ?_
      show z ∈ (Prod.fst ⁻¹' A) ∆ (Prod.snd ⁻¹' natGeneratingSequence Y n)
        ↔ z ∈ Prod.fst ⁻¹' (A ∆ (f ⁻¹' natGeneratingSequence Y n))
      simp only [mem_symmDiff, mem_preimage, hz]
    rw [measure_congr e, ← Measure.map_apply measurable_fst ((algebra_measurable hA).symmDiff hB)]
    exact hlt
  · intro h
    have step : ∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧
        ∀ᵐ z ∂μ, (z.1 ∈ B ↔ z.2 ∈ natGeneratingSequence Y n) := by
      intro n
      choose A hA hlt using h n
      refine ⟨{x | ∀ N : ℕ, ∃ k ≥ N, x ∈ A k}, ?_, ?_⟩
      · have : {x | ∀ N : ℕ, ∃ k ≥ N, x ∈ A k} = ⋂ N : ℕ, ⋃ k ≥ N, A k := by
          ext x
          simp
        rw [this]
        exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
          algebra_measurable (hA k)
      · have hsum : (∑' k, μ ((Prod.fst ⁻¹' A k) ∆ (Prod.snd ⁻¹' natGeneratingSequence Y n))) ≠ ∞ := by
          refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (hlt k).le)
          rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
          exact ENNReal.ofNat_ne_top
        filter_upwards [ae_eventually_notMem hsum] with z hz
        obtain ⟨N, hN⟩ := eventually_atTop.1 hz
        have hk : ∀ k ≥ N, (z.1 ∈ A k ↔ z.2 ∈ natGeneratingSequence Y n) := by
          intro k hk
          have := hN k hk
          simp only [mem_symmDiff, mem_preimage, not_or, not_and, not_not] at this
          exact ⟨this.1, this.2⟩
        constructor
        · intro hx
          obtain ⟨k, hkN, hxk⟩ := hx N
          exact (hk k hkN).1 hxk
        · intro hy M
          exact ⟨max M N, le_max_left _ _, (hk _ (le_max_right _ _)).2 hy⟩
    choose B hB hae using step
    classical
    have he : MeasurableEmbedding (mapNatBool Y) :=
      (measurable_mapNatBool Y).measurableEmbedding (injective_mapNatBool Y)
    obtain ⟨g, hg, hge⟩ := he.exists_measurable_extend (g := (id : Y → Y)) measurable_id
      (fun _ => ‹Nonempty Y›)
    refine ⟨fun x => g (fun n => decide (x ∈ B n)), hg.comp (measurable_pi_iff.2 fun n => ?_), ?_⟩
    · refine measurable_to_bool ?_
      have : (fun x => decide (x ∈ B n)) ⁻¹' {true} = B n := by
        ext x
        simp
      rw [this]
      exact hB n
    · filter_upwards [ae_all_iff.2 hae] with z hz
      have : (fun n => decide (z.1 ∈ B n)) = mapNatBool Y z.2 := by
        funext n
        exact decide_eq_decide.2 (hz n)
      show z.2 = g (fun n => decide (z.1 ∈ B n))
      rw [this]
      exact (congrFun hge z.2).symm

/-- The laws which live on a graph form a Borel set. -/
theorem measurableSet_graph [CountablyGenerated X] [CountablyGenerated Y] [SeparatesPoints Y]
    [StandardBorelSpace Y] [Nonempty Y] :
    MeasurableSet {μ : ProbabilityMeasure (X × Y) |
      ∃ f : X → Y, Measurable f ∧ ∀ᵐ z ∂(μ : Measure (X × Y)), z.2 = f z.1} := by
  have h : {μ : ProbabilityMeasure (X × Y) | ∃ f : X → Y, Measurable f ∧ ∀ᵐ z ∂(μ : Measure (X × Y)), z.2 = f z.1}
      = ⋂ n : ℕ, ⋂ k : ℕ, ⋃ A ∈ algebra X,
        {μ : ProbabilityMeasure (X × Y) | (μ : Measure (X × Y)) ((Prod.fst ⁻¹' A) ∆ (Prod.snd ⁻¹' natGeneratingSequence Y n)) < 2⁻¹ ^ k} := by
    ext μ
    have : IsProbabilityMeasure (μ : Measure (X × Y)) := μ.2
    simp only [mem_iInter, mem_iUnion]
    refine (graph_iff (μ : Measure (X × Y))).trans ?_
    exact forall₂_congr fun n k => ⟨fun ⟨A, hA, h⟩ => ⟨A, hA, h⟩, fun ⟨A, hA, h⟩ => ⟨A, hA, h⟩⟩
  rw [h]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
    MeasurableSet.biUnion algebra_countable fun A hA => ?_
  exact measurableSet_lt ((Measure.measurable_coe (((algebra_measurable hA).preimage measurable_fst).symmDiff
    ((measurableSet_natGeneratingSequence n).preimage measurable_snd))).comp measurable_subtype_coe)
    measurable_const

/-! ### One real number for the witness -/

/-- A standard Borel witness can be coded by a real number. -/
theorem exists_real_code {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {T : Set (W × Y)}
    (hT : MeasurableSet T) {G : W → Prop} (h : ∀ w, (∃ y, (w, y) ∈ T) ↔ G w) :
    ∃ T' : Set (W × ℝ), MeasurableSet T' ∧ ∀ w, (∃ r, (w, r) ∈ T') ↔ G w := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real Y
  have he' : MeasurableEmbedding (Prod.map (id : W → W) e) := MeasurableEmbedding.id.prodMap he
  refine ⟨Prod.map id e '' T, he'.measurableSet_image.2 hT, fun w => ?_⟩
  refine Iff.trans ?_ (h w)
  constructor
  · rintro ⟨r, ⟨w', y⟩, hy, e'⟩
    obtain rfl : w' = w := congrArg Prod.fst e'
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨e y, (w, y), hy, rfl⟩

end IGBlueprint.Lib.N78_1LawCode
