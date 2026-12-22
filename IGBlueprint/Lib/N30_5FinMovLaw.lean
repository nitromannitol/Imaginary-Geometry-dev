import IGBlueprint.Lib.N30_3FinCo
import IGBlueprint.Lib.N30_3FinTdA
import IGBlueprint.Lib.N30_4FinMix

/-!
# Node 30.5: conditional laws of integers under a change of the record

`exists_version`: conditional laws which are measurable and probability measures everywhere. `given_same`: two records
which are functions of each other have the same conditional laws. `given_out`: the integers are changed by a function
which depends on the record. `latticeLaw_map`: the image of a discrete Gaussian law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMov

open IGBlueprint IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_3FinCo

section Kernels

variable {Ω X X' Y Y' : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
  [MeasurableSpace Y'] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}

/-- **A good version of the conditional laws.** -/
theorem exists_version [Nonempty Y] (h : Given P F G K) : ∃ K' : X → Measure Y, Measurable K' ∧
    (∀ x, IsProbabilityMeasure (K' x)) ∧ (∀ᵐ ω ∂P, K' (F ω) = K (F ω)) ∧ Given P F G K' := by
  obtain ⟨hF, hG, hm, hp, hr⟩ := h
  set S : Set X := {x | hm.mk K x univ = 1} with hS
  have hSm : MeasurableSet S := (Measure.measurable_coe MeasurableSet.univ).comp hm.measurable_mk (measurableSet_singleton 1)
  set K' : X → Measure Y := fun x => if x ∈ S then hm.mk K x else Measure.dirac (Classical.arbitrary Y) with hK'
  have h1 : Measurable K' := Measurable.ite hSm hm.measurable_mk measurable_const
  have h2 : ∀ x, IsProbabilityMeasure (K' x) := fun x => by
    by_cases hx : x ∈ S
    · rw [show K' x = hm.mk K x from ite_eq_left hx]; exact ⟨hx⟩
    · rw [show K' x = _ from ite_eq_right hx]; infer_instance
  have h3 : ∀ᵐ ω ∂P, K' (F ω) = K (F ω) := by
    filter_upwards [ae_of_ae_map hF hm.ae_eq_mk, ae_of_ae_map hF hp] with ω h4 h5
    have h6 : F ω ∈ S := by show hm.mk K (F ω) univ = 1; rw [← h4]; exact h5.measure_univ
    rw [show K' (F ω) = hm.mk K (F ω) from ite_eq_left h6, h4]
  refine ⟨K', h1, h2, h3, hF, hG, h1.aemeasurable, ae_of_all _ h2, fun A B hA hB => (hr A B hA hB).trans ?_⟩
  exact lintegral_congr_ae (ae_restrict_of_ae (h3.mono fun ω h => congrArg (fun μ : Measure Y => μ B) h.symm))

/-- **Two records which are functions of each other.** -/
theorem given_same (h : Given P F G K) (hK : Measurable K) (hP : ∀ x, IsProbabilityMeasure (K x)) {Z : Ω → X'}
    (hZ : AEMeasurable Z P) {f : X' → X} (hf : Measurable f) (hfZ : ∀ᵐ ω ∂P, f (Z ω) = F ω)
    (hr : ∀ A, MeasurableSet A → Rd P F (Z ⁻¹' A)) : Given P Z G fun w => K (f w) := by
  refine ⟨hZ, h.2.1, (hK.comp hf).aemeasurable, ae_of_all _ fun w => hP _, fun A B hA hB => ?_⟩
  obtain ⟨C, hC, hCe⟩ := hr A hA
  have h1 : (Z ⁻¹' A : Set Ω) =ᵐ[P] (F ⁻¹' C : Set Ω) := hCe.mono fun ω hω => propext hω
  have h2 : {ω | Z ω ∈ A ∧ G ω ∈ B} =ᵐ[P] {ω | F ω ∈ C ∧ G ω ∈ B} :=
    hCe.mono fun ω hω => propext (and_congr_left fun _ => hω)
  rw [measure_congr h2, h.2.2.2.2 C B hC hB, setLIntegral_congr h1]
  exact lintegral_congr_ae (ae_restrict_of_ae (hfZ.mono fun ω hω => congrArg (fun y => K y B) hω.symm))

/-- **The value is changed by a function which depends on the record.** -/
theorem given_out [Countable Y] [MeasurableSingletonClass Y] (h : Given P F G K) (hK : Measurable K)
    (hP : ∀ x, IsProbabilityMeasure (K x)) {S : X → Y → Y'} (hS : ∀ y, Measurable fun x => S x y) {G' : Ω → Y'}
    (hG : ∀ᵐ ω ∂P, G' ω = S (F ω) (G ω)) : Given P F G' fun x => (K x).map (S x) := by
  have h1 := given_graph h hK hP hS hG
  have hS' : ∀ x, Measurable fun y => S x y := fun x => measurable_of_countable _
  have e : ∀ x, (graph K S x).map Prod.snd = (K x).map (S x) := fun x => by
    unfold graph
    rw [Measure.map_map measurable_snd (measurable_of_countable _)]; rfl
  refine ⟨h.1, measurable_snd.comp_aemeasurable h1.2.1, ?_, ae_of_all _ fun x => ?_, fun A B hA hB => ?_⟩
  · refine Measurable.aemeasurable ?_
    simp only [← e]
    exact (Measure.measurable_map _ measurable_snd).comp (measurable_graph hK hS)
  · have := hP x
    exact (Measure.isProbabilityMeasure_map_iff (hS' x).aemeasurable).2 this
  · refine (h1.2.2.2.2 A (Prod.snd ⁻¹' B) hA (measurable_snd hB)).trans (lintegral_congr fun ω => ?_)
    show _ = ((K (F ω)).map (S (F ω))) B
    rw [← e, Measure.map_apply measurable_snd hB]

/-- A function with countably many values which is read from the record. -/
theorem exists_fun {C : Type} [MeasurableSpace C] [Countable C] [Nonempty C] {V : Ω → C}
    (h : ∀ c, Rd P F {ω | V ω = c}) : ∃ g : X → C, Measurable g ∧ ∀ᵐ ω ∂P, g (F ω) = V ω := by
  choose D hD hDe using h
  obtain ⟨e, he⟩ := exists_surjective_nat C
  have hex : ∀ᵐ ω ∂P, V ω = V ω := ae_of_all _ fun _ => rfl
  let N : X → ℕ := fun x => if h : ∃ i, x ∈ D (e i) then Nat.find h else 0
  have hN : Measurable N := by
    have h1 : MeasurableSet {x | ∃ i, x ∈ D (e i)} := by
      have : {x | ∃ i, x ∈ D (e i)} = ⋃ i, D (e i) := by ext x; simp
      rw [this]; exact MeasurableSet.iUnion fun i => hD _
    refine measurable_to_countable' fun i => ?_
    have h2 : N ⁻¹' {i} = ({x | ∃ i, x ∈ D (e i)} ∩ (D (e i) ∩ ⋂ j < i, (D (e j))ᶜ)) ∪
        ({x | ∃ i, x ∈ D (e i)}ᶜ ∩ {_x | 0 = i}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff, N]
      by_cases hx : ∃ i, x ∈ D (e i)
      · rw [dite_eq_left hx, Nat.find_eq_iff]
        exact ⟨fun h3 => Or.inl ⟨hx, h3⟩, fun h3 => h3.elim (fun h4 => h4.2) fun h4 => absurd hx h4.1⟩
      · rw [dite_eq_right hx]
        exact ⟨fun h3 => Or.inr ⟨hx, h3⟩, fun h3 => h3.elim (fun h4 => absurd h4.1 hx) fun h4 => h4.2⟩
    rw [h2]
    exact (h1.inter ((hD _).inter (MeasurableSet.biInter (to_countable _) fun j _ => (hD _).compl))).union
      (h1.compl.inter (MeasurableSet.const _))
  refine ⟨fun x => e (N x), measurable_from_nat.comp hN, ?_⟩
  filter_upwards [ae_all_iff.2 hDe] with ω hω
  obtain ⟨i, hi⟩ := he (V ω)
  have hx : ∃ i, F ω ∈ D (e i) := ⟨i, (hω _).1 hi.symm⟩
  show e (N (F ω)) = V ω
  rw [show N (F ω) = Nat.find hx from dite_eq_left hx]
  exact ((hω _).2 (Nat.find_spec hx)).symm

end Kernels

/-! ### Discrete Gaussian laws -/

variable {n m : ℕ}

/-- **The image of a discrete Gaussian law** under an affine map which is injective on the lattice. -/
theorem latticeLaw_map {p : ℝ} {B : Set (Charges n)} {B' : Set (Charges m)} {Q : Charges n → ℝ} {Q' : Charges m → ℝ}
    {k : Charges n} {k' : Charges m} {ν : Measure (Charges n)} {T S : Charges n → Charges m}
    (h : latticeLaw p B Q k ν) (hS : ∀ b, S (k + b) = k' + T b) (hT : T 0 = 0) (h0 : 0 ∈ B) (hB : T '' B = B')
    (hi : InjOn T B) (hQ : ∀ b ∈ B, Q' (T b) = Q b)
    (hL : ∀ L : Fin n → ℝ, ∃ L' : Fin m → ℝ, ∀ b ∈ B, ∑ i, L' i * (T b i : ℝ) = ∑ l, L l * (b l : ℝ)) :
    latticeLaw p B' Q' k' (ν.map S) := by
  obtain ⟨hP, hs, L, hLl⟩ := h
  have hSm : Measurable S := measurable_of_countable _
  have hoff : ∀ j, j - k ∉ B → ν {j} = 0 := fun j hj => by
    by_contra h1
    exact hj ((hs (j - k)).1 (by rw [add_sub_cancel]; exact pos_iff_ne_zero.2 h1))
  have hon : ∀ b ∈ B, (ν.map S) {k' + T b} = ν {k + b} := fun b hb => by
    rw [Measure.map_apply hSm (measurableSet_singleton _)]
    have h1 : ν (S ⁻¹' {k' + T b} \ {k + b}) = 0 := by
      refine (measure_null_iff_singleton (to_countable _)).2 fun j hj => ?_
      refine hoff j fun hj' => hj.2 ?_
      have h2 : S j = k' + T b := hj.1
      rw [show j = k + (j - k) by rw [add_sub_cancel], hS] at h2
      have h3 := hi hj' hb (add_left_cancel h2)
      show j = k + b
      rw [← h3, add_sub_cancel]
    refine le_antisymm ?_ (measure_mono (singleton_subset_iff.2 (hS b)))
    calc ν (S ⁻¹' {k' + T b}) ≤ ν (S ⁻¹' {k' + T b} \ {k + b}) + ν {k + b} := by
          refine (measure_mono ?_).trans (measure_union_le _ _)
          rw [sdiff_union_self]; exact subset_union_left
      _ = ν {k + b} := by rw [h1, zero_add]
  have hzero : ∀ a, a ∉ B' → (ν.map S) {k' + a} = 0 := fun a ha => by
    rw [Measure.map_apply hSm (measurableSet_singleton _)]
    refine (measure_null_iff_singleton (to_countable _)).2 fun j hj => hoff j fun hj' => ha ?_
    have h2 : S j = k' + a := hj
    rw [show j = k + (j - k) by rw [add_sub_cancel], hS] at h2
    rw [← add_left_cancel h2, ← hB]
    exact mem_image_of_mem _ hj'
  obtain ⟨L', hL'⟩ := hL L
  refine ⟨(Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 hP, fun a => ?_, L', ?_⟩
  · constructor
    · intro h1; by_contra h2; rw [hzero a h2] at h1; exact lt_irrefl _ h1
    · rw [← hB]; rintro ⟨b, hb, rfl⟩
      rw [hon b hb]; exact (hs b).2 hb
  · rw [← hB]
    rintro _ ⟨b, hb, rfl⟩
    have h1 := hon 0 h0
    rw [hT, add_zero, add_zero] at h1
    show Real.log (((ν.map S) {k' + T b}).toReal / ((ν.map S) {k'}).toReal) = _
    rw [hon b hb, h1, hL' b hb, hQ b hb]
    exact hLl b hb

end IGBlueprint.Lib.N30_5FinMov
