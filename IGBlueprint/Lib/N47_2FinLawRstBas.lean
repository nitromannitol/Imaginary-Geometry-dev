import IGBlueprint.Lib.N47_2FinLawSpl
import IGBlueprint.Lib.N47_2FinWalUmt
import IGBlueprint.Lib.N29_8PlaneMeasRel
import IGBlueprint.Lib.DefectA06Cut

/-!
# Node 47.2, step `RestStep`: the space of codes, the points between the walks, countable tests of laws

The space `Cod` is a standard Borel space. `um_btw`, `um_into`: the conditions `Btw` and `Into` on the two walks are universally
measurable. `exists_tests`: a standard Borel space has a countable π-system which generates the Borel sets; so the equality of two
measurable families of laws and the independence of finitely many measurable families of maps are Borel conditions on the parameter.
`um_forall`: a condition on all codes of a Borel relation is universally measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N47_2Fin.Wal (UM besides right_eq left_eq um_side)
open IGBlueprint.Lib.N29_8Plane (Hs ext0)

/-! ### The space of codes -/

instance : LocallyCompactSpace Ch := (isClosed_closure (s := H)).isClosedEmbedding_subtypeVal.locallyCompactSpace
instance : LocallyCompactSpace Dm := (isOpen_ne_fun continuous_fst continuous_snd).isOpenEmbedding_subtypeVal.locallyCompactSpace
instance : LocallyCompactSpace Ic := (show IsLocallyClosed (Ico (0 : ℝ) 1) from
  (isClosed_Ici (a := (0 : ℝ))).isLocallyClosed.inter (isOpen_Iio (a := (1 : ℝ))).isLocallyClosed).locallyCompactSpace

instance : StandardBorelSpace C(Ch, ℂ) := inferInstance
instance : StandardBorelSpace C(Dm, ℝ) := inferInstance
instance : StandardBorelSpace C(Ic, ℝ) := inferInstance
instance : StandardBorelSpace Cod := inferInstance

/-! ### The walks -/

/-- The points between the walks do not depend on the point of the component. -/
theorem btw_iff {L R : Curve} {n : ℕ} : Btw L R n ↔ (planeList n ∈ H ∧ pt (planeList n) ∉ R.trace ∧ pt (planeList n) ∉ L.trace) ∧
    planeList n ∉ besides (Ioi 0) R.finiteTrace ∧ planeList n ∉ besides (Iio 0) L.finiteTrace := by
  have key : ∀ {I : Set ℝ} {A B : Set ℂ} {z p : ℂ}, A ⊆ B → p ∈ connectedComponentIn (QuantumZipper.H \ B) z → z ∈ QuantumZipper.H \ B →
      p ∈ besides I A → z ∈ besides I A := by
    intro I A B z p hAB hp hz ⟨h1, x, h2, h3, h4⟩
    have h5 : p ∈ connectedComponentIn (QuantumZipper.H \ A) z := connectedComponentIn_mono z (sdiff_subset_sdiff_right hAB) hp
    exact ⟨⟨hz.1, fun h => hz.2 (hAB h)⟩, x, h2, h3, by rwa [connectedComponentIn_eq h5]⟩
  constructor
  · rintro ⟨V, ⟨z, hz, h1, h2, rfl⟩, h3⟩
    have h4 := connectedComponentIn_subset _ _ h3
    exact ⟨⟨h4.1, fun h => h4.2 (Or.inl h), fun h => h4.2 (Or.inr h)⟩, fun h => h1 (key subset_union_left h3 hz h),
      fun h => h2 (key subset_union_right h3 hz h)⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    have h6 : planeList n ∈ QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace) := ⟨h1, fun h => h.elim h2 h3⟩
    exact ⟨_, ⟨_, h6, h4, h5, rfl⟩, mem_connectedComponentIn h6⟩

variable {X : Type} [MeasurableSpace X]

theorem UM.not {p : X → Prop} (hp : UM {a | p a}) : UM {a | ¬ p a} := hp.compl
theorem UM.imp {p q : X → Prop} (hp : UM {a | p a}) (hq : UM {a | q a}) : UM {a | p a → q a} := by
  have e : {a | p a → q a} = ({a | p a} ∩ {a | q a}ᶜ)ᶜ := by ext a; simp
  rw [e]; exact (hp.inter hq.compl).compl
theorem UM.forall {ι : Type*} [Countable ι] {p : ι → X → Prop} (h : ∀ i, UM {a | p i a}) : UM {a | ∀ i, p i a} := by
  rw [ofPred_forall]; exact UM.iInter h
theorem UM.exists {ι : Type*} [Countable ι] {p : ι → X → Prop} (h : ∀ i, UM {a | p i a}) : UM {a | ∃ i, p i a} := by
  rw [ofPred_exists]; exact UM.iUnion h
theorem UM.prop (p : Prop) : UM {_a : X | p} := UM.of (MeasurableSet.const p)

theorem um_besides {I : Set ℝ} (hI : IsOpen I) (z : ℂ) : UM {R : Curve | z ∉ besides I R.finiteTrace} := by
  have h := (um_side hI).imp_pre (f := fun R : Curve => (Curve.const (pt z), R)) (measurable_const.prodMk measurable_id)
  convert h using 1
  ext R
  have e : (Curve.const (pt z)).finiteTrace = {z} := by
    ext w
    show pt w ∈ (Curve.const (pt z)).trace ↔ _
    rw [DefectA06.trace_const]
    exact ⟨fun h => OnePoint.coe_injective h, fun h => congrArg pt h⟩
  show _ ↔ (Curve.const (pt z)).finiteTrace ∩ besides I R.finiteTrace = ∅
  rw [e, singleton_inter_eq_empty]
  exact Iff.rfl

theorem um_btw {L R : X → Curve} (hL : Measurable L) (hR : Measurable R) (n : ℕ) : UM {x | Btw (L x) (R x) n} := by
  simp only [btw_iff]
  refine UM.and ((UM.prop _).and ((UM.of ?_).and (UM.of ?_))) (UM.and ?_ ?_)
  · exact (measurableSet_setOfPred.2 (Wal.meas_on hR measurable_const)).compl
  · exact (measurableSet_setOfPred.2 (Wal.meas_on hL measurable_const)).compl
  · exact (um_besides isOpen_Ioi _).sub_pre hR
  · exact (um_besides isOpen_Iio _).sub_pre hL

theorem um_into {L R : X → Curve} [StandardBorelSpace X] (hL : Measurable L) (hR : Measurable R) : UM {x | Into (L x) (R x)} := by
  have h : ∀ {c : X → Curve}, Measurable c → UM {x | ∃ r ∈ Ioo (0 : ℝ) 1, (c x).run r ∈ half} := fun {c} hc =>
    UM.ex (S := {q : X × ℝ | q.2 ∈ Ioo (0 : ℝ) 1 ∧ (c q.1).run q.2 ∈ half}) ((measurable_snd measurableSet_Ioo).inter
      (Wal.meas_run (hc.comp measurable_fst) measurable_snd N1_1.isOpen_half.measurableSet))
  have e : {x | Into (L x) (R x)} = ({x | ∃ r ∈ Ioo (0 : ℝ) 1, (L x).run r ∈ half}ᶜ ∩ {x | ∃ r ∈ Ioo (0 : ℝ) 1, (R x).run r ∈ half}ᶜ)ᶜ := by
    ext x
    rw [← compl_union, compl_compl]
    exact Iff.rfl
  rw [e]
  exact ((h hL).compl.inter (h hR).compl).compl

/-! ### Conditions on all codes -/

/-- **A condition on all codes of a Borel relation.** -/
theorem um_forall {Y : Type} [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y] {E : Set (X × Y)} (hE : MeasurableSet E)
    {Q : X × Y → Prop} (hQ : MeasurableSet {q : E | Q q}) : UM {x | ∀ y, (x, y) ∈ E → Q (x, y)} := by
  have h := UM.all (hE.compl.union (hE.subtype_image hQ))
  convert h using 1
  ext x
  refine forall_congr' fun y => ⟨fun h1 => ?_, fun h1 h2 => ?_⟩
  · by_cases h2 : (x, y) ∈ E
    · exact Or.inr ⟨⟨_, h2⟩, h1 h2, rfl⟩
    · exact Or.inl h2
  · rcases h1 with h1 | ⟨⟨q, hq⟩, h3, h4⟩
    · exact absurd h2 h1
    · exact (show q = (x, y) from h4) ▸ h3

/-! ### Countable tests -/

theorem exists_tests (Z : Type) [m : MeasurableSpace Z] [StandardBorelSpace Z] :
    ∃ C : ℚ → Set Z, (∀ q, MeasurableSet (C q)) ∧ IsPiSystem (range C) ∧ m = MeasurableSpace.generateFrom (range C) := by
  obtain ⟨f, hf⟩ := MeasureTheory.exists_measurableEmbedding_real Z
  have e : range (fun q : ℚ => f ⁻¹' Iic (q : ℝ)) = preimage f '' (⋃ a : ℚ, {Iic (a : ℝ)}) := by
    ext s; simp [eq_comm]
  refine ⟨fun q => f ⁻¹' Iic (q : ℝ), fun q => hf.measurable measurableSet_Iic, ?_, ?_⟩
  · rw [e]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    obtain ⟨w, hw⟩ := hst
    exact ⟨s ∩ t, Real.isPiSystem_Iic_rat s hs t ht ⟨f w, hw⟩, rfl⟩
  · rw [e, ← MeasurableSpace.comap_generateFrom, ← Real.borel_eq_generateFrom_Iic_rat, ← BorelSpace.measurable_eq (α := ℝ),
      hf.comap_eq]

variable {Z : Type} [m : MeasurableSpace Z] [StandardBorelSpace Z]

/-- The measure of a section. -/
theorem meas_sec {F : Type} [MeasurableSpace F] (κ : Kernel X F) [IsMarkovKernel κ] {S : Set (X × F)} (hS : MeasurableSet S) :
    Measurable fun x => κ x {h | (x, h) ∈ S} := Kernel.measurable_kernel_prodMk_left hS

/-- **The equality of two measurable families of laws is a Borel condition.** -/
theorem meas_law {F : Type} [MeasurableSpace F] (κ : Kernel X F) [IsMarkovKernel κ] {A : X → F → Z} (hA : Measurable fun z : X × F => A z.1 z.2)
    {ν : X → Measure Z} (hν : Measurable ν) : MeasurableSet {x | (κ x).map (A x) = ν x} := by
  obtain ⟨C, h1, h2, h3⟩ := exists_tests Z
  have hAx : ∀ x, Measurable (A x) := fun x => hA.comp (measurable_const.prodMk measurable_id)
  have e : {x | (κ x).map (A x) = ν x} = {x | (1 : ℝ≥0∞) = ν x univ} ∩ ⋂ q, {x | κ x {h | (x, h) ∈ (fun z : X × F => A z.1 z.2) ⁻¹' C q} = ν x (C q)} := by
    ext x
    have h4 : (κ x).map (A x) univ = 1 := by rw [Measure.map_apply (hAx x) MeasurableSet.univ]; simp
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨by rw [← h, h4], fun q => by rw [← h, Measure.map_apply (hAx x) (h1 q)]; rfl⟩
    · rintro ⟨h5, h6⟩
      refine ext_of_generate_finite (range C) h3 h2 ?_ (h4.trans h5)
      rintro _ ⟨q, rfl⟩
      rw [Measure.map_apply (hAx x) (h1 q)]
      exact h6 q
  rw [e]
  exact (measurableSet_eq_fun measurable_const ((Measure.measurable_coe MeasurableSet.univ).comp hν)).inter
    (MeasurableSet.iInter fun q => measurableSet_eq_fun (meas_sec κ (hA (h1 q))) ((Measure.measurable_coe (h1 q)).comp hν))

/-- **The independence of finitely many measurable families of maps is a Borel condition.** -/
theorem meas_ind {F ι : Type} [MeasurableSpace F] [Finite ι] (κ : Kernel X F) [IsMarkovKernel κ] {A : ι → X → F → Z}
    (hA : ∀ i, Measurable fun z : X × F => A i z.1 z.2) : MeasurableSet {x | iIndepFun (fun i => A i x) (κ x)} := by
  obtain ⟨C, h1, h2, h3⟩ := exists_tests Z
  have hAx : ∀ i x, Measurable (A i x) := fun i x => (hA i).comp (measurable_const.prodMk measurable_id)
  have e : {x | iIndepFun (fun i => A i x) (κ x)} = ⋂ (T : Finset ι) (q : ι → ℚ),
      {x | κ x {h | (x, h) ∈ ⋂ i ∈ T, (fun z : X × F => A i z.1 z.2) ⁻¹' C (q i)} =
        ∏ i ∈ T, κ x {h | (x, h) ∈ (fun z : X × F => A i z.1 z.2) ⁻¹' C (q i)}} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    have hs : ∀ (T : Finset ι) (q : ι → ℚ), {h | ∀ i ∈ T, (x, h) ∈ (fun z : X × F => A i z.1 z.2) ⁻¹' C (q i)} =
        ⋂ i ∈ T, A i x ⁻¹' C (q i) := fun T q => by ext h; simp
    constructor
    · intro h T q
      rw [hs]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 h) T fun i _ => h1 (q i)
    · intro h
      refine iIndepSets.iIndep (fun i => (hAx i x).comap_le) (fun i => {s | ∃ t ∈ range C, A i x ⁻¹' t = s}) (fun i => h2.comap (A i x))
        (fun i => ?_) ((iIndepSets_iff _ _).2 fun T f hf => ?_)
      · conv_lhs => rw [h3]
        exact MeasurableSpace.comap_generateFrom
      · have h4 : ∀ i, ∃ q : ℚ, i ∈ T → f i = A i x ⁻¹' C q := fun i => by
          by_cases hi : i ∈ T
          · obtain ⟨_, ⟨q, rfl⟩, h5⟩ := hf i hi
            exact ⟨q, fun _ => h5.symm⟩
          · exact ⟨0, fun h => absurd h hi⟩
        choose q hq using h4
        have h6 := h T q
        rw [hs] at h6
        rw [iInter₂_congr hq, Finset.prod_congr rfl fun i hi => by rw [hq i hi]]
        exact h6
  rw [e]
  have : Fintype ι := Fintype.ofFinite ι
  exact MeasurableSet.iInter fun T => MeasurableSet.iInter fun q => measurableSet_eq_fun
    (meas_sec κ (Finset.measurableSet_biInter _ fun i _ => hA i (h1 _)))
    (Finset.measurable_prod _ fun i _ => meas_sec κ (hA i (h1 _)))

end IGBlueprint.Lib.N47_2FinLaw
