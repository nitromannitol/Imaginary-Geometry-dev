import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.GiryMonad

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N5_3

variable {ι X : Type} {Y : ι → Type} [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)]

private def boxes : Set (Set (∀ i, Y i)) :=
  {A | ∃ s : Finset ι, ∃ t : ∀ i, Set (Y i), (∀ i, MeasurableSet (t i)) ∧ A = Set.pi s t}

private theorem boxes_measurable {A : Set (∀ i, Y i)} (hA : A ∈ boxes) : MeasurableSet A := by
  obtain ⟨s,t,ht,rfl⟩ := hA
  exact MeasurableSet.pi s.countable_toSet (fun i _ => ht i)

private theorem boxes_pi : IsPiSystem (boxes : Set (Set (∀ i, Y i))) := by
  classical
  rintro A ⟨s,t,ht,rfl⟩ B ⟨r,u,hu,rfl⟩ _
  let f (i : ι) : Set (Y i) := (if i ∈ s then t i else univ) ∩ (if i ∈ r then u i else univ)
  refine ⟨s ∪ r,f,fun i => (by unfold f; split_ifs <;> simp_all),?_⟩
  ext x
  simp only [mem_inter_iff,mem_pi,Finset.coe_union,mem_union,f]
  constructor
  · intro h i hi
    constructor
    · split_ifs with hs
      · exact h.1 i hs
      · trivial
    · split_ifs with hr
      · exact h.2 i hr
      · trivial
  · intro h
    exact ⟨fun i hi => by simpa only [if_pos (show i ∈ s from hi)] using (h i (Or.inl hi)).1,
      fun i hi => by simpa only [if_pos (show i ∈ r from hi)] using (h i (Or.inr hi)).2⟩

private theorem boxes_generate : MeasurableSpace.generateFrom (boxes : Set (Set (∀ i, Y i))) =
    MeasurableSpace.pi := by
  classical
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun A hA => boxes_measurable hA
  · show (⨆ i, MeasurableSpace.comap (fun x : ∀ i, Y i => x i) inferInstance) ≤ _
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro A hA
    change MeasurableSet[MeasurableSpace.generateFrom boxes] ((fun x : ∀ i, Y i => x i) ⁻¹' A)
    refine MeasurableSpace.measurableSet_generateFrom ?_
    let t : ∀ j, Set (Y j) := Function.update (fun _ => univ) i A
    refine ⟨{i},t,fun j => ?_,?_⟩
    · by_cases h : j = i
      · subst j; simpa [t] using hA
      · simp [t,Function.update_of_ne h]
    · ext x
      simp [t]

/-- A countable or uncountable independent family of measurable probability
kernels yields a measurable product kernel on the product sigma algebra. -/
theorem measurable_infinite_kernel (κ : ∀ i, Kernel X (Y i)) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun x => Measure.infinitePi (fun i => κ i x)) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  refine MeasurableSpace.induction_on_inter boxes_generate.symm boxes_pi
    (by simp) (fun A hA => ?_) (fun A hA ih => ?_) (fun f hf hm ih => ?_) A hA
  · obtain ⟨s,t,ht,rfl⟩ := hA
    simp_rw [Measure.infinitePi_pi _ (fun i _ => ht i)]
    exact s.measurable_prod fun i _ => (κ i).measurable_coe (ht i)
  · simp_rw [measure_compl hA (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub ih
  · simp_rw [measure_iUnion hf hm]
    exact Measurable.ennreal_tsum ih

section Independent
variable {A B : ι → Type} [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]

/-- The product of the individual probability kernels, each reading only its
own observation. -/
def coordinateKernel (κ : ∀ i, Kernel (A i) (B i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (∀ i, A i) (∀ i, B i) :=
  ⟨fun x => Measure.infinitePi (fun i => κ i (x i)),
    measurable_infinite_kernel (fun i => (κ i).comap (fun x : ∀ i, A i => x i) (measurable_pi_apply i))⟩

instance coordinateKernel_markov (κ : ∀ i, Kernel (A i) (B i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (coordinateKernel κ) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩

/-- Conditioning independent coordinate pairs leaves the component conditional
laws independent, with each kernel reading its own coordinate only. -/
theorem compProd_coordinateKernel (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (κ : ∀ i, Kernel (A i) (B i)) [∀ i, IsMarkovKernel (κ i)] :
    ((Measure.infinitePi μ) ⊗ₘ coordinateKernel κ).map
      (fun z : (∀ i, A i) × (∀ i, B i) => fun i => (z.1 i,z.2 i)) =
      Measure.infinitePi (fun i => μ i ⊗ₘ κ i) := by
  classical
  let E := fun z : (∀ i, A i) × (∀ i, B i) => fun i => (z.1 i,z.2 i)
  have hm : Measurable E := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  apply Measure.eq_infinitePi
  intro s t ht
  have hs : MeasurableSet (Set.pi (↑s : Set ι) t) := MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs)]
  have he (x : ∀ i,A i) : Prod.mk x ⁻¹' (E ⁻¹' Set.pi (↑s : Set ι) t) =
      Set.pi (↑s : Set ι) (fun i => Prod.mk (x i) ⁻¹' t i) := by
    ext y
    rfl
  simp_rw [he]
  have hpre (x : ∀ i, A i) (i : ι) (_ : i ∈ s) : MeasurableSet (Prod.mk (x i) ⁻¹' t i) :=
    measurable_prodMk_left (ht i)
  change (∫⁻ x, Measure.infinitePi (fun i => κ i (x i)) (Set.pi (↑s : Set ι) (fun i => Prod.mk (x i) ⁻¹' t i))
    ∂Measure.infinitePi μ) = _
  simp_rw [Measure.infinitePi_pi _ (hpre _)]
  let g (i : ι) (x : A i) := κ i x (Prod.mk x ⁻¹' t i)
  have hg (i : ι) : Measurable (g i) := Kernel.measurable_kernel_prodMk_left (κ := κ i) (ht i)
  have hi : iIndepFun (fun i (x : ∀ j, A j) => g i (x i)) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi hg
  change (∫⁻ x, ∏ i ∈ s, g i (x i) ∂Measure.infinitePi μ) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hi (fun i => (hg i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.compProd_apply (ht i),←lintegral_map (hg i) (measurable_pi_apply i),
    Measure.infinitePi_map_eval]

end Independent

end IGBlueprint.Lib.N5_3
