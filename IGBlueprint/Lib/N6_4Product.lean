import Mathlib.Probability.ProductMeasure

/-! Node 6.4: changing one coordinate law of an infinite product to an
absolutely continuous law gives an absolutely continuous product law. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N6_4

variable {ι X : Type*} [MeasurableSpace X]

theorem measurable_updateMap (i₀ : ι) :
    Measurable (fun p : X × (ι → X) => Function.update p.2 i₀ p.1) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = i₀
  · subst h
    simpa using measurable_fst
  · have e : (fun p : X × (ι → X) => Function.update p.2 i₀ p.1 i) = fun p => p.2 i :=
      funext fun p => Function.update_of_ne h _ _
    rw [e]
    exact (measurable_pi_apply i).comp measurable_snd

theorem infinitePi_congr {μ μ' : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (μ' i)] (h : ∀ i, μ i = μ' i) :
    Measure.infinitePi μ = Measure.infinitePi μ' := by
  have e : μ = μ' := funext h
  subst e
  rfl

/-- A product law whose coordinate laws agree off `i₀` is the law of the
product with an independent coordinate inserted at `i₀`. -/
theorem infinitePi_eq_map_update (μ μ' : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (μ' i)] (i₀ : ι) (hoff : ∀ i, i ≠ i₀ → μ' i = μ i) :
    Measure.infinitePi μ' =
      ((μ' i₀).prod (Measure.infinitePi μ)).map (fun p => Function.update p.2 i₀ p.1) := by
  symm
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hF := measurable_updateMap (X := X) i₀
  have hpre : (fun p : X × (ι → X) => Function.update p.2 i₀ p.1) ⁻¹' (Set.pi ↑s t) =
      (if i₀ ∈ s then t i₀ else univ) ×ˢ Set.pi ↑(s.erase i₀) t := by
    ext ⟨x, Y⟩
    simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · split_ifs with h0
        · simpa using h i₀ h0
        · trivial
      · simpa [Function.update_of_ne hi.1] using h i hi.2
    · rintro ⟨h0, h1⟩ i hi
      by_cases hii : i = i₀
      · subst hii
        simpa [hi] using h0
      · simpa [Function.update_of_ne hii] using h1 i ⟨hii, hi⟩
  rw [Measure.map_apply hF (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i)]
  by_cases h0 : i₀ ∈ s
  · rw [if_pos h0, ← Finset.mul_prod_erase s _ h0]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hoff i (Finset.ne_of_mem_erase hi)]
  · rw [if_neg h0, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hoff i (fun e => h0 (e ▸ hi))]

/-- **One absolutely continuous coordinate.** -/
theorem infinitePi_ac_of_eq_off (μ μ' : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (μ' i)] (i₀ : ι) (hoff : ∀ i, i ≠ i₀ → μ' i = μ i)
    (h : μ' i₀ ≪ μ i₀) : Measure.infinitePi μ' ≪ Measure.infinitePi μ := by
  have hF := measurable_updateMap (X := X) i₀
  rw [infinitePi_eq_map_update μ μ' i₀ hoff]
  calc ((μ' i₀).prod (Measure.infinitePi μ)).map (fun p => Function.update p.2 i₀ p.1)
      ≪ ((μ i₀).prod (Measure.infinitePi μ)).map (fun p => Function.update p.2 i₀ p.1) :=
        (h.prod Measure.AbsolutelyContinuous.rfl).map hF
    _ = Measure.infinitePi μ := (infinitePi_eq_map_update μ μ i₀ fun _ _ => rfl).symm

/-- A family of laws with the law at `i₀` replaced. -/
def modLaw (L : ι → Measure X) (i₀ : ι) (ν : Measure X) (i : ι) : Measure X :=
  if i = i₀ then ν else L i

theorem modLaw_self (L : ι → Measure X) (i₀ : ι) (ν : Measure X) : modLaw L i₀ ν i₀ = ν :=
  if_pos rfl

theorem modLaw_ne (L : ι → Measure X) {i₀ i : ι} (ν : Measure X) (h : i ≠ i₀) :
    modLaw L i₀ ν i = L i :=
  if_neg h

instance modLaw_isProb (L : ι → Measure X) [∀ i, IsProbabilityMeasure (L i)] (i₀ : ι)
    (ν : Measure X) [IsProbabilityMeasure ν] (i : ι) : IsProbabilityMeasure (modLaw L i₀ ν i) := by
  unfold modLaw
  split_ifs <;> infer_instance

theorem infinitePi_modLaw_ac (L : ι → Measure X) [∀ i, IsProbabilityMeasure (L i)] (i₀ : ι)
    {ν : Measure X} [IsProbabilityMeasure ν] (h : ν ≪ L i₀) :
    Measure.infinitePi (modLaw L i₀ ν) ≪ Measure.infinitePi L :=
  infinitePi_ac_of_eq_off L (modLaw L i₀ ν) i₀ (fun _ hi => modLaw_ne L ν hi)
    (by rw [modLaw_self]; exact h)

end IGBlueprint.Lib.N6_4
