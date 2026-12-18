import InteractingSLE.WangWu.ReverseContactGerm

/-! Ordinary scalar conditional readings and their equality on a
measurable event transfer to a different realization of the same
joint law. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N30_2CondExpTransport

/-- Conditional equality on a target event transfers between two
measurable realizations of the same finite joint law. -/
theorem condExp_agrees_of_map_eq {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {mX : MeasurableSpace X} {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'} [IsFiniteMeasure P']
    {T : Ω → X} {T' : Ω' → X} (hT : Measurable T) (hT' : Measurable T')
    (hmap : P'.map T' = P.map T) {J : MeasurableSpace X} (hJ : J ≤ mX)
    {g a : X → ℝ} (hg : Measurable[mX] g) (ha : Measurable[mX] a) (hi : Integrable (g ∘ T) P)
    {C : Set X} (hC : MeasurableSet[mX] C)
    (h : ∀ᵐ ω ∂P, T ω ∈ C → condExp (J.comap T) P (g ∘ T) ω = a (T ω)) :
    ∀ᵐ ω ∂P', T' ω ∈ C → condExp (J.comap T') P' (g ∘ T') ω = a (T' ω) := by
  letI := mX
  let ν := P.map T
  have hν : Integrable g ν := (integrable_map_measure (μ := P) (f := T) (g := g) hg.aestronglyMeasurable hT.aemeasurable).2 hi
  have h1 := InteractingSLE.WangWu.condExp_comap_comp hT (rfl : P.map T = ν) hJ hν
  have h2 := InteractingSLE.WangWu.condExp_comap_comp hT' (show P'.map T' = ν from hmap) hJ hν
  have hνm : Measurable[mX] (condExp J ν g) := (stronglyMeasurable_condExp.mono hJ).measurable
  have hs : MeasurableSet[mX] {x : X | x ∈ C → condExp J ν g x = a x} := by
    have he : {x : X | x ∈ C → condExp J ν g x = a x} = Cᶜ ∪ {x | condExp J ν g x = a x} := by
      ext x
      simp [imp_iff_not_or]
    rw [he]
    exact hC.compl.union (measurableSet_eq_fun hνm ha)
  have hνeq : ∀ᵐ x ∂ν, x ∈ C → condExp J ν g x = a x := by
    apply (ae_map_iff hT.aemeasurable hs).2
    filter_upwards [h,h1] with ω hω hcω hmem
    exact hcω.symm.trans (hω hmem)
  have hνeq' : ∀ᵐ x ∂P'.map T', x ∈ C → condExp J ν g x = a x := by rwa [hmap]
  have h' := (ae_map_iff hT'.aemeasurable hs).1 hνeq'
  filter_upwards [h',h2] with ω hω hcω hmem
  exact hcω.trans (hω hmem)

/-- Conditional noise zero on an event measurable in a smaller
observation passes through the tower to that smaller observation. -/
theorem condExp_zero_on_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {G J : MeasurableSpace Ω} (hG : G ≤ mΩ) (hJG : J ≤ G) {Y : Ω → ℝ} (hY : Integrable Y P)
    {s : Set Ω} (hs : MeasurableSet[J] s) (hzero : condExp G P Y =ᵐ[P.restrict s] 0) :
    condExp J P Y =ᵐ[P.restrict s] 0 := by
  letI := mΩ
  have hJ := hJG.trans hG
  have h0 : condExp G (P.restrict s) Y =ᵐ[P.restrict s] 0 :=
    (condExp_restrict_ae_eq_restrict hG (hJG s hs) hY).trans hzero
  have h1 := condExp_condExp_of_le (μ := P.restrict s) hJG hG (f := Y)
  have h2 : condExp J (P.restrict s) (condExp G (P.restrict s) Y) =ᵐ[P.restrict s] 0 := by
    refine (condExp_congr_ae (m := J) h0).trans ?_
    rw [condExp_zero]
  exact (condExp_restrict_ae_eq_restrict hJ hs hY).symm.trans (h1.symm.trans h2)

end IGBlueprint.Lib.N30_2CondExpTransport
