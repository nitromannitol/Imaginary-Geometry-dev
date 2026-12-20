import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N5_3

/-- A second independent subdivision of each independent component yields
independent readings of all final subcomponents. -/
theorem independent_nested_readings {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    {J : ι → Type} [∀ i, Countable (J i)]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    {Y : ∀ i, J i → Type} [∀ i j, MeasurableSpace (Y i j)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ∀ i, Ω → X i} (hV : ∀ i, Measurable (V i))
    {Q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (Q i)]
    (hprod : P.map (fun H i => V i H) = Measure.infinitePi Q)
    {R : ∀ i j, X i → Y i j} (hR : ∀ i j, Measurable (R i j))
    (hInd : ∀ i, iIndepFun (R i) (Q i)) :
    iIndepFun (fun (p : Sigma J) H => R p.1 p.2 (V p.1 H)) P ∧
      ∀ i j, P.map (fun H => R i j (V i H)) = (Q i).map (R i j) := by
  have hVlaw (i : ι) : P.map (V i) = Q i := by
    have he := congrArg (fun μ : Measure (∀ i, X i) => μ.map (fun x => x i)) hprod
    rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.2 hV),Measure.infinitePi_map_eval] at he
    exact he
  have hI : iIndepFun V P := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map hV).2 ?_
    rw [hprod]
    congr 1
    exact funext fun i => (hVlaw i).symm
  have hI' : iIndepFun (fun i H j => R i j (V i H)) P :=
    hI.comp (fun i x j => R i j x) (fun i => measurable_pi_iff.2 (hR i))
  have hJ (i : ι) : iIndepFun (fun j H => R i j (V i H)) P := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => (hR i j).comp (hV i))).2
    change P.map ((fun x j => R i j x) ∘ V i) = _
    rw [←Measure.map_map (measurable_pi_iff.2 (hR i)) (hV i),hVlaw,
      (hInd i).map_fun_eq_infinitePi_map (hR i)]
    congr 1
    funext j
    rw [←Measure.map_map (hR i j) (hV i),hVlaw]
  refine ⟨iIndepFun_uncurry (fun i j => (hR i j).comp (hV i)) hI' hJ,?_⟩
  intro i j
  change P.map (R i j ∘ V i) = _
  rw [←Measure.map_map (hR i j) (hV i),hVlaw]

end IGBlueprint.Lib.N5_3
