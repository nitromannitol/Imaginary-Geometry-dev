import IGBlueprint.Lib.N28_2HelperCoupling
import IGBlueprint.Lib.N28_2MaximalLaw
import IGBlueprint.Lib.N21_2GoodCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N20_0

/-- The countable continuous path code for the genuine maximal sample. -/
abbrev MaxPairCode (U : Window) := (ℕ → PlaneCode) × Fld U

instance (U : Window) : StandardBorelSpace (MaxPairCode U) := by
  letI : StandardBorelSpace (ℕ → PlaneCode) := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod

noncomputable def encodeMaxPair {U : Window} (x : MaxPair U) : MaxPairCode U :=
  (fun n => encodePlane (x.1 n),x.2)

noncomputable def decodeMaxPair {U : Window} (x : MaxPairCode U) : MaxPair U :=
  (fun n => decodePlane (x.1 n),x.2)

theorem measurable_encodeMaxPair (U : Window) : Measurable (encodeMaxPair (U := U)) :=
  (measurable_pi_iff.2 fun n => measurable_encodePlane.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk measurable_snd

theorem measurable_decodeMaxPair (U : Window) : Measurable (decodeMaxPair (U := U)) :=
  (measurable_pi_iff.2 fun n => measurable_decodePlane.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk measurable_snd

/-- The code decodes to the original full maximal sample on its actual
continuous carrier. -/
theorem decode_encodeMaxPair {U : Window} {x : MaxPair U} (hx : ∀ n, x.1 n ∈ planeCont) :
    decodeMaxPair (encodeMaxPair x) = x :=
  Prod.ext (funext fun n => decodePlane_encode (hx n)) rfl

/-- The actual maximal helper can be conditionally recruited given a
retained field observation, keeping the original experiment and
preserving every fixed conull test of the full reference helper. -/
theorem lift_maximal_helper_ac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {P : Measure X} [IsProbabilityMeasure P] {p : Seed} {U : Window} {m : ℂ → ℝ}
    (hp : p.good) (hU : properData U m) {H : X → Y} {G : MaxPair U → Y}
    (hH : Measurable H) (hG : Measurable G)
    (hLaw : P.map H ≪ (maximal p U m).map G) :
    ∃ Q : Measure (X × MaxPair U), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
      Q.map Prod.snd ≪ maximal p U m ∧ ∀ᵐ z ∂Q, G z.2 = H z.1 := by
  let μ := maximal p U m
  have hMax := maximal_reference_law hp hU
  letI : IsProbabilityMeasure μ := hMax.1.1
  let μ' := μ.map (encodeMaxPair (U := U))
  haveI : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_encodeMaxPair U).aemeasurable).2 inferInstance
  have hdecode : μ'.map (decodeMaxPair (U := U)) = μ := by
    dsimp only [μ']
    rw [Measure.map_map (measurable_decodeMaxPair U) (measurable_encodeMaxPair U),
      Measure.map_congr (hMax.2.2.mono fun x hx => decode_encodeMaxPair hx),Measure.map_id]
  have hG' := hG.comp (measurable_decodeMaxPair U)
  have hLaw' : P.map H ≪ μ'.map (G ∘ decodeMaxPair) := by
    rw [← Measure.map_map hG (measurable_decodeMaxPair U),hdecode]
    exact hLaw
  obtain ⟨Q',hQ',hfst,hsnd,hmatch⟩ := lift_reference_ac hH hG' hLaw'
  letI := hQ'
  let f : X × MaxPairCode U → X × MaxPair U := Prod.map id decodeMaxPair
  have hf : Measurable f := measurable_id.prodMap (measurable_decodeMaxPair U)
  let Q := Q'.map f
  refine ⟨Q,(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance,?_,?_,?_⟩
  · dsimp only [Q]
    rw [Measure.map_map measurable_fst hf]
    exact hfst
  · dsimp only [Q]
    rw [Measure.map_map measurable_snd hf]
    change Q'.map (decodeMaxPair ∘ Prod.snd) ≪ μ
    rw [← Measure.map_map (measurable_decodeMaxPair U) measurable_snd,← hdecode]
    refine Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_
    rw [Measure.map_apply (measurable_decodeMaxPair U) hS] at hzero ⊢
    exact hsnd hzero
  · dsimp only [Q]
    exact (ae_map_iff hf.aemeasurable (measurableSet_eq_fun (hG.comp measurable_snd)
      (hH.comp measurable_fst))).2 hmatch

end IGBlueprint.Lib.N28_2
