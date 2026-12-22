import IGBlueprint.Lib.N25_6FiberEquiv
import IGBlueprint.Lib.N25_6Tested

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint

/-- Fiber equivalence is an assertion about the full conditional law,
so it transfers every observation of that fiber simultaneously. This
avoids selecting exceptional sets separately for individual charts or
nests, including charts chosen after the observed history. -/
theorem all_tested_of_equiv_fibers {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    {μ ν : Measure (X×Y)} {K L : Kernel X Y} [IsMarkovKernel K] [IsMarkovKernel L]
    [SigmaFinite (μ.map Prod.fst)] [SigmaFinite (ν.map Prod.fst)]
    (hK : Given μ Prod.fst Prod.snd K) (hL : Given ν Prod.fst Prod.snd L)
    (hEq : Equivalent μ ν) (k : ℝ)
    (R : X → Opening → Nest → Prop)
    (F : (x : X) → Opening → (N : Nest) → Y→Curve×Fld N.middle.inside)
    (hM : ∀ᵐ x∂ν.map Prod.fst,∀ o N,R x o N → AEMeasurable (F x o N) (L x))
    (hRef : ∀ᵐ x∂ν.map Prod.fst,∀ o N,R x o N → o.tested N k ((L x).map (F x o N))) :
    ∀ᵐ x∂μ.map Prod.fst,∀ o N,R x o N → o.tested N k ((K x).map (F x o N)) := by
  filter_upwards [kernel_equiv_of_joint hK hL hEq,
    (hEq.1.map measurable_fst).ae_le hM,
    (hEq.1.map measurable_fst).ae_le hRef] with x hx hm hRef
  intro o N hR
  have hmeas := hm o N hR
  have hmapK : (K x).map (F x o N)=(K x).map (hmeas.mk (F x o N)) :=
    Measure.map_congr (hx.1.ae_le hmeas.ae_eq_mk)
  have hmapL : (L x).map (F x o N)=(L x).map (hmeas.mk (F x o N)) :=
    Measure.map_congr hmeas.ae_eq_mk
  apply tested_equiv (hRef o N hR)
  rw [hmapK,hmapL]
  exact ⟨hx.1.map hmeas.measurable_mk,hx.2.map hmeas.measurable_mk⟩

end IGBlueprint.Lib.N25_6
