import IGBlueprint.Lib.N4_6RandomMap

/-! A pointwise measurable candidate chart on a fixed compact set can be
coded by a Borel continuous map whenever it is indeed continuous. The code
can take a default continuous value on the remaining parameters. -/

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory Function
open scoped Classical

namespace IGBlueprint.Lib.N4_6ChartCode

/-- A measurable selection of a continuous-map version on every continuous
fiber, without a separate measurability hypothesis on the set of continuous
fibers. Countably many dense evaluations determine the continuous map. -/
theorem exists_continuous_code {Ω X Y : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {F : Ω → X → Y} (hF : ∀ z, Measurable fun ω => F ω z) :
    ∃ G : Ω → C(X,Y), Measurable G ∧ ∀ ω, Continuous (F ω) → ∀ z, G ω z = F ω z := by
  let q := TopologicalSpace.denseSeq X
  let E (f : C(X,Y)) (n : ℕ) := f (q n)
  have hE : Measurable E := measurable_pi_iff.2 fun n => ContinuousMap.measurable_eval (q n)
  have hi : Injective E := by
    intro f g he
    apply ContinuousMap.ext
    intro x
    have hd : DenseRange q := TopologicalSpace.denseRange_denseSeq X
    have hsub : range q ⊆ {z | f z = g z} := by
      rintro _ ⟨n,rfl⟩
      exact congrFun he n
    exact (closure_minimal hsub (isClosed_eq f.continuous g.continuous)) (hd x)
  let e := hE.measurableEmbedding hi
  letI : Nonempty C(X,Y) := ⟨ContinuousMap.const X (Classical.choice inferInstance)⟩
  let G (ω : Ω) := e.invFun (fun n => F ω (q n))
  have hG : Measurable G := e.measurable_invFun.comp (measurable_pi_iff.2 fun n => hF (q n))
  refine ⟨G,hG,?_⟩
  intro ω hω z
  let f : C(X,Y) := ⟨F ω,hω⟩
  have he : G ω = f := e.leftInverse_invFun f
  exact congrArg (fun g : C(X,Y) => g z) he

end IGBlueprint.Lib.N4_6ChartCode
