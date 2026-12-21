import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Chart
import Mathlib.Topology.Maps.Proper.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A helper's complete prefix through a directed copy of the given
compact subarc is confined to the fixed closed physical buffer.
The two clocks are chosen on the actual helper traversal. -/
def directedSuccess (K : Set Sph) (c d : Curve) :=
  ∃ u v : unitInterval,u≤v ∧ d.part u v=c ∧ (d.part 0 v).trace⊆K

/-- The exact directed equality and prefix confinement test is Borel.
Use the helper's Borel canonical continuous representative and the
closed projection in the two compact clock coordinates. No rational
approximation of an exact merger clock is required. -/
theorem measurableSet_directedSuccess {K : Set Sph} (hK : IsClosed K) :
    MeasurableSet {y : Curve×Curve | directedSuccess K y.1 y.2} := by
  let X := Curve×RawCurve
  let T := unitInterval×unitInterval
  let S : Set (X×T) := {y | y.2.1≤y.2.2 ∧
    Curve.ofRaw (CurveMeas.partOf y.1.2 y.2.1 y.2.2)=y.1.1 ∧
    (Curve.ofRaw (CurveMeas.partOf y.1.2 0 y.2.2)).trace⊆K}
  have hc₁ : Continuous (fun y : X×T=>Curve.ofRaw (CurveMeas.partOf y.1.2 y.2.1 y.2.2)) :=
    CurveBorel.continuous_ofRaw.comp (CurveMeas.continuous_partOf.comp
      (continuous_fst.snd.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd))))
  have hc₂ : Continuous (fun y : X×T=>Curve.ofRaw (CurveMeas.partOf y.1.2 0 y.2.2)) :=
    CurveBorel.continuous_ofRaw.comp (CurveMeas.continuous_partOf.comp
      (continuous_fst.snd.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd.snd))))
  have hS : IsClosed S := (isClosed_le continuous_snd.fst continuous_snd.snd).inter
    ((isClosed_eq hc₁ continuous_fst.fst).inter ((N17_2Chart.isClosed_traceIn hK).preimage hc₂))
  have hProj : IsClosed ((Prod.fst : X×T→X) '' S) := isClosedMap_fst_of_compactSpace _ hS
  have hMeas : Measurable (fun y : Curve×Curve=>(y.1,y.2.rep)) :=
    measurable_fst.prodMk (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have he : {y : Curve×Curve | directedSuccess K y.1 y.2}=
      (fun y : Curve×Curve=>(y.1,y.2.rep)) ⁻¹' (Prod.fst '' S) := by
    ext y
    constructor
    · rintro ⟨u,v,huv,heq,hsub⟩
      exact ⟨((y.1,y.2.rep),(u,v)),⟨huv,by rwa [←CurveMeas.part_eq_partOf],by rwa [←CurveMeas.part_eq_partOf]⟩,rfl⟩
    · rintro ⟨⟨⟨c,f⟩,u,v⟩,h,heq⟩
      have hc : c=y.1 := congrArg Prod.fst heq
      have hf : f=y.2.rep := congrArg Prod.snd heq
      subst c
      subst f
      exact ⟨u,v,h.1,by rwa [CurveMeas.part_eq_partOf],by rwa [CurveMeas.part_eq_partOf]⟩
  rw [he]
  exact hMeas hProj.measurableSet

end IGBlueprint.Lib.N28_2
