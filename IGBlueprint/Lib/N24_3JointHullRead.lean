import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N20_0RecordMeas

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N20_0 N23_1
attribute [local instance] N21_3.ncSigma N21_3.ncBorel
open scoped Classical

/-- Joint capacity and planar hull read at the supplied real time. The
finite grid approximation is jointly Borel, including at random times;
invalid samples receive a fixed compact set. -/
def jointHullRead (x : PlaneRay×ℝ) : NonemptyCompacts ℂ :=
  if x.1∈planeCont ∧ GoodCond x.1 then hullNC x.1 x.2 else finNC (m:=0) Fin.elim0

theorem measurable_jointHullRead : Measurable jointHullRead := by
  let A : Set (PlaneRay×ℝ) := {x|x.1∈planeCont∧GoodCond x.1}
  have hA : MeasurableSet A := (measurableSet_planeCont.preimage measurable_fst).inter
    (measurableSet_goodCond measurable_fst)
  let H (n : ℕ) (x : PlaneRay×ℝ) := if x∈A then gridNC (planeContinuous x.1) x.2 n
    else finNC (m:=0) Fin.elim0
  have hHm (n : ℕ) : Measurable (H n) := by
    apply Measurable.ite hA _ measurable_const
    apply (continuous_finNC _).measurable.comp
    apply Measurable.of_eval
    intro i
    have ht : Measurable (fun x : PlaneRay×ℝ=>tq x.2 i) := measurable_const.min measurable_snd
    exact (measurable_planeEval (measurable_planeContinuous.comp measurable_fst)
      (fun x=>planeContinuous_cont x.1) ht).2.2
  refine measurable_of_tendsto_metrizable hHm (tendsto_pi_nhds.2 fun x=>?_)
  by_cases hx : x∈A
  · have h := tendsto_gridNC (goodRay_of_goodCond hx.2) x.2
    simpa [H,A,hx,jointHullRead,planeContinuous,hx.1,hx.2] using h
  · have hx' : ¬(x.1∈planeCont∧GoodCond x.1) := hx
    simp only [H,jointHullRead,if_neg hx,if_neg hx']
    exact tendsto_const_nhds

theorem jointHullRead_eq {e : PlaneRay} (hc : e∈planeCont) (hg : GoodCond e) (s : ℝ) :
    jointHullRead (e,s)=hullNC e s := by simp [jointHullRead,hc,hg]

/-- The capacity of an image hull is a joint Borel function of the
actual retained ray and the real source capacity. -/
theorem exists_joint_image_capacity (W : ℂ≃ₜℂ) :
    ∃ θ : PlaneRay×ℝ→ℝ,Measurable θ ∧
      ∀ e s,e∈planeCont→GoodCond e→(hullNC e s).map W W.continuous∈ExteriorHull→
        θ (e,s)=hullCapacity ((hullNC e s).map W W.continuous) := by
  obtain ⟨f,hfm,hfe⟩ := exists_measurable_hullCapacity
  let K (x : PlaneRay×ℝ) := (jointHullRead x).map W W.continuous
  have hKm : Measurable K := (W.continuous.nonemptyCompacts_map).measurable.comp measurable_jointHullRead
  refine ⟨f∘K,hfm.comp hKm,fun e s hc hg hEx=>?_⟩
  change f ((jointHullRead (e,s)).map W W.continuous)=_
  rw [jointHullRead_eq hc hg]
  exact hfe hEx

end IGBlueprint.Lib.N24_3
