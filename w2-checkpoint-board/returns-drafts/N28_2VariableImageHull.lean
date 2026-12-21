import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N20_0RecordMeas

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3 N20_0
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The image of a continuous compact physical prefix is jointly
Borel in a varying chart and the source exit record. On the
relevant fibers the local chart agrees on that prefix with the
topological extension used for the actual marked chart transport. -/
theorem exists_variable_image_hull {X : Type*} [MeasurableSpace X]
    (F : X×ℂ→ℂ) (hF : Measurable F) :
    ∃ H : X×(PlaneRay×ℝ)→NonemptyCompacts ℂ,Measurable H ∧
      ∀ x e s,e∈planeCont → GoodRay e →
        ∀ W : ℂ≃ₜℂ,W 0=0 → EqOn (fun z=>F (x,z)) W (e.trace s) →
          H (x,e,s)=(hullNC e s).map W W.continuous := by
  let Z := X×(PlaneRay×ℝ)
  let G (n : ℕ) (y : Z) := finNC fun i : Fin (n+1)=>
    F (y.1,(planeContinuous y.2.1).η (tq y.2.2 i))
  have hG (n : ℕ) : Measurable (G n) := by
    apply (continuous_finNC _).measurable.comp
    apply Measurable.of_eval
    intro i
    have hT : Measurable (fun y : Z=>tq y.2.2 i) := measurable_const.min measurable_snd.snd
    exact hF.comp (measurable_fst.prodMk ((measurable_planeEval
      (measurable_planeContinuous.comp measurable_snd.fst)
      (fun y : Z=>planeContinuous_cont y.2.1) hT).2.2))
  let E : Set Z := {y|∃ K,Tendsto (fun n=>G n y) atTop (𝓝 K)}
  have hE : MeasurableSet E := measurableSet_exists_tendsto hG
  let d := finNC (m:=0) Fin.elim0
  let H (y : Z) := if h : y∈E then h.choose else d
  have hLim (y : Z) : Tendsto (fun n=>if y∈E then G n y else d) atTop (𝓝 (H y)) := by
    by_cases h : y∈E
    · simpa [H,h] using h.choose_spec
    · simpa [H,h] using (tendsto_const_nhds (x:=d) : Tendsto (fun _ : ℕ=>d) atTop (𝓝 d))
  refine ⟨H,measurable_of_tendsto_metrizable (fun n=>Measurable.ite hE (hG n) measurable_const)
    (tendsto_pi_nhds.2 hLim),?_⟩
  intro x e s hc hg W hW hFW
  have hGrid (n : ℕ) : G n (x,e,s)=(gridNC e s n).map W W.continuous := by
    apply NonemptyCompacts.ext
    rw [show G n (x,e,s)=finNC (fun i : Fin (n+1)=>F (x,e.η (tq s i))) by
      simp [G,planeContinuous,hc],coe_finNC,NonemptyCompacts.coe_map,gridNC,coe_finNC,
      image_insert,hW]
    congr 1
    rw [←range_comp]
    exact congrArg range (funext fun i=>hFW (Or.inr ⟨tq s i,tq_le s i,rfl⟩))
  have hMap : Tendsto (fun n=>G n (x,e,s)) atTop (𝓝 ((hullNC e s).map W W.continuous)) := by
    simp only [hGrid]
    exact (W.continuous.nonemptyCompacts_map.tendsto _).comp (tendsto_gridNC hg s)
  exact tendsto_nhds_unique (by simpa [show (x,e,s)∈E from ⟨_,hMap⟩] using hLim (x,e,s)) hMap

end IGBlueprint.Lib.N28_2
