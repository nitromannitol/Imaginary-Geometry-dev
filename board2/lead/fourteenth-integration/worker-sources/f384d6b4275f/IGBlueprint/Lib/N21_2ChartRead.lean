import IGBlueprint.Lib.N21_3Chart
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import IGBlueprint.Lib.N21_3VarFix
import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N4_6FieldRandom

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

variable {Ω : Type} [MeasurableSpace Ω]

/-- A generated ray's compact hull is a measurable limit of its finite
rational trace samples. -/
theorem measurable_hull_of_generated {e : Ω→PlaneRay} (he : Measurable e)
    (hg : ∀ ω,(e ω).generated) (s : ℝ) :
    Measurable (fun ω=>hullNC (e ω) s) := by
  let H (n : ℕ) (ω : Ω) := gridNC (e ω) s n
  have hH (n : ℕ) : Measurable (H n) :=
    (continuous_finNC _).measurable.comp (Measurable.of_eval fun i=>
      ((measurable_pi_apply (tq s i)).comp (N20_0.measurable_planeη.comp he)))
  refine measurable_of_tendsto_metrizable hH (tendsto_pi_nhds.2 fun ω=>?_ )
  exact tendsto_gridNC ⟨(N20_0.continuous_of_generated (hg ω)).2,(hg ω s).1⟩ s

theorem hull_of_generated_eq {e : PlaneRay} (he : e.generated) (s : ℝ) :
    (hullNC e s:Set ℂ)=e.trace s := by
  have hη := (N20_0.continuous_of_generated he).2
  rw [coe_hullNC ⟨hη,(he s).1⟩,(isClosed_trace e s (he s).1 hη.continuousOn).closure_eq]

theorem measurable_recipChart_of_generated {e : Ω→PlaneRay} (he : Measurable e)
    (hg : ∀ ω,(e ω).generated) (s : ℝ) {w : ℂ} (hw : w∈D) :
    Measurable (fun ω=>recipChart ((e ω).inv s) w) := by
  obtain ⟨ψ,hψ,hψe⟩ := exists_measurable_chartFn s hw
  have hEq : (fun ω=>recipChart ((e ω).inv s) w)=ψ ∘ fun ω=>hullNC (e ω) s := by
    funext ω
    have hh := hull_of_generated_eq (hg ω) s
    have hmem : hullNC (e ω) s∈chartSet s := by
      refine ⟨?_,?_⟩
      · rw [hh];exact mem_insert _ _
      · rw [hh]
        exact ((hg ω s).2.2.2 s le_rfl).2.1.1
    rw [Function.comp_apply,hψe _ hmem,chartFn,hh]
    rfl
  rw [hEq]
  exact hψ.comp (measurable_hull_of_generated he hg s)

set_option maxHeartbeats 1000000 in
theorem measurable_recipChart_joint {e : Ω→PlaneRay} (he : Measurable e)
    (hg : ∀ ω,(e ω).generated) (s : ℝ) :
    Measurable (fun x : Ω × D=>recipChart ((e x.1).inv s) x.2) := by
  letI : LocallyCompactSpace D := isOpen_ball.locallyCompactSpace
  let f (ω : Ω) : C(D,ℂ) := ⟨fun w=>recipChart ((e ω).inv s) w,
    continuousOn_iff_continuous_restrict.1 (differentiableOn_recipChart ((hg ω s).2.2.2 s le_rfl).2.1.1 (zero_mem_trace _ _)).continuousOn⟩
  have hm : Measurable f := ContinuousMap.measurable_iff_eval.2 (fun w=>measurable_recipChart_of_generated he hg s w.2)
  have hEval : Measurable (fun x : C(D,ℂ) × D=>x.1 x.2) := continuous_eval.measurable
  exact hEval.comp ((hm.comp measurable_fst).prodMk measurable_snd)

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Invert a measurable family of univalent reciprocal charts jointly
on its image by the standard Borel embedding of their graphs. -/
theorem exists_measurable_recipInverse {e : Ω→PlaneRay} (he : Measurable e)
    (hg : ∀ ω,(e ω).generated) (s : ℝ) :
    ∃ G : Ω × ℂ→D,Measurable G ∧
      (∀ (ω : Ω) (w : D),G (ω,recipChart ((e ω).inv s) w)=w) ∧
      MeasurableSet {x : Ω × ℂ | x.2∈recipChart ((e x.1).inv s) '' D} := by
  let F (x : Ω × D) : Ω × ℂ := (x.1,recipChart ((e x.1).inv s) x.2)
  have hF : Measurable F := measurable_fst.prodMk (measurable_recipChart_joint he hg s)
  have hi : Function.Injective F := by
    intro x y h
    have h1 := congrArg Prod.fst h
    change x.1=y.1 at h1
    have h2 := congrArg Prod.snd h
    change recipChart ((e x.1).inv s) x.2=recipChart ((e y.1).inv s) y.2 at h2
    rw [← h1] at h2
    exact Prod.ext h1 (Subtype.ext ((injOn_recipChart ((hg x.1 s).2.2.2 s le_rfl).2.1.1 (zero_mem_trace _ _)) x.2.2 y.2.2 h2))
  haveI : StandardBorelSpace D := isOpen_ball.measurableSet.standardBorel
  haveI : Nonempty D := ⟨⟨0,mem_ball_self one_pos⟩⟩
  let b := hF.measurableEmbedding hi
  refine ⟨fun x=>(b.invFun x).2,measurable_snd.comp b.measurable_invFun ,?_ ,?_⟩
  · intro ω w
    exact congrArg Prod.snd (b.leftInverse_invFun (ω,w))
  · have hE : {x : Ω × ℂ | x.2∈recipChart ((e x.1).inv s) '' D}=range F := by
      ext x
      constructor
      · rintro ⟨w,hw,h⟩
        exact ⟨(x.1,⟨w,hw⟩),Prod.ext rfl h⟩
      · rintro ⟨y,rfl⟩
        exact ⟨y.2,y.2.2,rfl⟩
    rw [hE]
    exact b.measurableSet_range

end IGBlueprint.Lib.N21_2
