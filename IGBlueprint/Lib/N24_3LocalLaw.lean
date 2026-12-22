import IGBlueprint.S22Data
import IGBlueprint.S22Data
import IGBlueprint.S22Data
import IGBlueprint.S24Data
import IGBlueprint.Lib.N24_3Kernel
import IGBlueprint.Lib.N24_3Proper
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.PlaneTurn

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The actual finite exit path lies in the closed compact source
window, including the physical seed and its first exit point. -/
theorem exit_path_compact_trace {p : Seed} {U B : Window} {m : ℂ → ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m B J)
    (hB : exitWindow B U) :
    ∀ᵐ x ∂J,(x.1.exitPath B).trace⊆pt '' closure (points B) := by
  filter_upwards [hJ.2.1,N22_1.exit_continuous hJ] with x hx hcont
  let t := x.1.exitTime B
  have hreg := N22_1.prefixRegular_of_cont hcont hx.2.1.1.1
  have hη (s : ℝ) (hs : s≤t) : x.1.η s∈closure (points B) := by
    rcases hs.lt_or_eq with hlt|rfl
    · exact subset_closure (hx.1.2.1 s hlt)
    · have ht : Tendsto x.1.η (𝓝[<] t) (𝓝 (x.1.η t)) :=
        hcont.1.2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun u hu=>hx.1.2.1 u hu)
  have hpre : Continuous (N22_1.prefixFun x.1 t) := N22_1.continuous_prefixFun hreg t
  change (x.1.prefixTo t).trace⊆_
  have he : x.1.prefixTo t=Curve.ofFun (N22_1.prefixFun x.1 t) := rfl
  rw [he,N4_1.trace_ofFun_closed hpre.continuousOn]
  rintro _ ⟨u,hu,rfl⟩
  by_cases h : u≤0
  · simp only [N22_1.prefixFun,h,if_true]
    exact mem_image_of_mem _ (subset_closure hB.1)
  · simp only [N22_1.prefixFun,h,if_false]
    refine mem_image_of_mem _ (hη _ ?_)
    have hu1 : u≤1 := hu.2
    have hlog := Real.log_nonpos (le_of_lt (lt_of_not_ge h)) hu1
    linarith

/-- Mapping the actual stopped path through the interior chart is an
a.e. measurable observation, because only the finite compact part of
the chart containing the actual trace is used. -/
theorem aemeasurable_image_exitPath {c : InteriorChart} (hc : c.good)
    {p : Seed} {B : Window} {m : ℂ → ℝ} {J : Measure (ExitPair c.U)}
    (hJ : ExitPrescription p m B J) (hB : exitWindow B c.U) :
    AEMeasurable (fun x : ExitPair c.U=>(x.1.exitPath B).map (atInfinity c.f)) J := by
  let K := pt '' closure (points B)
  have hK : IsCompact K := hB.2.2.1.image OnePoint.continuous_coe
  have hcont : ContinuousOn (atInfinity c.f) K := by
    apply (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2
    change ContinuousOn (pt ∘ c.f) (closure (points B))
    exact OnePoint.continuous_coe.comp_continuousOn
      ((chart_bijections hc).1.1.continuousOn.mono hB.2.2.2)
  have hm := aemeasurable_actual_exitPath hJ
  have htrace : ∀ᵐ y ∂J.map (fun x : ExitPair c.U=>x.1.exitPath B),y.trace⊆K := by
    exact (ae_map_iff hm (N17_2Chart.isClosed_traceIn hK.isClosed).measurableSet).2
      (exit_path_compact_trace hJ hB)
  exact (N17_2Chart.aemeasurable_map hK hcont htrace).comp_aemeasurable hm

/-- The entire quotient conditional-law clause follows from the actual
absolute marked-law correspondence, using the same conditional kernel
for the two observations, even before field determination. -/
theorem localKernel_of_pair {c : InteriorChart} (hc : c.good) {k : ℝ}
    (hr : 0<period k) {m : ℂ → ℝ} {B O : Window}
    (hB : exitWindow B c.U) (hO : exitWindow O c.U)
    (hJ : ExitPrescription (Seed.flow k 0 0) m B (exitJoint (Seed.flow k 0 0) m B c.U))
    (hL : ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image B)
      (exitJoint (Seed.flow k 0 0) (c.imageMean k m) (c.image B) c.V))
    (hp : c.pair k m B) : c.localKernel k m B O := by
  let p := Seed.flow k 0 0
  let J := exitJoint p m B c.U
  let L := exitJoint p (c.imageMean k m) (c.image B) c.V
  let F : ExitPair c.U → ModField (c.image O) (period k) := fun x=>
    (reduceField (period k) (restrictField O x.2)).inChart (c.image O) c.g (fun z=> -chi k*c.a z)
  let F' : ExitPair c.V → ModField (c.image O) (period k) := fun x=>reduceField (period k) (restrictField (c.image O) x.2)
  let G : ExitPair c.U → Curve := fun x=>(x.1.exitPath B).map (atInfinity c.f)
  let G' : ExitPair c.V → Curve := fun x=>x.1.exitPath (c.image B)
  haveI : IsProbabilityMeasure J := hJ.1.1
  haveI : IsProbabilityMeasure L := hL.1.1
  have hOU : O≤c.U := subset_closure.trans hO.2.2.2
  have hOn : (points O).Nonempty := ⟨0,hO.1⟩
  have hF : Measurable F := by
    have he : F=fun x=>reduceField (period k) (restrictField (c.image O) (c.write k x.2)) :=
      funext fun x=>quotient_chart_restrict hc hOU hOn hr k x.2
    rw [he]
    exact (measurable_target_observation hc hOU k (period k)).comp measurable_snd
  have hF' : Measurable F' :=
    (show Measurable (reduceField (U:=c.image O) (period k)) from fun _ h=>h).comp
      ((N2_3R.measurable_restrictField (image_points hc hOU).2.2).comp measurable_snd)
  have hG : AEMeasurable G J := aemeasurable_image_exitPath hc hJ hB
  have hG' : AEMeasurable G' L := aemeasurable_actual_exitPath hL
  obtain ⟨P,hP,hEq,_,_⟩ := hp
  have he : ∀ᵐ x∂P,F x.1=F' x.2 ∧ G x.1=G' x.2 := by
    filter_upwards [hEq] with x hx
    refine ⟨?_,hx.2.symm⟩
    change (reduceField (period k) (restrictField O x.1.2)).inChart (c.image O) c.g
      (fun z=> -chi k*c.a z)=reduceField (period k) (restrictField (c.image O) x.2.2)
    rw [quotient_chart_restrict hc hOU hOn hr k,hx.1]
  exact common_given_of_coupling hP hF.aemeasurable hF'.aemeasurable hG hG' he

end IGBlueprint.Lib.N24_3
