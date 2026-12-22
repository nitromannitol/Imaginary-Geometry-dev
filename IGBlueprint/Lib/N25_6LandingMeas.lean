import IGBlueprint.Lib.N25_6TailClockRead
import IGBlueprint.Lib.N17_2Moves

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0

/-- Rational live clocks suffice to read the literal landing event.
Use closed distance thresholds with reciprocal integer widths. -/
def landingEvent (U : Window) (z : ℂ) (x : Sph) : Set Ray :=
  {γ | ∀ n:ℕ,∃ i:ℕ,∀ q:ℚ,(∃ j,(q:ℝ)≤tailEndVersion (around U z) γ j)→
    tailEndVersion (around U z) γ i<(q:ℝ)→
    sdist (pt (tailPointVersion U z γ q)) x≤1/(n+1:ℝ)}

attribute [local irreducible] sdist in
set_option maxHeartbeats 1000000 in
theorem measurableSet_landingEvent (U : Window) (z : ℂ) (x : Sph) :
    MeasurableSet (landingEvent U z x) := by
  unfold landingEvent
  simp only [setOf_forall,setOf_exists]
  refine MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun i=>MeasurableSet.iInter fun q=>?_
  have hLive : MeasurableSet {γ:Ray|∃ j,(q:ℝ)≤tailEndVersion (around U z) γ j} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun j=>measurableSet_le measurable_const (measurable_tailEndVersion _ j)
  have hLate : MeasurableSet {γ:Ray|tailEndVersion (around U z) γ i<(q:ℝ)} :=
    measurableSet_lt (measurable_tailEndVersion _ i) measurable_const
  haveI := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := ⟨rfl⟩
  have hd : Measurable (fun γ:Ray=>sdist (pt (tailPointVersion U z γ q)) x) :=
    N17_2Moves.continuous_sdist.measurable.comp
      ((OnePoint.continuous_coe.measurable.comp (measurable_tailPointVersion U z measurable_const)).prodMk measurable_const)
  have he : {γ:Ray| (∃ j,(q:ℝ)≤tailEndVersion (around U z) γ j)→
      tailEndVersion (around U z) γ i<(q:ℝ)→sdist (pt (tailPointVersion U z γ q)) x≤1/(n+1:ℝ)} =
      {γ:Ray|∃ j,(q:ℝ)≤tailEndVersion (around U z) γ j}ᶜ ∪
      {γ:Ray|tailEndVersion (around U z) γ i<(q:ℝ)}ᶜ ∪
      {γ:Ray|sdist (pt (tailPointVersion U z γ q)) x≤1/(n+1:ℝ)} := by
    ext γ; simp only [mem_setOf_eq,mem_union,mem_compl_iff]; tauto
  rw [he]
  exact (hLive.compl.union hLate.compl).union (measurableSet_le hd measurable_const)

attribute [local irreducible] sdist in
set_option maxHeartbeats 1000000 in
theorem landingEvent_iff {U : Window} {z : ℂ} {x : Sph} {γ : Ray}
    (hc : ∀ n,γ n∈planeCont)
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hC : Ray.consistent (exhauster (around U z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around U z) γ n)) :
    γ∈landingEvent U z x ↔
      ∀ ε:ℝ,0<ε→∃ i,∀ t,Ray.live (around U z) γ t→
        Ray.endTime (around U z) γ i<t→sdist (pt (Ray.atPoint U z γ t)) x<ε := by
  unfold landingEvent
  rw [mem_setOf_eq,tailEndVersion_eq hc]
  constructor
  · intro h ε hε
    obtain ⟨n,hn⟩:=exists_nat_one_div_lt hε
    obtain ⟨i,hi⟩:=h n
    refine ⟨i,fun t ht hit=>?_⟩
    obtain ⟨j,hj⟩:=ht
    have ht' : t<Ray.endTime (around U z) γ (j+1):=
      hj.trans_lt (adjacent_strict_record hEx hC hAd j).1
    let S := Ioo (Ray.endTime (around U z) γ i) (Ray.endTime (around U z) γ (j+1))
    have htS : t∈S:=⟨hit,ht'⟩
    have hCont := (continuousOn_live_cursor hEx hC hAd).mono
      (show S⊆{u | Ray.live (around U z) γ u} from fun u hu=>⟨j+1,hu.2.le⟩)
    have hdist : ContinuousOn (fun u=>sdist (pt (Ray.atPoint U z γ u)) x) S :=
      by
        have h2 : ContinuousOn (fun u=>((pt (Ray.atPoint U z γ u) : Sph),x)) S :=
          (OnePoint.continuous_coe.comp_continuousOn hCont).prodMk continuousOn_const
        exact N17_2Moves.continuous_sdist.comp_continuousOn h2
    have hclosed : IsClosed (Iic (1/(n+1:ℝ))) := isClosed_Iic
    have hdense : t∈closure (S∩range (fun q:ℚ=>(q:ℝ))) :=
      (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo) htS
    haveI : NeBot (𝓝[S∩range (fun q:ℚ=>(q:ℝ))] t) := mem_closure_iff_nhdsWithin_neBot.1 hdense
    have hsub : S∩range (fun q:ℚ=>(q:ℝ))⊆
        {u | sdist (pt (Ray.atPoint U z γ u)) x≤1/(n+1:ℝ)} := by
      rintro u ⟨hu,⟨q,rfl⟩⟩
      have hl : Ray.live (around U z) γ q:=⟨j+1,hu.2.le⟩
      simpa [tailPointVersion_eq hc hl] using hi q hl hu.1
    have hMem : sdist (pt (Ray.atPoint U z γ t)) x∈Iic (1/(n+1:ℝ)) := by
      have hcont := hdist.continuousAt (isOpen_Ioo.mem_nhds htS)
      exact hclosed.mem_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u hu=>hsub hu)
    exact lt_of_le_of_lt hMem hn
  · intro h n
    obtain ⟨i,hi⟩:=h (1/(n+1:ℝ)) (by positivity)
    refine ⟨i,fun q hq hLate=>?_⟩
    rw [tailPointVersion_eq hc hq]
    exact (hi q hq hLate).le

end IGBlueprint.Lib.N25_6
