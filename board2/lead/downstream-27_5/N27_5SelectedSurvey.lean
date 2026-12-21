import IGBlueprint.Lib.N27_5SelectedGeometry
import IGBlueprint.Lib.N27_5SurveyFiber

/-! The actual selected rational cuts have compact exit levels and
are literally one of the fixed two-label surveys. The common chart
component lies in that survey's physical conditional field domain. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5SelectedSurvey
open N27_5SelectedGeometry N27_5SurveyFiber N27_5ClippedSchedule
open N27_5LiveHistory N27_5SampleLiveLog N27_5UnionMean
open N27_5RationalSquares

/-- At an actual live clock the physical finite front equals the
whole earlier history of the ordinary passage. -/
theorem front_eq_earlier {W : Window} {z : ℂ} {γ : Ray} (k θ : ℝ)
    (hL : LiveLogGood (around W z) γ) (hH : LiveHistoryGood (around W z) γ)
    {q : ℝ} (hq : Ray.live (around W z) γ q) :
    (Ray.front W z γ q).finiteTrace=(Passage.ray W z γ k θ).earlier q := by
  obtain ⟨hc,h0,_⟩ := hH q hq
  rw [Ray.front,prefix_trace hc h0]
  exact (earlier_eq_marked_trace hL hH (.flow k 0 0) θ 0 hq).symm

/-- The actual outside of a two-label cut survey removes exactly the
two complete closed histories at the requested clocks. -/
theorem outside_eq_two_histories {W : Window} (k : ℝ)
    (z : Fin 2→ℂ) (γ : Fin 2→Ray) (θ : Fin 2→ℝ) (q : Fin 2→ℝ) (N : Fin 2→ℕ)
    (hL : ∀ i,LiveLogGood (around W (z i)) (γ i))
    (hH : ∀ i,LiveHistoryGood (around W (z i)) (γ i))
    (hCut : ∀ i,q i≤Ray.endTime (around W (z i)) (γ i) (N i)) :
    points (Schedule.outside W z γ (schedule W z γ q N)) =
      points W \\ ((Passage.ray W (z 0) (γ 0) k (θ 0)).earlier (q 0) ∪
        (Passage.ray W (z 1) (γ 1) k (θ 1)).earlier (q 1)) := by
  let K (i : Fin 2) := (Passage.ray W (z i) (γ i) k (θ i)).earlier (q i)
  have hSeen (i : Fin 2) : (schedule W z γ q N i).seen W z γ=K i := by
    change (Ray.front W (z i) (γ i) (clipTime W z γ q N i)).finiteTrace=K i
    rw [clipTime,min_eq_left (hCut i)]
    exact front_eq_earlier k (θ i) (hL i) (hH i) ⟨N i,hCut i⟩
  have hUnion : (⋃ i,(schedule W z γ q N i).seen W z γ) = K 0 ∪ K 1 := by
    simp only [hSeen]
    ext x
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h0|h1)
      · exact ⟨0,h0⟩
      · exact ⟨1,h1⟩
  have hClosed : IsClosed (K 0∪K 1) := isClosed_closure.union isClosed_closure
  change interior (points W \\ (points W ∩ closure (⋃ i,(schedule W z γ q N i).seen W z γ))) =
    points W \\ (K 0∪K 1)
  rw [hUnion,hClosed.closure_eq]
  have hSet : points W \\ (points W ∩ (K 0∪K 1))=points W \\ (K 0∪K 1) := by
    ext x
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  rw [hSet,(W.isOpen.sdiff hClosed).interior_eq]

/-- Both cuts precede a later fresh visit to their own compact exit
levels. Their absolute rational marks are therefore actual successful
cut requests, with a genuine strict remaining lifetime. -/
theorem exists_survey_index {W : Window} (k : ℝ) (z : ℕ→ℂ) (γ : ℕ→Ray) (θ : ℕ→ℝ)
    {a b : Passage} {J L : Set ℕ} {r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b (fun i=>Passage.ray W (z i) (γ i) k (θ i)) k r R s t v V c ρ J L) :
    ∃ j : PairIndex,j.labels.val 0=g.i ∧ j.labels.val 1=g.j ∧
      j.clocks 0=g.cutA.q ∧ j.clocks 1=g.cutB.q ∧
      ∀ i,(j.clocks i:ℝ)<Ray.endTime (around W (z (j.labels.val i))) (γ (j.labels.val i)) (j.levels i) := by
  obtain ⟨NA,hNA⟩ := (show Ray.live (around W (z g.i)) (γ g.i) g.cutA.stop from
    g.cutA.fresh.2.1 ⟨g.cutA.fresh.1.le,le_rfl⟩)
  obtain ⟨NB,hNB⟩ := (show Ray.live (around W (z g.j)) (γ g.j) g.cutB.stop from
    g.cutB.fresh.2.1 ⟨g.cutB.fresh.1.le,le_rfl⟩)
  let l : Fin 2→ℕ := ![g.i,g.j]
  have hl : Function.Injective l := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [l,g.different]
  refine ⟨⟨⟨l,hl⟩,![g.cutA.q,g.cutB.q],![NA,NB]⟩,rfl,rfl,rfl,rfl,?_⟩
  intro i
  fin_cases i
  · exact g.cutA.fresh.1.trans_le hNA
  · exact g.cutB.fresh.1.trans_le hNB

/-- The exact selected common component is inside the original
physical survivor of the fixed survey index. No history other than
the two selected rational prefixes has been removed by that survey. -/
theorem exists_eligible_survey {W : Window} (k : ℝ) (z : ℕ→ℂ) (γ : ℕ→Ray) (θ : ℕ→ℝ)
    (hL : ∀ i,LiveLogGood (around W (z i)) (γ i))
    (hH : ∀ i,LiveHistoryGood (around W (z i)) (γ i))
    {a b : Passage} {J L : Set ℕ} {r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (g : Selected a b (fun i=>Passage.ray W (z i) (γ i) k (θ i)) k r R s t v V c ρ J L)
    (hRoom : ball c ρ⊆points W) :
    ∃ j : PairIndex,j.labels.val 0=g.i ∧ j.labels.val 1=g.j ∧
      j.clocks 0=g.cutA.q ∧ j.clocks 1=g.cutB.q ∧
      (∀ i,(j.clocks i:ℝ)<Ray.endTime (around W (z (j.labels.val i))) (γ (j.labels.val i)) (j.levels i)) ∧
      g.domain⊆points (Schedule.outside W (z∘j.labels.val) (γ∘j.labels.val)
        (schedule W (z∘j.labels.val) (γ∘j.labels.val) (fun i=>(j.clocks i:ℝ)) j.levels)) := by
  obtain ⟨j,hj0,hj1,hq0,hq1,hCut⟩ := exists_survey_index k z γ θ g
  refine ⟨j,hj0,hj1,hq0,hq1,hCut,?_⟩
  rw [outside_eq_two_histories k (z∘j.labels.val) (γ∘j.labels.val) (θ∘j.labels.val)
    (fun i=>(j.clocks i:ℝ)) j.levels (fun i=>hL (j.labels.val i))
    (fun i=>hH (j.labels.val i)) (fun i=>(hCut i).le)]
  simp only [Function.comp_apply,hj0,hj1,hq0,hq1]
  intro w hw
  rw [g.domain_eq] at hw
  have hW := connectedComponentIn_subset _ _ hw
  refine ⟨hRoom hW.1,?_⟩
  rintro (hA|hB)
  · apply hW.2
    exact Or.inl (Or.inr (g.rangeP.symm ▸ mem_image_of_mem pt hA))
  · apply hW.2
    exact Or.inr (g.rangeQ.symm ▸ mem_image_of_mem pt hB)

end IGBlueprint.Lib.N27_5SelectedSurvey

#print axioms IGBlueprint.Lib.N27_5SelectedSurvey.front_eq_earlier
#print axioms IGBlueprint.Lib.N27_5SelectedSurvey.outside_eq_two_histories
#print axioms IGBlueprint.Lib.N27_5SelectedSurvey.exists_survey_index
#print axioms IGBlueprint.Lib.N27_5SelectedSurvey.exists_eligible_survey
