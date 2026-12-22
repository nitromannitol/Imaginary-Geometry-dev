import IGBlueprint.Lib.N24_3JointChartRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- Borel inverse of every member of a jointly Borel disk-chart
family on the members that are continuous and injective. -/
theorem exists_pointwise_disk_inverse {Ω : Type} [MeasurableSpace Ω]
    {F : Ω× ℂ→ℂ} (hF : Measurable F) :
    ∃ I : Ω× ℂ→ℂ,Measurable I ∧
      ∀ ω,ContinuousOn (fun z=>F (ω,z)) D→ InjOn (fun z=>F (ω,z)) D→
        ∀ z∈D,I (ω,F (ω,z))=z := by
  let K (n : ℕ) := closedBall (0:ℂ) (1-1/((n:ℝ)+2))
  have hK (n : ℕ) : K n⊆D := closedBall_subset_ball (by
    have h : (0:ℝ)<1/((n:ℝ)+2) := by positivity
    linarith)
  have hKn (n : ℕ) : (K n).Nonempty := ⟨0,mem_closedBall_self (by
    have h : (1:ℝ)/((n:ℝ)+2)≤1 := (div_le_one (by positivity)).2 (by have := (Nat.cast_nonneg n : (0:ℝ)≤ n); linarith)
    linarith)⟩
  have hCover (z : ℂ) (hz : z∈D) : ∃ n,z∈K n := by
    have hh : 0<1-‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hh
    refine ⟨n,mem_closedBall_zero_iff.2 ?_⟩
    have hn' : (1:ℝ)/((n:ℝ)+2)≤1/((n:ℝ)+1) := by
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  choose A hA I hI hIe using fun n=>pointwise_compact_inverse hF (isCompact_closedBall 0 _)
    (hKn n)
  let U := ⋃ n,A n
  classical
  have hex (p : Ω× ℂ) : ∃ n,n=0∧p∉U∨p∈A n := by
    by_cases hp : p∈U
    · obtain ⟨n,hn⟩ := mem_iUnion.1 hp
      exact ⟨n,Or.inr hn⟩
    · exact ⟨0,Or.inl ⟨rfl,hp⟩⟩
  let Pick (p : Ω× ℂ) := Nat.find (hex p)
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  have hPick : Measurable Pick :=
    measurable_find hex (fun n=>((MeasurableSet.const (n=0)).inter hU.compl).union (hA n))
  let J (p : Ω× ℂ) := I (Pick p) p
  have hJ : Measurable J := (measurable_from_prod_countable_right (f:=fun q : ℕ×(Ω× ℂ)=>I q.1 q.2) hI).comp (hPick.prodMk measurable_id)
  refine ⟨J,hJ,?_⟩
  intro ω hc hi z hz
  have hn (n : ℕ) := hIe n ω (hc.mono (hK n)) (hi.mono (hK n))
  obtain ⟨n,hzK⟩ := hCover z hz
  have hmem : (ω,F (ω,z))∈U := mem_iUnion.2 ⟨n,((hn n).1 _).2 ⟨z,hzK,rfl⟩⟩
  have hP : (ω,F (ω,z))∈A (Pick (ω,F (ω,z))) := by
    exact (Nat.find_spec (show ∃ n,n=0∧(ω,F (ω,z))∉U∨(ω,F (ω,z))∈A n from
      ⟨n,Or.inr (((hn n).1 _).2 ⟨z,hzK,rfl⟩)⟩)).resolve_left (fun h=>h.2 hmem)
  obtain ⟨w,hw,he⟩ := ((hn (Pick (ω,F (ω,z)))).1 _).1 hP
  have hwz : w=z := hi (hK _ hw) hz he
  subst w
  exact (hn (Pick (ω,F (ω,z)))).2 _ hw

end IGBlueprint.Lib.N24_3
