import IGBlueprint.Lib.N27_1RadCap
import IGBlueprint.Lib.N22_1ExitMeas
import IGBlueprint.Lib.N27_1CodedAE

/-! Node 27.3, `ownTests`: the stop "`s`, or the first exit from `V` if that is earlier".

The plain minimum `min s (a.exitTime V)` is not determined by the past, because the exit time of
a ray frozen before its exit is `sInf ∅ = 0`. The infimum of the exit set with `s` adjoined is. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1

/-- The first time of exit from `V`, truncated at `s`. -/
def cutStop (V : Window) (s : ℝ) (a : PlaneRay) : ℝ :=
  sInf (insert s {u | a.η u ∉ points V})

theorem cutStop_eq_min {V : Window} {s : ℝ} {a : PlaneRay}
    (hne : {u | a.η u ∉ points V}.Nonempty) (hb : BddBelow {u | a.η u ∉ points V}) :
    cutStop V s a = min s (a.exitTime V) :=
  csInf_insert hb hne

/-- `cutStop` is determined by the past on rays with continuous tip and bounded-below exit set. -/
theorem galm_cutStop {V : Window} {s : ℝ} {a : PlaneRay} (hc : Continuous a.η)
    (hb : BddBelow {u | a.η u ∉ points V}) : Galmarino.Galm (cutStop V s) a := by
  set S := {u | a.η u ∉ points V} with hS
  have hcl : IsClosed (insert s S) := by
    have : IsClosed S := V.isOpen.isClosed_compl.preimage hc
    exact insert_eq s S ▸ isClosed_singleton.union this
  have hbi : BddBelow (insert s S) := hb.insert s
  have hmem : cutStop V s a ∈ insert s S := hcl.csInf_mem (insert_nonempty _ _) hbi
  have hle : cutStop V s a ≤ s := csInf_le hbi (mem_insert _ _)
  have hout : ∀ u < cutStop V s a, a.η u ∈ points V := by
    intro u hu
    by_contra h
    exact hu.not_ge (csInf_le hbi (mem_insert_of_mem _ h))
  intro t
  have hη : ∀ u, (a.absolute t).η u = a.η (min t u) := fun _ => rfl
  constructor
  · intro ht
    have hlow : ∀ u ∈ insert s {u | (a.absolute t).η u ∉ points V}, cutStop V s a ≤ u := by
      intro u hu
      rcases hu with rfl | hu
      · exact hle
      · by_contra h
        push Not at h
        refine hu ?_
        rw [hη, min_eq_right (h.le.trans ht)]
        exact hout u h
    have hmem' : cutStop V s a ∈ insert s {u | (a.absolute t).η u ∉ points V} := by
      rcases hmem with h | h
      · rw [h]
        exact mem_insert _ _
      · refine mem_insert_of_mem _ ?_
        show (a.absolute t).η (cutStop V s a) ∉ points V
        rw [hη, min_eq_right ht]
        exact h
    exact le_antisymm (csInf_le ⟨cutStop V s a, hlow⟩ hmem') (le_csInf ⟨_, hmem'⟩ hlow)
  · intro ht
    have hempty : {u | (a.absolute t).η u ∉ points V} = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => hu ?_
      rw [hη]
      exact hout _ (lt_of_le_of_lt (min_le_left t u) ht)
    have h : cutStop V s (a.absolute t) = s := by
      unfold cutStop
      rw [hempty, insert_empty_eq, csInf_singleton]
    rw [h]
    exact ht.trans_le hle

theorem measurable_cutStop (V : Window) (s : ℝ) :
    Measurable fun e : N24_5.Good => cutStop V s e.1 := by
  set K : Set ℂ := (points V)ᶜ with hKd
  have hK : IsClosed K := V.isOpen.isClosed_compl
  have hNE : MeasurableSet ((Subtype.val : N24_5.Good → PlaneRay) ⁻¹'
      ⋃ n : ℕ, N29_2Seq.hits K (-n) n) := by
    rw [preimage_iUnion]
    exact MeasurableSet.iUnion fun n => N29_2Seq.measurableSet_val_hits hK _ _
  have hBB : MeasurableSet ((Subtype.val : N24_5.Good → PlaneRay) ⁻¹'
      ⋃ c : ℕ, ⋂ n : ℕ, (N29_2Seq.hits K (-(c : ℝ) - n) (-c))ᶜ) := by
    simp only [preimage_iUnion, preimage_iInter, preimage_compl]
    exact MeasurableSet.iUnion fun c => MeasurableSet.iInter fun n =>
      (N29_2Seq.measurableSet_val_hits hK _ _).compl
  classical
  have he : (fun e : N24_5.Good => cutStop V s e.1) = fun e : N24_5.Good =>
      if (e : PlaneRay) ∈ ⋃ n : ℕ, N29_2Seq.hits K (-n) n then
        (if (e : PlaneRay) ∈ ⋃ c : ℕ, ⋂ n : ℕ, (N29_2Seq.hits K (-(c : ℝ) - n) (-c))ᶜ then
          min s (e.1.exitTime V) else 0)
      else s := by
    funext e
    have hset : {u | e.1.η u ∉ points V} = {u | e.1.η u ∈ K} := rfl
    split_ifs with h1 h2
    · exact cutStop_eq_min (hset ▸ N29_2Seq.nonempty_iff.2 h1) (hset ▸ N29_2Seq.bddBelow_iff.2 h2)
    · refine Real.sInf_of_not_bddBelow fun h => h2 ?_
      exact N29_2Seq.bddBelow_iff.1 (hset ▸ h.mono (subset_insert _ _))
    · have h0 : {u | e.1.η u ∉ points V} = ∅ :=
        not_nonempty_iff_eq_empty.1 fun h => h1 (N29_2Seq.nonempty_iff.1 (hset ▸ h))
      unfold cutStop
      rw [h0, insert_empty_eq, csInf_singleton]
  rw [he]
  exact Measurable.ite hNE (Measurable.ite hBB
    (measurable_const.min (N29_2Seq.measurable_exitTime V)) measurable_const) measurable_const

/-- On the exit ray of a generated ray the exit set is nonempty and bounded below. -/
theorem exitSet_exitRay {e : PlaneRay} (hg : e.generated) {V : Window} (hV0 : 0 ∈ points V)
    (hb : Bornology.IsBounded (points V)) :
    {u | (e.exitRay V).η u ∉ points V}.Nonempty ∧
      BddBelow {u | (e.exitRay V).η u ∉ points V} := by
  have hη : ∀ u, (e.exitRay V).η u = e.η (min (e.exitTime V) u) := fun _ => rfl
  constructor
  · refine ⟨e.exitTime V, ?_⟩
    show (e.exitRay V).η (e.exitTime V) ∉ points V
    rw [hη, min_self]
    have h := (N22_1.exitRay_stopped_of_hit hV0 (ExitChainAE.continuous_eta hg) (hg 0).1
      (N22_1.generated_has_exit hg hV0 hb))
    have hne : {u | e.η u ∉ points V}.Nonempty := N22_1.generated_has_exit hg hV0 hb
    have hcl : IsClosed {u | e.η u ∉ points V} :=
      V.isOpen.isClosed_compl.preimage (ExitChainAE.continuous_eta hg)
    have hbd : BddBelow {u | e.η u ∉ points V} := by
      obtain ⟨c, hc⟩ := eventually_atBot.1 ((hg 0).1.eventually (V.isOpen.mem_nhds hV0))
      exact ⟨c, fun t ht => le_of_not_ge fun h => ht (hc t h)⟩
    exact hcl.csInf_mem hne hbd
  · obtain ⟨c, hc⟩ := eventually_atBot.1 ((hg 0).1.eventually (V.isOpen.mem_nhds hV0))
    refine ⟨c, fun t ht => le_of_not_ge fun h => ht ?_⟩
    rw [hη]
    exact hc _ ((min_le_right _ _).trans h)

/-- `cutStop` is a chain stop below the exit time, on every law of exit rays. -/
theorem chainStop_cut {P : Measure PlaneRay} {V : Window} (s : ℝ) (hV0 : 0 ∈ points V)
    (hb : Bornology.IsBounded (points V))
    (hP : ∀ᵐ a ∂P, ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧ a = e.exitRay V) :
    RadStop.ChainStop P (cutStop V s) ∧ ∀ᵐ a ∂P, cutStop V s a ≤ a.exitTime V := by
  refine ⟨RadStop.chainStop_of_galm (measurable_cutStop V s) (hP.mono ?_), hP.mono ?_⟩
  · rintro a ⟨e, hg, hX, rfl⟩
    have hc : e.exitRay V ∈ N20_0.planeCont :=
      CodedAE.cont_absolute (RadStop.good_cont (RadCap.good_of_generated hg hX)) (e.exitTime V)
    exact ⟨⟨hc.1.1, hc.1.2, hc.2⟩,
      galm_cutStop hc.1.2 (exitSet_exitRay hg hV0 hb).2⟩
  · rintro a ⟨e, hg, -, rfl⟩
    obtain ⟨h1, h2⟩ := exitSet_exitRay hg hV0 hb
    rw [cutStop_eq_min h1 h2]
    exact min_le_right _ _

end IGBlueprint.Lib.N27_3
