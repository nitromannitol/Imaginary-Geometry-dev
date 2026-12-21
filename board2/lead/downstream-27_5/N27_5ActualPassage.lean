import IGBlueprint.Lib.N27_5LiveHistory
import IGBlueprint.Lib.N27_5ExpTurnLocal
import IGBlueprint.Lib.N27_5Sheet

/-! Passage.fromRay has the prescribed real directed marks on every
sufficiently short interval of its actual live path. The proof applies
also to a proper source with finite terminal capacity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5ActualPassage
open N27_5SampleLiveLog N27_5LiveHistory N27_5ExpTurnLocal N29_1

/-- Projecting the original simple logarithmic lift gives a local arc
with the exact frozen partial secants and the specified deck. -/
theorem localArc_of_liveLog {U : Window} {z : ℂ} {γ : Ray}
    (hL : LiveLogGood (around U z) γ) (p : Seed) (θ : ℝ) (j : ℤ)
    {s : ℝ} (hs : Ray.live (around U z) γ s) :
    (Passage.fromRay U z γ p θ j).localArc s := by
  let I := {t | Ray.live (around U z) γ t}
  let f := Ray.logPath (around U z) γ
  let v := deck j∘f
  let A := Passage.fromRay U z γ p θ j
  have hfc : ContinuousOn f I := hL.2.2.1
  have hfi : InjOn f I := hL.2.2.2.1
  have hI : IsOpen I := hL.2.1
  have hd : Continuous (deck j) := by unfold deck;fun_prop
  have hvc : ContinuousOn v I := hd.comp_continuousOn hfc
  have hvi : InjOn v I := by
    intro a ha b hb he
    change deck j (f a)=deck j (f b) at he
    rw [deck,deck] at he
    exact hfi ha hb (add_right_cancel he)
  have hsec : liftedSecants I v (logSecants I v) := by
    rw [logSecants_deck]
    refine ⟨hL.2.2.2.2.2.1.1,fun q hq=>?_⟩
    have he : v q.2-v q.1=f q.2-f q.1 := by unfold v deck;ring
    rw [he]
    exact hL.2.2.2.2.2.1.2 q hq
  obtain ⟨r,hr,hTurn,hArg,_,_⟩ := exists_expTurn_room (v s)
  have hvN : {t | v t∈ball (v s) r}∈𝓝 s :=
    ((hvc s hs).continuousAt (hI.mem_nhds hs)) (ball_mem_nhds _ hr)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.1 ((hI.mem_nhds hs).inter hvN)
  let J := Icc (s-δ/2) (s+δ/2)
  have hJ (t : ℝ) (ht : t∈J) : t∈I ∧ v t∈ball (v s) r := by
    apply hδsub
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hSub : J⊆I := fun t ht=>(hJ t ht).1
  have hJc : ContinuousOn v J := hvc.mono hSub
  have hSecSub : secantDomain J⊆secantDomain I :=
    fun q hq=>⟨hSub hq.1,hSub hq.2.1,hq.2.2⟩
  have hTurnC : ContinuousOn (fun q : ℝ×ℝ=>expTurn (v q.1) (v q.2)) (secantDomain J) :=
    hTurn.comp ((hJc.comp continuous_fst.continuousOn (fun q hq=>hq.1)).prodMk
      (hJc.comp continuous_snd.continuousOn (fun q hq=>hq.2.1)))
      (fun q hq=>⟨(hJ q.1 hq.1).2,(hJ q.2 hq.2.1).2⟩)
  refine ⟨δ/2,half_pos hδ,hSub,?_,?_,?_,?_⟩
  · exact (Complex.continuous_exp.comp_continuousOn hJc).add continuousOn_const
  · intro a ha b hb he
    change Complex.exp (v a)+z=Complex.exp (v b)+z at he
    have hEq := add_right_cancel he
    by_contra hab
    have hne := hvi.ne (hSub ha) (hSub hb) hab
    have h := (hArg _ (hJ a ha).2 _ (hJ b hb).2).1
    rw [N4_2.dd,if_neg hne,hEq,sub_self,zero_div] at h
    exact h rfl
  · exact (hsec.1.mono hSecSub).add hTurnC
  · intro q hq
    have hne := hvi.ne (hSub hq.1) (hSub hq.2.1) hq.2.2.ne
    have ha := N4_5X.argOf_mul (hsec.2 q (hSecSub hq)) (hArg _ (hJ q.1 hq.1).2 _ (hJ q.2 hq.2.1).2)
    change ArgOf (logSecants I v q.1 q.2+expTurn (v q.1) (v q.2))
      (Complex.exp (v q.2)+z-(Complex.exp (v q.1)+z))
    have hEq : (v q.2-v q.1)*N4_2.dd Complex.exp (v q.1) (v q.2)=
        Complex.exp (v q.2)+z-(Complex.exp (v q.1)+z) := by
      rw [N4_2.dd,if_neg hne]
      field_simp [sub_ne_zero.2 hne,sub_ne_zero.2 hne.symm] <;> ring
    rwa [hEq] at ha

/-- The marked sheet match persists on a neighborhood of the original
sampled visit, and the physical local arc is its true projected path. -/
theorem sheet_mark_near_live {U O : Window} {l : Sheet} {γ : Ray}
    (hL : LiveLogGood (around U l.z) γ) (hl : l.«over» O) (p : Seed) (θ : ℝ) (j : ℤ)
    {s : ℝ} (hs : Ray.live (around U l.z) γ s)
    (hpos : (Passage.fromRay U l.z γ p θ j).pos s∈points O)
    (hm : l.marked U γ s j) :
    ∀ᶠ t in 𝓝 s,Ray.live (around U l.z) γ t ∧
      (Passage.fromRay U l.z γ p θ j).pos t∈points O ∧ l.marked U γ t j := by
  let I := {t | Ray.live (around U l.z) γ t}
  let f := Ray.logPath (around U l.z) γ
  let ξ := (Passage.fromRay U l.z γ p θ j).pos
  have hI : I∈𝓝 s := hL.2.1.mem_nhds hs
  have hfc : ContinuousAt f s := (hL.2.2.1 s hs).continuousAt hI
  have hξ : ContinuousAt ξ s := by
    have hd : Continuous (deck j) := by unfold deck;fun_prop
    exact (Complex.continuous_exp.continuousAt.comp (hd.continuousAt.comp hfc)).add continuousAt_const
  have hE : ∀ᶠ t in 𝓝 s,Complex.exp (f t)=ξ t-l.z := by
    filter_upwards [hI] with t ht
    change Complex.exp (f t)=Complex.exp (deck j (f t))+l.z-l.z
    rw [exp_deck,add_sub_cancel_right]
  have hm' : l.log (ξ s)=deck j (f s) := by
    change l.log ((Passage.fromRay U l.z γ p θ j).pos s)=_
    rw [pos_eq_atPoint hL p θ j hs]
    exact hm
  have hN := N27_5Sheet.sheet_mark_near hl hξ hfc hpos hm' hE
  filter_upwards [hI,hξ (O.isOpen.mem_nhds hpos),hN] with t ht hp hm
  refine ⟨ht,hp,?_⟩
  unfold Sheet.marked
  rw [←pos_eq_atPoint hL p θ j ht]
  exact hm

end IGBlueprint.Lib.N27_5ActualPassage

#print axioms IGBlueprint.Lib.N27_5ActualPassage.localArc_of_liveLog
#print axioms IGBlueprint.Lib.N27_5ActualPassage.sheet_mark_near_live
