import IGBlueprint.Lib.N21_1ParamWordAt

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad exists_dyad_btwn)

/-- Reindex the exact total weight of a contact group by the fixed
parameter labels. -/
theorem param_atGap_sum {N : ℕ} (u : ParamWord N) (c : RadialCode) (t : ℝ≥0) (e : ℝ) :
    ((decodeRadial c).atCut (paramWord N u) t).atGap e=∑ i : Fin N,if paramGap i (u,c) t=e then (u.2 i).2.1 else 0 := by
  rw [cut_atGap_sum,← Equiv.sum_comp (paramLabel u)]
  simp only [Function.comp_apply,paramGap_eq,paramLabel_ρ]

/-- The contact score retains all included and excluded labels. -/
def paramContactScore {N : ℕ} (S : Finset (Fin N)) (e d : ℝ) (p : ParamWord N × RadialCode) (t : ℝ≥0) : ℝ :=
  ∑ i : Fin N,if i∈S then |paramGap i p t-e| else max 0 (d-|paramGap i p t-e|)

theorem paramContactScore_eq {N : ℕ} (u : ParamWord N) (c : RadialCode) (S : Finset (Fin N)) (e d : ℝ) (t : ℝ≥0) :
    contactScore (paramWord N u) (S.map (paramLabel u).toEmbedding) e d c t=paramContactScore S e d (u,c) t := by
  unfold contactScore paramContactScore
  rw [← Equiv.sum_comp (paramLabel u)]
  simp only [Function.comp_apply,paramGap_eq,Finset.mem_map_equiv,Equiv.symm_apply_apply]

theorem measurable_paramContactScore {N : ℕ} (S : Finset (Fin N)) (e d : ℝ) (t : ℝ≥0) :
    Measurable (fun p : ParamWord N × RadialCode => paramContactScore S e d p t) := by
  have hg (i : Fin N) : Measurable fun p : ParamWord N × RadialCode => paramGap i p t := (measurable_paramGap i).comp (measurable_id.prodMk measurable_const)
  unfold paramContactScore
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hi : i∈S
  · simp only [hi,if_true]
    exact ((hg i).sub_const e).abs
  · simp only [hi,if_false]
    exact measurable_const.max (measurable_const.sub ((hg i).sub_const e).abs)

theorem continuous_paramContactScore {N : ℕ} (S : Finset (Fin N)) (e d : ℝ) (p : ParamWord N × RadialCode) :
    Continuous (paramContactScore S e d p) := by
  obtain ⟨u,c⟩ := p
  have he : paramContactScore S e d (u,c)=contactScore (paramWord N u) (S.map (paramLabel u).toEmbedding) e d c :=
    funext fun t => (paramContactScore_eq u c S e d t).symm
  rw [he]
  exact continuous_contactScore _ _ _ _ _

theorem paramContactScore_nonneg {N : ℕ} (S : Finset (Fin N)) (e d : ℝ) (p : ParamWord N × RadialCode) (t : ℝ≥0) :
    0≤paramContactScore S e d p t := by
  unfold paramContactScore
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- The finite parameter-space test for a contact at a specified time. -/
theorem measurable_paramKilled_at {N : ℕ} {T : ParamWord N × RadialCode → ℝ≥0} (hT : Measurable T) :
    Measurable fun p => ((decodeRadial p.2).atCut (paramWord N p.1) (T p)).killed := by
  have hg (i : Fin N) := (measurable_paramGap i).comp (measurable_id.prodMk hT)
  have hρ (i : Fin N) : Measurable fun p : ParamWord N × RadialCode => (p.1.2 i).2.1 :=
    ((measurable_pi_apply i).comp measurable_fst.snd).snd.fst
  have hsum (e : ℝ) : Measurable (fun p : ParamWord N × RadialCode => ((decodeRadial p.2).atCut (paramWord N p.1) (T p)).atGap e) := by
    simp_rw [param_atGap_sum]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite (measurableSet_eq_fun (hg i) measurable_const) (hρ i) measurable_const
  exact (measurableSet_setOfPred.1 (measurableSet_le (hsum 0) measurable_const)).or
    (measurableSet_setOfPred.1 (measurableSet_le (hsum (2*π)) measurable_const))

/-- For arbitrary signed weights, existence of an exact contact before
the lifetime is jointly Borel in the word and the entire continuous code. -/
theorem measurable_paramEarlyAtGap {N : ℕ} (e : ℝ) :
    Measurable (fun p : ParamWord N × RadialCode => ∃ t : ℝ≥0,(t:ℝ≥0∞)<p.2.2.2 ∧
      ((decodeRadial p.2).atCut (paramWord N p.1) t).atGap e ≤ -2) := by
  let Q (p : ParamWord N × RadialCode) := ∃ j k : ℕ,(dyad j k:ℝ≥0∞)<p.2.2.2 ∧
    ∃ S : Finset (Fin N),(∑ i∈S,(p.1.2 i).2.1) ≤ -2 ∧
      ∃ n : ℕ,∃ t ≤ dyad j k,paramContactScore S e (1/((n:ℝ)+1)) p t=0
  have he (p : ParamWord N × RadialCode) : (∃ t : ℝ≥0,(t:ℝ≥0∞)<p.2.2.2 ∧
      ((decodeRadial p.2).atCut (paramWord N p.1) t).atGap e ≤ -2) ↔ Q p := by
    let a := paramWord N p.1
    let r := decodeRadial p.2
    let E := paramLabel p.1
    constructor
    · rintro ⟨t,ht,hkill⟩
      obtain ⟨j,k,htd,hd⟩ := exists_dyad_btwn ht
      obtain ⟨G,hG,hiff⟩ := (cut_atGap_le_iff a r t e).1 hkill
      let S := G.map E.symm.toEmbedding
      have hmap : S.map E.toEmbedding=G := by ext i; simp [S,E]
      have hsum : (∑ i∈S,(p.1.2 i).2.1)=∑ i∈G,a.ρ i := by
        calc (∑ i∈S,(p.1.2 i).2.1) = ∑ i∈S,a.ρ (E i) := Finset.sum_congr rfl fun i _ => (paramLabel_ρ p.1 i).symm
          _ = ∑ i∈S.map E.toEmbedding,a.ρ i := by
            symm
            exact Finset.sum_map S E.toEmbedding a.ρ
          _ = ∑ i∈G,a.ρ i := congrArg (fun Z => ∑ i∈Z,a.ρ i) hmap
      obtain ⟨n,hn⟩ := contact_margin a G r t e (fun i hi h => hi ((hiff i).2 h))
      refine ⟨j,k,hd,S,hsum ▸ hG,n,t,htd.le,?_⟩
      rw [← paramContactScore_eq,hmap]
      exact (contactScore_zero_iff _ _ _ _ _ _).2 ⟨fun i hi => (hiff i).1 hi,hn⟩
    · rintro ⟨j,k,hd,S,hS,n,t,ht,hzero⟩
      let G := S.map E.toEmbedding
      have hsum : (∑ i∈G,a.ρ i)=∑ i∈S,(p.1.2 i).2.1 := by
        unfold G
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ => paramLabel_ρ p.1 i
      rw [← paramContactScore_eq] at hzero
      obtain ⟨h1,h2⟩ := (contactScore_zero_iff _ _ _ _ _ _).1 hzero
      refine ⟨t,(ENNReal.coe_le_coe.2 ht).trans_lt hd,(cut_atGap_le_iff a r t e).2 ⟨G,hsum ▸ hS,fun i => ⟨h1 i,?_⟩⟩⟩
      intro hi
      by_contra hn
      have hh := h2 i hn
      rw [hi,sub_self,abs_zero] at hh
      exact (not_le_of_gt (by positivity : 0 < 1/((n:ℝ)+1))) hh
  have hm : Measurable Q := by
    unfold Q
    apply Measurable.exists;intro j
    apply Measurable.exists;intro k
    refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const measurable_snd.snd.snd)).and ?_
    apply Measurable.exists;intro S
    have hρ (i : Fin N) : Measurable fun p : ParamWord N × RadialCode => (p.1.2 i).2.1 :=
      ((measurable_pi_apply i).comp measurable_fst.snd).snd.fst
    refine (measurableSet_setOfPred.1 (measurableSet_le (Finset.measurable_sum _ fun i _ => hρ i) measurable_const)).and ?_
    apply Measurable.exists;intro n
    exact measurableSet_setOfPred.1 (measurableSet_exists_zero_on
      (measurable_paramContactScore S e _) (continuous_paramContactScore S e _) (paramContactScore_nonneg S e _) (dyad j k))
  rw [funext fun p => propext (he p)]
  exact hm

end IGBlueprint.Lib.N21_1Pair
