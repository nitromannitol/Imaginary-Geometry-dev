import IGBlueprint.Lib.N21_1Life
import IGBlueprint.DiskWindow
import IGBlueprint.Lib.N21_1PairCutWord
import IGBlueprint.Lib.N21_1PairInitial
import IGBlueprint.Lib.N21_1PairGlobalRadial

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_1Pair

/-- The weights swallowed at one side of a cut are exactly a prefix
or suffix consisting of entire original coincident groups. The
nonincreasing gap distance preserves each initial coincidence. -/
theorem legal_word_never_killed {q μ : ℝ} {a : CircleWord} (ha : a.legal)
    {R : Radial} {B : Angle} (hR : R.solves q μ a B) {t : ℝ≥0}
    (ht : (t:ℝ≥0∞)≤R.life) (hB : B 0=0) : ¬(R.atCut a t).killed := by
  let v:=fun i:a.Idx=>R.gap a i t
  have hvo : Monotone v := fun i j hij=>by
    simpa only [cutLabel_gap] using (hR.2 t ht).1.1 (show cutLabel R a t i≤ cutLabel R a t j from hij)
  have hv (i:a.Idx) : v i∈Icc 0 fullTurn := by
    simpa only [cutLabel_gap,fullTurn] using (hR.2 t ht).1.2 (cutLabel R a t i)
  have hcoin (i j:a.Idx) (h:a.gap i=a.gap j) : v i=v j := by
    have h' := radial_gap_distance_nonincreasing hR i j (show 0≤t from zero_le) ht
    rw [radial_gap_zero hR hB,radial_gap_zero hR hB,h,sub_self,abs_zero] at h'
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h')
  have hsum (c:ℝ) : (R.atCut a t).atGap c=∑ i:a.Idx,if v i=c then a.ρ i else 0 := by
    unfold CircleWord.atGap
    symm
    refine Fintype.sum_equiv (cutLabel R a t) _ _ ?_
    intro i
    rw [cutLabel_gap,cutLabel_ρ]
  have hz : -2<(R.atCut a t).atGap 0 := by
    rw [hsum]
    let S : Finset a.Idx:=Finset.univ.filter (fun i=>v i=0)
    by_cases hS:S.Nonempty
    · let j:=S.max' hS
      have hj : v j=0:=(Finset.mem_filter.1 (Finset.max'_mem S hS)).2
      have he (i:a.Idx) : v i=0 ↔ a.gap i≤a.gap j := by
        constructor
        · intro hi
          exact ha.1.1 (Finset.le_max' S i (Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩))
        · intro hi
          rcases lt_trichotomy i j with hij|hij|hji
          · exact le_antisymm (hj ▸ hvo hij.le) (hv i).1
          · rwa [hij]
          · rw [hcoin i j (le_antisymm hi (ha.1.1 hji.le)),hj]
      simp_rw [he]
      exact (ha.2 _ (ha.1.2 j)).1
    · have hnone (i:a.Idx):v i≠0:=fun h=>hS ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩⟩
      simp [hnone]
  have hf : -2<(R.atCut a t).atGap fullTurn := by
    rw [hsum]
    let S : Finset a.Idx:=Finset.univ.filter (fun i=>v i=fullTurn)
    by_cases hS:S.Nonempty
    · let j:=S.min' hS
      have hj : v j=fullTurn:=(Finset.mem_filter.1 (Finset.min'_mem S hS)).2
      have he (i:a.Idx) : v i=fullTurn ↔ a.gap j≤a.gap i := by
        constructor
        · intro hi
          exact ha.1.1 (Finset.min'_le S i (Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩))
        · intro hi
          rcases lt_trichotomy i j with hij|hij|hji
          · rw [hcoin i j (le_antisymm (ha.1.1 hij.le) hi),hj]
          · rwa [hij]
          · exact le_antisymm (hv i).2 (hj ▸ hvo hji.le)
      simp_rw [he]
      exact (ha.2 _ (ha.1.2 j)).2
    · have hnone (i:a.Idx):v i≠fullTurn:=fun h=>hS ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩⟩
      simp [hnone]
  unfold CircleWord.killed
  exact not_or.2 ⟨not_le_of_gt hz,not_le_of_gt hf⟩

/-- The legal word never reaches a continuation threshold. -/
theorem legal_solves_life_top {q μ : ℝ} {a : CircleWord} (ha : a.legal)
    {R : Radial} {B : Angle} (hR : R.solves q μ a B) (hB : B 0=0) : R.life=⊤ := by
  by_contra hn
  have h:=((hR.2 R.life.toNNReal ENNReal.coe_toNNReal_le_self).2.1).2 (ENNReal.coe_toNNReal hn)
  exact legal_word_never_killed ha hR ENNReal.coe_toNNReal_le_self hB h

theorem legal_radial_life_top {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.legal) :
    ∀ᵐ r∂radial q μ a,r.life=⊤ := by
  obtain ⟨e,F,X,B,hS,hL⟩:=Classical.epsilon_spec (exists_radialLaw_all (μ:=μ) hq ha.1)
  change ∀ᵐ r∂Classical.epsilon (RadialLaw q μ a),r.life=⊤
  rw [←hL.2]
  refine (ae_map_iff hL.1 (show MeasurableSet {r : Radial | r.life=⊤} from
    N21_1.measurable_life (measurableSet_singleton ⊤))).2 ?_
  filter_upwards [hS.2.2.2.2,hS.2.2.1.1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hsol hzero
  exact legal_solves_life_top ha hsol hzero

end IGBlueprint.Lib.N25_6
