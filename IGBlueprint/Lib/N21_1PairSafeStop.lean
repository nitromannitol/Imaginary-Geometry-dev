import IGBlueprint.Lib.N21_1PairChartDriver
import IGBlueprint.Lib.N21_1PairInitial

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- A deterministic positive separation margin from all initially
unoccupied endpoint contacts. -/
theorem exists_radial_contact_margin (a : CircleWord) :
    ∃ d : ℝ, 0 < d ∧ ∀ i : a.Idx,
      (a.gap i≠0 → d≤|a.gap i|) ∧ (a.gap i≠2*π → d≤|a.gap i-2*π|) := by
  let f (e : ℝ) (i : a.Idx) := if a.gap i=e then 1 else |a.gap i-e|
  have hf (e : ℝ) (i : a.Idx) : 0 < f e i := by
    by_cases h : a.gap i=e
    · simp [f,h]
    · simp [f,h,abs_pos.2 (sub_ne_zero.2 h)]
  obtain ⟨d₀,hd₀,h₀⟩ := Sec2.exists_pos_le_of_pos (hf 0)
  obtain ⟨d₁,hd₁,h₁⟩ := Sec2.exists_pos_le_of_pos (hf (2*π))
  exact ⟨min d₀ d₁,lt_min hd₀ hd₁,fun i => ⟨fun h => (min_le_left _ _).trans (by simpa [f,h] using h₀ i),
    fun h => (min_le_right _ _).trans (by simpa [f,h] using h₁ i)⟩⟩

/-- When all labelled gaps remain within the initial contact margin,
any contact group is one of the initial groups. Initially coincident
labels remain coincident by the force contraction theorem. -/
theorem radial_live_of_initial_margin {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hR : R.solves q μ a B) (hB₀ : B 0=0) (hk : ¬a.killed)
    {d : ℝ} (hd : 0 < d)
    (hm : ∀ i : a.Idx,(a.gap i≠0 → d≤|a.gap i|) ∧ (a.gap i≠2*π → d≤|a.gap i-2*π|))
    {t : ℝ≥0} (ht : (t:ℝ≥0∞) ≤ R.life)
    (hclose : ∀ i,|R.gap a i t-a.gap i|<d) :
    ¬(R.atCut a t).killed := by
  have hsum (e : ℝ) (he : e=0 ∨ e=2*π) :
      (R.atCut a t).atGap e=0 ∨ (R.atCut a t).atGap e=a.atGap e := by
    have hsub (i : a.Idx) (hi : R.gap a i t=e) : a.gap i=e := by
      by_contra hh
      have hm' : d≤|a.gap i-e| := by
        rcases he with rfl|rfl
        · simpa only [sub_zero] using (hm i).1 hh
        · exact (hm i).2 hh
      have hc := hclose i
      rw [hi,abs_sub_comm] at hc
      exact hm'.not_gt hc
    by_cases h : ∃ j : a.Idx,R.gap a j t=e
    · obtain ⟨j,hj⟩ := h
      have hj₀ := hsub j hj
      have heq (i : a.Idx) : R.gap a i t=e ↔ a.gap i=e := by
        refine ⟨hsub i,fun hi => ?_⟩
        have hh := radial_gap_distance_nonincreasing hR i j (s := 0) bot_le ht
        rw [radial_gap_zero hR hB₀ i,radial_gap_zero hR hB₀ j,hi,hj₀,sub_self,abs_zero] at hh
        exact (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hh (abs_nonneg _)))).trans hj
      exact Or.inr (by rw [cut_atGap_sum,CircleWord.atGap]; simp only [heq])
    · exact Or.inl (by rw [cut_atGap_sum]; simp only [show ∀ i : a.Idx,¬R.gap a i t=e from fun i hi => h ⟨i,hi⟩,
        ite_false,Finset.sum_const_zero])
  have hsafe₀ : -2 < (R.atCut a t).atGap 0 := by
    rcases hsum 0 (Or.inl rfl) with h|h
    · rw [h]; norm_num
    · rw [h]; exact lt_of_not_ge ((not_or.1 hk).1)
  have hsafe₁ : -2 < (R.atCut a t).atGap (2*π) := by
    rcases hsum (2*π) (Or.inr rfl) with h|h
    · rw [h]; norm_num
    · rw [h]; exact lt_of_not_ge ((not_or.1 hk).2)
  intro h
  exact h.elim hsafe₀.not_ge hsafe₁.not_ge

/-- There is an everywhere positive adapted stopping observation
strictly before the killing time on the good initial event of a
deterministically started live word. This also applies when both
endpoints are occupied initially. -/
theorem exists_radial_safeStop {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {q μ : ℝ} {a : CircleWord} (hk : ¬a.killed)
    {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hXa : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {G : Set Ω} (hG : MeasurableSet[F 0] G)
    (hX : ∀ ω∈G,(X ω).solves q μ a (B · ω)) (hB₀ : ∀ ω∈G,B 0 ω=0)
    {cap : ℝ≥0} (hcap : 0 < cap) :
    ∃ T : Ω → ℝ≥0,IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)) ∧
      (∀ ω,0 < T ω ∧ T ω≤cap) ∧ ∀ ω∈G,(T ω:ℝ≥0∞)<(X ω).life := by
  obtain ⟨d,hd,hm⟩ := exists_radial_contact_margin a
  let f (t : ℝ≥0) (ω : Ω) := (∑ i : a.Idx,|(X ω).gap a i t-a.gap i|)-d/2
  obtain ⟨hW,hV⟩ := radial_adapted_coordinates hXa
  have hfm (t : ℝ≥0) : Measurable[F t] (f t) := by
    letI : MeasurableSpace Ω := F t
    exact (Finset.measurable_sum _ fun i _ => ((((hV i.val t).add measurable_const).sub (hW t)).sub measurable_const).abs).sub measurable_const
  have hfc (ω : Ω) : Continuous (f · ω) :=
    (continuous_finset_sum _ fun i _ => ((((hc ω).2 i.val).add continuous_const).sub (hc ω).1).sub continuous_const |>.abs).sub continuous_const
  have hzero (ω : Ω) (hω : ω∈G) : f 0 ω=-d/2 := by
    simp [f,fun i => radial_gap_zero (hX ω hω) (hB₀ ω hω) i]
    ring
  let U := hittingBtwn f (Ici 0) 0 cap
  have hU : IsStoppingTime F (fun ω => (U ω:WithTop ℝ≥0)) :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hfm hfc isClosed_Ici cap
  let T (ω : Ω) := if ω∈G then U ω else cap
  have hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)) := by
    intro t
    have hGt : MeasurableSet[F t] G := (F.mono (show 0 ≤ t from bot_le)) _ hG
    have he : {ω | (T ω:WithTop ℝ≥0)≤t}=(G ∩ {ω | (U ω:WithTop ℝ≥0)≤t}) ∪ (Gᶜ ∩ {_ω | cap≤t}) := by
      ext ω
      by_cases h : ω∈G <;> simp only [T,h,ite_true,ite_false,mem_setOf_eq,mem_union,mem_inter_iff,
        mem_compl_iff,WithTop.coe_le_coe,not_true_eq_false,false_and,or_false,true_and,not_false_eq_true,false_or]
    rw [he]
    exact (hGt.inter (hU t)).union (hGt.compl.inter (MeasurableSet.const _))
  have hUpos (ω : Ω) (hω : ω∈G) : 0 < U ω := by
    by_contra h
    have h' : U ω=0 := le_antisymm (le_of_not_gt h) zero_le
    by_cases hex : ∃ j∈Icc (0:ℝ≥0) cap,f j ω∈Ici (0:ℝ)
    · have hh := IGBlueprint.Lib.ChartInst.hitting_mem_of_continuous (hfc ω) hex
      change 0 ≤ f (U ω) ω at hh
      rw [h',hzero ω hω] at hh
      linarith
    · have he : U ω=cap := by
        change hittingBtwn f (Ici 0) 0 cap ω=cap
        rw [hittingBtwn,if_neg hex]
      exact hcap.ne' (he.symm.trans h')
  refine ⟨T,hT,fun ω => ?_,fun ω hω => ?_⟩
  · by_cases hω : ω∈G
    · simpa only [T,hω,ite_true] using ⟨hUpos ω hω,hittingBtwn_le (u := f) (s := Ici 0) (n := 0) (m := cap) ω⟩
    · simp [T,hω,hcap]
  · rw [show T ω=U ω from if_pos hω]
    by_contra h
    have hl : (X ω).life ≤ (U ω:ℝ≥0∞) := le_of_not_gt h
    have hn : (X ω).life≠⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hl
    have ht : (X ω).life.toNNReal ≤ U ω := ENNReal.coe_le_coe.1 ((ENNReal.coe_toNNReal hn).trans_le hl)
    have hf0 : f 0 ω≤0 := by rw [hzero ω hω]; linarith
    have hh := IGBlueprint.Lib.ChartIto.le_zero_of_le_hitting (hfc ω) hf0 ht
    have hclose (i : a.Idx) : |(X ω).gap a i (X ω).life.toNNReal-a.gap i|<d := by
      have hi := Finset.single_le_sum (f := fun j : a.Idx => |(X ω).gap a j (X ω).life.toNNReal-a.gap j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      change (∑ j : a.Idx,|(X ω).gap a j (X ω).life.toNNReal-a.gap j|)-d/2 ≤ 0 at hh
      linarith
    have hL := radial_live_of_initial_margin (hX ω hω) (hB₀ ω hω) hk hd hm (ENNReal.coe_toNNReal hn).le hclose
    exact hL (((hX ω hω).2 _ (ENNReal.coe_toNNReal hn).le).2.1.2 (ENNReal.coe_toNNReal hn))

end IGBlueprint.Lib.N21_1Pair
