import IGBlueprint.Lib.N21_1PairAffineCrossing

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- The affine gap relation with a nonzero coefficient and convergent
remaining input forces a finite terminal angle. -/
theorem exists_affine_force_limit {V G E : ℝ≥0 → ℝ} {c e : ℝ} (hc : c≠0)
    {T : ℝ≥0} (hT : 0 < T) (hVc : ContinuousOn V (Iio T))
    (hE : Tendsto E (𝓝[<] T) (𝓝 e))
    (hG : ∀ r < T,G r=c*V r+E r) (hRange : ∀ r < T,G r∈Icc 0 (2*π))
    (hV : ∀ a b : ℝ≥0,a ≤ b → b < T →
      V b-V a=∫ r in (a:ℝ)..b,Real.cot (G r.toNNReal/2)) :
    ∃ v : ℝ, Tendsto V (𝓝[<] T) (𝓝 v) := by
  letI : NeBot (𝓝[<] T) := nhdsLT_neBot_of_exists_lt ⟨0,hT⟩
  apply cauchy_map_iff_exists_tendsto.1
  refine Metric.cauchy_iff.2 ⟨inferInstance,fun ε hε => ?_⟩
  let m := |c| *ε/8
  have hm : 0 < m := by dsimp [m]; positivity
  let η := ε*m/8
  have hη : 0 < η := by dsimp [η]; positivity
  have hnear : {t | dist (E t) e<m/2}∈𝓝[<] T :=
    hE (Metric.ball_mem_nhds e (half_pos hm))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let A := Metric.ball T (min δ η) ∩ Iio T
  have hA : A∈𝓝[<] T := by
    have hball' := Metric.ball_mem_nhds T (lt_min hδ hη)
    exact inter_mem (mem_nhdsWithin_of_mem_nhds hball') self_mem_nhdsWithin
  have hAm : V '' A∈(𝓝[<] T).map V := mem_map.2 (mem_of_superset hA (subset_preimage_image _ _))
  have hdist {s t : ℝ≥0} (hs : s∈A) (ht : t∈A) (hst : s≤t) : dist (V t) (V s)<ε := by
    have hnear' (r : ℝ≥0) (hr : r∈Icc s t) : |E r-e|<m/2 := by
      have hrt : r < T := hr.2.trans_lt ht.2
      have hdistR : dist r T≤dist s T := by
        rw [NNReal.dist_eq,NNReal.dist_eq,abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hrt.le)),
          abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hs.2.le))]
        linarith [NNReal.coe_le_coe.2 hr.1]
      have hsδ : dist s T<δ := (show dist s T<min δ η from hs.1).trans_le (min_le_left _ _)
      have hh := hball ⟨hdistR.trans_lt hsδ,hrt⟩
      change dist (E r) e<m/2 at hh
      simpa only [Real.dist_eq] using hh
    have hE' (r : ℝ≥0) (hr : r∈Icc s t) :
        |E r-E s| ≤|c| *ε/8 ∧ |E r-E t| ≤|c| *ε/8 := by
      have hr' := hnear' r hr
      have hs' := hnear' s ⟨le_rfl,hst⟩
      have ht' := hnear' t ⟨hst,le_rfl⟩
      have hsum' (p : ℝ≥0) : |E r-E p| ≤|E r-e|+|E p-e| := by
        rw [show E r-E p=(E r-e)+(e-E p) by ring]
        simpa only [abs_sub_comm e (E p)] using abs_add_le (E r-e) (e-E p)
      exact ⟨(hsum' s).trans (by change _≤m; linarith),(hsum' t).trans (by change _≤m; linarith)⟩
    by_contra hbad
    have hmove : ε≤|V t-V s| := by simpa only [Real.dist_eq,not_lt] using hbad
    have hlower := affine_crossing_lower_clock hc hε hst
      (hVc.mono fun r hr => hr.2.trans_lt ht.2)
      (fun r hr => hG r (hr.2.trans_lt ht.2))
      (fun r hr => hRange r (hr.2.trans_lt ht.2)) hE'
      (fun a b _ hab hbt => hV a b hab (hbt.trans_lt ht.2)) hmove
    have hsη : dist s T<η := (show dist s T<min δ η from hs.1).trans_le (min_le_right _ _)
    rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hs.2.le))] at hsη
    change η≤(t:ℝ)-s at hlower
    linarith [NNReal.coe_le_coe.2 ht.2.le]
  refine ⟨V '' A,hAm,?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  rcases le_total s t with hst|hts
  · rw [dist_comm]
    exact hdist hs ht hst
  · exact hdist ht hs hts

end IGBlueprint.Lib.N21_1Pair
