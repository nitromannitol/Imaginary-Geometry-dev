import IGBlueprint.Lib.N29_4WindowLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE QuantumZipper

/-- A countable test for boundedness of the capacity driver on a compact
interval. On continuous paths it is equivalent to the full bound. -/
def driverBound (K : ℝ≥0) (M : ℝ) : Set Drive :=
  {a | ∀ r : ℚ, |a.W (min K (r : ℝ).toNNReal)| ≤ M}

theorem measurableSet_driverBound (K : ℝ≥0) (M : ℝ) : MeasurableSet (driverBound K M) := by
  unfold driverBound
  rw [setOf_forall]
  exact MeasurableSet.iInter fun r => measurableSet_le
    ((measurable_pi_apply (min K (r : ℝ).toNNReal)).comp measurable_driveW).abs measurable_const

theorem driverBound_iff {K : ℝ≥0} {M : ℝ} {a : Drive} (hc : Continuous a.W) :
    a ∈ driverBound K M ↔ ∀ t ≤ K, |a.W t| ≤ M := by
  refine ⟨fun h t ht => ?_,fun h r => h _ (min_le_left _ _)⟩
  have hcl : IsClosed {r : ℝ | |a.W (min K r.toNNReal)| ≤ M} :=
    isClosed_le (hc.comp (continuous_const.min continuous_real_toNNReal)).abs continuous_const
  have hh := Rat.denseRange_cast.induction_on (p := fun r : ℝ => |a.W (min K r.toNNReal)| ≤ M)
    (t : ℝ) hcl h
  simpa [min_eq_right ht] using hh

/-- Probability of the complementary bounded-driver event tends to
zero along every sequence of increasing integer bounds. -/
theorem driverBound_tail {ν : Measure Drive} [IsProbabilityMeasure ν]
    (hc : ∀ᵐ a ∂ν, Continuous a.W) (K : ℝ≥0) :
    Tendsto (fun n : ℕ => ν (driverBound K n)ᶜ) atTop (𝓝 0) := by
  have hm : Monotone (fun n : ℕ => driverBound K (n : ℝ)) :=
    fun i j hij a ha r => (ha r).trans (by exact_mod_cast hij)
  have hanti : Antitone (fun n : ℕ => (driverBound K (n : ℝ))ᶜ) := fun i j hij => compl_subset_compl.mpr (hm hij)
  have he : ν (⋂ n : ℕ, (driverBound K (n : ℝ))ᶜ) = 0 := by
    have hh : ∀ᵐ a ∂ν, a ∉ ⋂ n : ℕ, (driverBound K (n : ℝ))ᶜ := by
      filter_upwards [hc] with a ha
      obtain ⟨M,_,hM⟩ := InteractingSLE.exists_abs_le_of_continuous (ha.comp continuous_real_toNNReal) (K : ℝ)
      obtain ⟨n,hn⟩ := exists_nat_ge M
      intro h
      have hb : a ∈ driverBound K (n : ℝ) := (driverBound_iff ha).2 fun t ht => by
        have hh := hM (t : ℝ) ⟨t.coe_nonneg,by exact_mod_cast ht⟩
        simpa using hh.trans hn
      exact (mem_iInter.1 h n) hb
    have hh' := ae_iff.1 hh
    change ν {a | ¬ a ∉ ⋂ n : ℕ, (driverBound K (n : ℝ))ᶜ} = 0 at hh'
    simpa only [not_not,setOf_mem_eq] using hh'
  rw [←he]
  exact tendsto_measure_iInter_atTop (μ := ν) (fun n => (measurableSet_driverBound K n).compl.nullMeasurableSet)
    hanti ⟨0,measure_ne_top _ _⟩

/-- The physical prefix is bounded by the standard Loewner hull bound
whenever the reference driver agrees throughout its capacity range. -/
theorem actual_prefix_bound {a : HalfPath} (ha : a.valid) {V : ℝ≥0 → ℝ} (hd : a.driven V)
    {T : ℝ≥0} (hT : 0 < T) {Y : Drive} (hYc : Continuous Y.W)
    (hY : ∀ t ≤ T, Y.W (a.cap t) = V t) {K : ℝ≥0} (hK : a.cap T ≤ K)
    {M : ℝ} (hM : Y ∈ driverBound K M) :
    ‖a.η T‖ ≤ M+3*Real.sqrt K := by
  obtain ⟨c,hc,hVc⟩ := hd.2.1
  have hcl : Continuous (fun r : ℝ => c (min r.toNNReal (a.cap T))) :=
    hc.comp_continuous (continuous_real_toNNReal.min continuous_const) fun r => by
      obtain ⟨t,_,ht⟩ := cap_range_Icc ha (min_le_right r.toNNReal (a.cap T))
      exact ⟨t,ht⟩
  have hEq : fwdHull (fun r : ℝ => Y.W r.toNNReal) (a.cap T) = fillH (a.track T) := by
    rw [←clamped_hull_of_driven ha hd hc hVc T le_rfl]
    apply YuanCorollary13.fwdHull_eq_of_eqOn_Icc (hYc.comp continuous_real_toNNReal) hcl (a.cap T).coe_nonneg
    intro r hr
    have hr' := Real.toNNReal_le_iff_le_coe.2 hr.2
    obtain ⟨t,ht,he⟩ := cap_range_Icc ha hr'
    change Y.W r.toNNReal = c (min r.toNNReal (a.cap T))
    rw [min_eq_left hr',←he,hY t ht,hVc]
    rfl
  have hb := (driverBound_iff hYc).1 hM
  have hp := cap_pos_of_time_pos ha hT
  have hsub : fillH (a.track T) ⊆ closedBall 0 (M+3*Real.sqrt (a.cap T)) := by
    rw [←hEq]
    apply CaraR.fwdHull_subset_closedBall (hYc.comp continuous_real_toNNReal) (by exact_mod_cast hp)
    intro r hr
    exact hb _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hK)
  have hclosed := (isClosed_closedBall (x := (0:ℂ)) (ε := M+3*Real.sqrt (a.cap T))).preimage ha.1
  have hint : a.η ⁻¹' H ∩ Ioo 0 T ⊆ {t | a.η t ∈ closedBall 0 (M+3*Real.sqrt (a.cap T))} := by
    intro t ht
    exact hsub (mem_fillH_of_mem_closure ht.1 (subset_closure ⟨t,⟨ht.2.1.le,ht.2.2.le⟩,rfl⟩))
  have hclosure : T ∈ closure (a.η ⁻¹' H ∩ Ioo 0 T) := by
    rw [inter_comm]
    apply closure_minimal (ha.2.2.2.2.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    rw [closure_Ioo hT.ne]
    exact ⟨hT.le,le_rfl⟩
  have hTmem := hclosed.closure_subset_iff.2 hint hclosure
  exact (mem_closedBall_zero_iff.1 hTmem).trans (by linarith [Real.sqrt_le_sqrt (show (a.cap T : ℝ) ≤ K by exact_mod_cast hK)])

end IGBlueprint.Lib.N29_4
