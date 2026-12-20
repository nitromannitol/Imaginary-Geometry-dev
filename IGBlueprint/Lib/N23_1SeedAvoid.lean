import IGBlueprint.Lib.N24_5H

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- A countable test of a zero visit on the compact interval [0,1].
Projection of rational times onto the interval includes both endpoints. -/
def SeedHit : Set PlaneRay :=
  ⋂ k : ℕ, ⋃ r : ℚ, {e | ‖e.η (max 0 (min 1 (r : ℝ)))‖ < 1 / ((k : ℝ) + 1)}

theorem measurableSet_seedHit : MeasurableSet SeedHit :=
  MeasurableSet.iInter fun k => MeasurableSet.iUnion fun r =>
    measurableSet_lt (N24_5.measurable_rayη _).norm measurable_const

theorem seedHit_iff {e : PlaneRay} (hc : Continuous e.η) :
    e ∈ SeedHit ↔ ∃ t ∈ Icc (0 : ℝ) 1, e.η t = 0 := by
  constructor
  · intro h
    obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 zero_le_one) hc.norm.continuousOn
    refine ⟨t,ht,?_⟩
    by_contra hn
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hn)
    obtain ⟨r,hr⟩ := mem_iUnion.1 (mem_iInter.1 h k)
    have hm : max 0 (min 1 (r : ℝ)) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    exact (not_lt_of_ge (hmin hm)) (hr.trans hk)
  · rintro ⟨t,ht,hzero⟩
    refine mem_iInter.2 fun k => ?_
    let f : ℝ → ℝ := fun x => ‖e.η (max 0 (min 1 x))‖
    have hf : Continuous f := hc.norm.comp (continuous_const.max (continuous_const.min continuous_id))
    have hft : f t < 1 / ((k : ℝ) + 1) := by
      dsimp [f]
      rw [min_eq_right ht.2,max_eq_right ht.1,hzero,norm_zero]
      positivity
    obtain ⟨r,hr⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Iio.preimage hf) ⟨t,hft⟩
    exact mem_iUnion.2 ⟨r,hr⟩

/-- Rescaling by a positive factor preserves zero visits and translates
their capacity times by the normalization clock. -/
theorem viewedAt_seedHit_iff {e : PlaneRay} (hc : Continuous e.η) (s : ℝ) :
    e.viewedAt s ∈ SeedHit ↔ ∃ t ∈ Icc s (s+1), e.η t = 0 := by
  have hv : Continuous (e.viewedAt s).η := by
    change Continuous (fun t : ℝ => (Real.exp (-s) : ℂ)*e.η (t+s))
    exact continuous_const.mul (hc.comp (continuous_id.add continuous_const))
  rw [seedHit_iff hv]
  constructor
  · rintro ⟨t,ht,hz⟩
    refine ⟨t+s,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
    change (Real.exp (-s) : ℂ)*e.η (t+s) = 0 at hz
    exact (mul_eq_zero.1 hz).resolve_left (by exact_mod_cast Real.exp_ne_zero (-s))
  · rintro ⟨t,ht,hz⟩
    refine ⟨t-s,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
    change (Real.exp (-s) : ℂ)*e.η (t-s+s) = 0
    rw [sub_add_cancel,hz,mul_zero]

/-- Scale-stationarity and eventual escape imply absence of every
finite-capacity seed visit. A positive chance of a visit in a unit
capacity interval would persist at all integer translates. The
decreasing tail union of those visits has probability zero by escape. -/
theorem ae_nonzero_of_stationary_transient {P : Measure PlaneRay} [IsProbabilityMeasure P]
    (hc : ∀ᵐ e ∂P, Continuous e.η)
    (ht : ∀ᵐ e ∂P, Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hs : ∀ s : ℝ, P.map (fun e => e.viewedAt s) = P) :
    ∀ᵐ e ∂P, ∀ t : ℝ, e.η t ≠ 0 := by
  let A (s : ℝ) := (fun e : PlaneRay => e.viewedAt s) ⁻¹' SeedHit
  have hAm (s : ℝ) : MeasurableSet (A s) := N24_5.measurable_viewedAt s measurableSet_seedHit
  have hAP (s : ℝ) : P (A s) = P SeedHit := by
    rw [← Measure.map_apply (N24_5.measurable_viewedAt s) measurableSet_seedHit,hs]
  let B (n : ℕ) := ⋃ m : ℕ, ⋃ (_ : n ≤ m), A m
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hAm m
  have hb : Antitone B := by
    intro n m h e he
    obtain ⟨j,hj⟩ := mem_iUnion.1 he
    obtain ⟨hjm,heA⟩ := mem_iUnion.1 hj
    exact mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨h.trans hjm,heA⟩⟩
  have hzero : P (⋂ n, B n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hc,ht] with e hec het
    intro hm
    have hnorm := tendsto_norm_atTop_iff_cobounded.2 het
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hnorm.eventually (eventually_ge_atTop (1 : ℝ)))
    obtain ⟨N,hN⟩ := exists_nat_ge T
    obtain ⟨m,hm⟩ := mem_iUnion.1 (mem_iInter.1 hm N)
    obtain ⟨hm,heA⟩ := mem_iUnion.1 hm
    obtain ⟨u,hu,hz⟩ := (viewedAt_seedHit_iff hec m).1 heA
    have hNu : T ≤ u := hN.trans ((show (N : ℝ) ≤ m by exact_mod_cast hm).trans hu.1)
    have h := hT u hNu
    rw [hz,norm_zero] at h
    norm_num at h
  have hInf := hb.measure_iInter (fun n => (hBm n).nullMeasurableSet) ⟨0,measure_ne_top P _⟩
  have hle : P SeedHit ≤ ⨅ n, P (B n) := by
    apply le_iInf
    intro n
    rw [← hAP (n : ℝ)]
    apply measure_mono
    intro e he
    exact mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨le_rfl,he⟩⟩
  rw [← hInf,hzero] at hle
  have hP0 : P SeedHit = 0 := le_antisymm hle bot_le
  have hAll : ∀ᵐ e ∂P, ∀ n : ℤ, e ∉ A n :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 ((hAP n).trans hP0)
  filter_upwards [hc,hAll] with e he hno
  intro t hzero
  exact hno ⌊t⌋ ((viewedAt_seedHit_iff he ⌊t⌋).2
    ⟨t,⟨Int.floor_le t,(Int.lt_floor_add_one t).le⟩,hzero⟩)

/-- The full stationary whole-plane law avoids the seed at all real
capacity times, including the boundary-touching regime. -/
theorem ae_nonzero_rayLaw {p : Seed} (hp : p.good) :
    ∀ᵐ e ∂p.rayLaw, ∀ t : ℝ, e.η t ≠ 0 := by
  have hP := N24_5.planeLaw_rayLaw hp
  letI : IsProbabilityMeasure p.rayLaw := hP.1
  apply ae_nonzero_of_stationary_transient
  · exact hP.2.1.mono fun e he => N24_5.continuous_η_of_generated he.1
  · exact (n20_1 p.q p.ρ p.μ hp.1 hp.2).2.mono fun e he => N24_5.tendsto_cobounded_of_pt he
  · exact fun s => (hP.2.2 s).1

end IGBlueprint.Lib.N23_1
