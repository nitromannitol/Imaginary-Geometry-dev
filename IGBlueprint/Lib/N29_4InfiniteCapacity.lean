import IGBlueprint.Lib.N29_4DriverBound
import IGBlueprint.Lib.N29_4LocalWindowFamily

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A countable observable bound on the physical trace through `T`. -/
def physicalBound {Ω : Type} (X : Ω → HalfPath) (T : ℝ≥0) (R : ℝ) : Set Ω :=
  {x | ∀ r : ℚ, ‖(X x).η (min T (r : ℝ).toNNReal)‖ ≤ R}

theorem measurableSet_physicalBound {Ω : Type} [mΩ : MeasurableSpace Ω] {X : Ω → HalfPath}
    (hA : ∀ t, Measurable fun x => (X x).η t) (T : ℝ≥0) (R : ℝ) : MeasurableSet (physicalBound X T R) :=
  by
    unfold physicalBound
    rw [setOf_forall]
    exact MeasurableSet.iInter fun r => measurableSet_le (hA _).norm measurable_const

theorem physicalBound_iff {Ω : Type} {X : Ω → HalfPath} {x : Ω} {T : ℝ≥0} {R : ℝ}
    (hc : Continuous (X x).η) : x ∈ physicalBound X T R ↔ (X x).track T ⊆ closedBall 0 R := by
  refine ⟨fun h z hz => ?_,fun h r => mem_closedBall_zero_iff.1 (h ⟨_,⟨zero_le,min_le_left _ _⟩,rfl⟩)⟩
  obtain ⟨t,ht,rfl⟩ := hz
  apply mem_closedBall_zero_iff.2
  have hh := Rat.denseRange_cast.induction_on (p := fun r : ℝ => ‖(X x).η (min T r.toNNReal)‖ ≤ R)
    (t : ℝ) (isClosed_le (hc.comp (continuous_const.min continuous_real_toNNReal)).norm continuous_const) h
  simpa [min_eq_right ht.2] using hh

/-- The probability of an event is bounded by a uniform probability bound
on increasing measurable subsets that exhaust it almost surely. -/
theorem measure_le_of_exhaustion {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω}
    {E : ℕ → Set Ω} (hmono : Monotone E) (ha : ∀ᵐ x ∂P, x ∈ A → x ∈ ⋃ n, E n)
    {c : ℝ≥0∞} (hbound : ∀ n, P (E n) ≤ c) : P A ≤ c := by
  have he := tendsto_measure_iUnion_atTop (μ := P) hmono
  exact (measure_mono_ae ha).trans (le_of_tendsto' he hbound)

/-- The physical path cannot escape to infinity in finite total capacity:
all bounded prefixes have the same reference driving law. -/
theorem infinite_capacity_of_local_window_family {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {V : Ω → ℝ≥0 → ℝ} (hd : ∀ᵐ x ∂P, (X x).driven (V x))
    {ν : Measure Drive} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ a ∂ν, Continuous a.W ∧ ∀ s i, Continuous (a.V s i))
    (hWin : ∀ (R : ℝ), 0 < R → ∀ (T : ℝ≥0), 0 < T →
      ∃ (P₀ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P₀) (Y : Ω × (ℕ → ℝ) → Drive),
        HasLawOn (P.prod P₀) Y ν ∧
        ∀ᵐ p ∂(P.prod P₀), (X p.1).track T ⊆ ball 0 R →
          ∀ t ≤ T, (Y p).W ((X p.1).cap t) = V p.1 t) :
    ∀ᵐ x ∂P, Tendsto (X x).cap atTop atTop := by
  let A := fun k : ℕ => {x | ∀ n : ℕ, observedCapacity (X x) n ≤ k}
  have hAmeas (k : ℕ) : MeasurableSet (A k) := by
    unfold A
    rw [setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le ((measurable_observedCapacity hA n).mono (F.le n) le_rfl) measurable_const
  have hnull (k : ℕ) : P (A k) = 0 := by
    have hb (m : ℕ) : P (A k) ≤ ν (driverBound k m)ᶜ := by
      let bound := (m : ℝ)+3*Real.sqrt k
      let E := fun T : ℕ => A k ∩ {x | bound < ‖(X x).η (T+1)‖}
      have hEm (T : ℕ) : MeasurableSet (E T) := (hAmeas k).inter
        (measurableSet_lt measurable_const (((hA (T+1)).mono (F.le _) le_rfl).norm))
      have hE (T : ℕ) : P (E T) ≤ ν (driverBound k m)ᶜ := by
        let t₀ : ℝ≥0 := T+1
        let B := fun n : ℕ => E T ∩ physicalBound X t₀ n
        have hBm (n : ℕ) : MeasurableSet (B n) := (hEm T).inter
          (measurableSet_physicalBound (fun t => (hA t).mono (F.le t) le_rfl) t₀ n)
        have hmono : Monotone B := fun i j hij x hx => ⟨hx.1,fun r => (hx.2 r).trans (by exact_mod_cast hij)⟩
        refine measure_le_of_exhaustion hmono ?_ ?_ (c := ν (driverBound k m)ᶜ)
        · filter_upwards [hX] with x hx he
          obtain ⟨R,hR⟩ := (N29_3.isCompact_image hx.1 t₀).isBounded.subset_closedBall (0 : ℂ)
          obtain ⟨n,hn⟩ := exists_nat_ge R
          exact mem_iUnion.2 ⟨n,he,(physicalBound_iff hx.1).2 (hR.trans (closedBall_subset_closedBall hn))⟩
        · intro n
          obtain ⟨P₀,hP₀,Y,hY,hYeq⟩ := hWin (n+1) (by positivity) t₀ (by dsimp [t₀]; positivity)
          letI : IsProbabilityMeasure P₀ := hP₀
          have hYc : ∀ᵐ p ∂(P.prod P₀), Continuous (Y p).W ∧ ∀ s i, Continuous ((Y p).V s i) := by
            rw [←hY.2] at hνc
            exact (ae_map_iff hY.1 measurableSet_driveContinuous).1 hνc
          have hx' : ∀ᵐ p ∂(P.prod P₀), (X p.1).valid ∧ (X p.1).driven (V p.1) :=
            Measure.quasiMeasurePreserving_fst.ae (hX.and hd)
          have hs : ∀ᵐ p ∂(P.prod P₀), p.1 ∈ B n → Y p ∈ (driverBound k m)ᶜ := by
            filter_upwards [hYeq,hYc,hx'] with p he hc hx hp
            intro hgood
            have htrack : (X p.1).track t₀ ⊆ ball 0 ((n:ℝ)+1) :=
              ((physicalBound_iff hx.1.1).1 hp.2).trans (closedBall_subset_ball (by linarith))
            have hcap : (X p.1).cap t₀ ≤ (k:ℝ≥0) := by
              have h := hp.1.1 (T+1)
              rw [observedCapacity_eq hx.1,show ((T+1:ℕ):ℝ≥0) = t₀ by simp [t₀]] at h
              exact_mod_cast h
            have h := actual_prefix_bound hx.1 hx.2 (T := t₀) (by dsimp [t₀]; positivity) hc.1 (he htrack) hcap hgood
            exact (not_lt_of_ge h) hp.1.2
          calc P (B n) = (P.prod P₀) (Prod.fst ⁻¹' B n) := by
                  rw [←Measure.map_apply measurable_fst (hBm n),Measure.map_fst_prod,measure_univ,one_smul]
            _ ≤ (P.prod P₀) (Y ⁻¹' (driverBound k m)ᶜ) := measure_mono_ae hs
            _ = ν (driverBound k m)ᶜ := by rw [←hY.2,Measure.map_apply_of_aemeasurable hY.1 (measurableSet_driverBound _ _).compl]
      let D := fun N : ℕ => ⋂ T : ℕ, ⋂ (_ : N ≤ T), E T
      have hmono : Monotone D := fun i j hij x hx => mem_iInter.2 fun T => mem_iInter.2 fun ht =>
        mem_iInter.1 (mem_iInter.1 hx T) (hij.trans ht)
      apply measure_le_of_exhaustion hmono ?_ (fun N => (measure_mono (iInter_subset_of_subset N (iInter_subset_of_subset le_rfl (Subset.rfl)))).trans (hE N))
      filter_upwards [hX] with x hx ha
      have ht : Tendsto (fun T : ℕ => (T : ℝ≥0)+1) atTop atTop :=
        tendsto_atTop_mono (fun T => le_add_of_nonneg_right zero_le) tendsto_natCast_atTop_atTop
      have hf := (N29_3.tendsto_norm_of_pole hx.2.2.2.1).comp ht
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.eventually_gt_atTop bound)
      exact mem_iUnion.2 ⟨N,mem_iInter.2 fun T => mem_iInter.2 fun ht => ⟨ha,hN T ht⟩⟩
    exact le_antisymm (ge_of_tendsto' (driverBound_tail (hνc.mono fun a ha => ha.1) k) hb) bot_le
  have hgood : ∀ᵐ x ∂P, ∀ k : ℕ, x ∉ A k := ae_all_iff.2 fun k => ae_iff.2 (by simpa using hnull k)
  filter_upwards [hX,hgood] with x hx hg
  apply (n29_3 _ hx).2.2.2.1.tendsto_atTop_atTop
  intro r
  obtain ⟨k,hk⟩ := exists_nat_ge r
  have hn : ¬ ∀ n : ℕ, observedCapacity (X x) n ≤ k := hg k
  push Not at hn
  obtain ⟨n,hn⟩ := hn
  rw [observedCapacity_eq hx] at hn
  exact ⟨n,hk.trans (by exact_mod_cast hn.le)⟩

end IGBlueprint.Lib.N29_4
