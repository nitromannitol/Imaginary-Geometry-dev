import IGBlueprint.Lib.N3_2NormalizedPrefixRead
import IGBlueprint.Lib.N3_2BorelTargetChart
import IGBlueprint.Lib.N3_2StoppedTraceRecord

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.Zhan.Retarget

/-- A sampled normalized-capacity test is measurable from the
stopped trace and the frozen normalized chart. Live tests are
recognized strictly inside the available physical capacity horizon. -/
def normalizedReadLive (C : ℝ≥0→ℝ≥0∞) (S u : ℝ≥0) : Prop :=
  ∃ q : ℚ,0≤(q:ℝ) ∧ (q:ℝ).toNNReal<S ∧ ENNReal.ofReal (2*u)<C (q:ℝ).toNNReal

theorem measurableSet_normalizedReadLive {Ω : Type} [MeasurableSpace Ω]
    {C : Ω→ℝ≥0→ℝ≥0∞} {S : Ω→ℝ≥0} (hC : ∀ t,Measurable (fun ω=>C ω t)) (hS : Measurable S)
    (u : ℝ≥0) : MeasurableSet {ω | normalizedReadLive (C ω) (S ω) u} := by
  unfold normalizedReadLive
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun q=>by
    by_cases hq : 0≤(q:ℝ)
    · simp only [hq,true_and]
      exact (measurableSet_lt measurable_const hS).inter (measurableSet_lt measurable_const (hC _))
    · simp [hq]

theorem normalizedReadLive_iff {v : ℝ→ℝ} {S u : ℝ≥0} (hv : IsRate v S)
    {C : ℝ≥0→ℝ≥0∞} (hC : ∀ t<S,C t=ENNReal.ofReal (2*clk v t)) :
    normalizedReadLive C S u ↔ (u:ℝ)<clk v S := by
  constructor
  · rintro ⟨q,hq,hqS,huq⟩
    rw [hC _ hqS] at huq
    have hi : ((q:ℝ).toNNReal:ℝ)∈Icc 0 S := ⟨(q:ℝ).toNNReal.coe_nonneg,NNReal.coe_le_coe.2 hqS.le⟩
    have hq' := hv.clk_lt hi ⟨S.coe_nonneg,le_rfl⟩ (NNReal.coe_lt_coe.2 hqS)
    have hu := (ENNReal.ofReal_lt_ofReal_iff'.1 huq).1
    linarith
  · intro hu
    let t := invClk v u
    have ht : t∈Icc 0 S := hv.invClk_mem ⟨u.coe_nonneg,hu.le⟩
    have he : clk v t=u := hv.clk_invClk ⟨u.coe_nonneg,hu.le⟩
    have htS : t<S := by
      rcases ht.2.eq_or_lt with he'|he'
      · rw [he'] at he;linarith
      · exact he'
    obtain ⟨q,hqt,hqS⟩ := exists_rat_btwn htS
    have hq : 0≤(q:ℝ) := ht.1.trans hqt.le
    have hqS' : (q:ℝ).toNNReal<S := by rwa [←NNReal.coe_lt_coe,Real.coe_toNNReal _ hq]
    have hqclk := hv.clk_lt ht
      (show ((q:ℝ).toNNReal:ℝ)∈Icc 0 S from ⟨(q:ℝ).toNNReal.coe_nonneg,NNReal.coe_le_coe.2 hqS'.le⟩)
      (by rwa [Real.coe_toNNReal _ hq])
    refine ⟨q,hq,hqS',?_⟩
    rw [hC _ hqS',←he]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith,by linarith [hv.clk_nonneg ht]⟩

/-- Normalized source-prefix observation at a prescribed image
capacity. All operations are measurable in the two stopped records. -/
def normalizedPrefixAt {Ω : Type} (γ : Ω→C(ℝ≥0,ℂ)) (F : Ω×ℂ→ℂ)
    (S : Ω→ℝ≥0) (u : ℝ≥0) (ω : Ω) : ℂ :=
  let E t := F (ω,γ ω t)
  let C t := physicalPrefixCapacity E t
  E (sampledCapacityInverse C (S ω) u)

theorem measurable_normalizedPrefixAt {Ω : Type} [MeasurableSpace Ω]
    {γ : Ω→C(ℝ≥0,ℂ)} (hγ : Measurable γ) {F : Ω×ℂ→ℂ} (hF : Measurable F)
    {S : Ω→ℝ≥0} (hS : Measurable S) (u : ℝ≥0) :
    Measurable (normalizedPrefixAt γ F S u) := by
  let E (ω : Ω) t := F (ω,γ ω t)
  have hEm (t : ℝ≥0) : Measurable (fun ω=>E ω t) :=
    hF.comp (measurable_id.prodMk ((ContinuousMap.measurable_eval t).comp hγ))
  have hC (t : ℝ≥0) : Measurable (fun ω=>physicalPrefixCapacity (E ω) t) :=
    measurable_physicalPrefixCapacity hEm t
  have hInv := measurable_sampledCapacityInverse hC hS (measurable_const (a:=u))
  have hγjoint : Measurable (fun p : ℝ≥0×Ω=>γ p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω=>(γ ω).continuous)
      (fun t=>(ContinuousMap.measurable_eval t).comp hγ)
  exact hF.comp (measurable_id.prodMk (hγjoint.comp (hInv.prodMk measurable_id)))

/-- When the actual physical hull identity is known, the countable
normalized-prefix capacity equals twice the literal chart-image
capacity, and the observation is the physical tip at the intended
capacity rather than a discretization. -/
theorem normalizedPrefixAt_eq {Ω : Type} {γ : Ω→C(ℝ≥0,ℂ)} {F : Ω×ℂ→ℂ} {S : Ω→ℝ≥0}
    (ω : Ω) {v : ℝ→ℝ} {u : ℝ≥0} (hv : IsRate v (S ω))
    (hu : (u:ℝ)≤clk v (S ω)) {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0)
    (hE0 : F (ω,γ ω 0)=0)
    (hEc : ContinuousOn (fun t=>F (ω,γ ω t)) (Icc 0 (S ω)))
    (hEH : ∀ t∈Ioc 0 (S ω),F (ω,γ ω t)∈H)
    (hHull : ∀ t<S ω,(fun s=>F (ω,γ ω s)) '' Ioc 0 t=fwdHull W (clk v t)) :
    normalizedPrefixAt γ F S u ω=F (ω,γ ω (invClk v u).toNNReal) := by
  let E t := F (ω,γ ω t)
  let C t := physicalPrefixCapacity E t
  have hC (t : ℝ≥0) (ht : t<S ω) : C t=ENNReal.ofReal (2*clk v t) := by
    have htC := hv.clk_nonneg ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.le⟩
    have hh := physicalPrefixCapacity_eq_own hW hW0 (hEc.mono (Icc_subset_Icc_right ht.le)) hE0
      (fun s hs=>hEH s ⟨hs.1,hs.2.trans ht.le⟩) (s:=(clk v t).toNNReal)
      (by rw [Real.coe_toNNReal _ htC];exact hHull t ht)
    simpa [C,E,Real.coe_toNNReal _ htC] using hh
  have he := sampledCapacityInverse_eq hv hu hC
  unfold normalizedPrefixAt
  congr 1
  congr 1
  apply NNReal.eq
  rw [he,Real.coe_toNNReal _ (hv.invClk_mem ⟨u.coe_nonneg,hu.le⟩).1]

end IGBlueprint.Lib.N3_2
