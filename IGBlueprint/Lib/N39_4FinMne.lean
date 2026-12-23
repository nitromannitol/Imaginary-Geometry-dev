import IGBlueprint.Lib.N39_4FinLoc
import IGBlueprint.Lib.N21_2FieldSequence

/-!
# Node 39.4: a bounded mean does not matter

`meanStep : MeanStep`. The readings outside an open set `O` in windows with plateaus of bounded energy are cut into disjoint local
events (`cell`): the first time, then the first window. `fin_two`, `cnt_two`: the bound of `sum_two` for finitely and for countably many
readings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N39_3Fin
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N39_2Fin (meas_none meas_some_image fl2)

/-- A time and a window. -/
abbrev Rx := ℚ × Finset (ℕ × ℕ)

/-- The order of the readings. -/
def ky (i : Rx) : ℚ ×ₗ ℕ := toLex (i.1, Encodable.encode i.2)

theorem ky_inj : Function.Injective ky := fun i j h => by
  have h1 := toLex.injective h
  rw [Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (Encodable.encode_injective h1.2)

theorem ky_le {i j : Rx} (h : ky i < ky j) : i.1 ≤ j.1 := by
  rcases (Prod.Lex.lt_iff).1 h with h1 | h1
  · exact h1.le
  · exact h1.1.le

variable {θ : ℝ} {U : Window} {z : ℂ} {m : ℂ → ℝ} {O : Set ℂ}

/-- The reading `i` is not inside `O`. -/
def rq (θ : ℝ) (z : ℂ) (O : Set ℂ) (i : Rx) : Set (Fld (cw i.2)) :=
  {h | ∃ Y : Fork, obs θ i.1 (z, ⟨cw i.2, h⟩) = some Y ∧ ¬ Y.union ⊆ O}

/-- The reading `i` is the first one of the list `t`. -/
def rc (θ : ℝ) (z : ℂ) (O : Set ℂ) (t : Finset Rx) (i : Rx) : Set (Fld (cw i.2)) :=
  rq θ z O i ∩ ⋂ j ∈ t, {h | ky j < ky i → ¬ ∃ Y : Fork, obs θ j.1 (z, ⟨cw i.2, h⟩) = some Y ∧ ¬ Y.union ⊆ O ∧ Y.union ⊆ points (cw j.2)}

theorem meas_rd (T : ℝ) (W : Window) {D : Set Fork} (hD : MeasurableSet D) :
    MeasurableSet {h : Fld W | ∃ Y : Fork, obs θ T (z, ⟨W, h⟩) = some Y ∧ Y ∈ D} := by
  have h1 : Measurable fun h : Fld W => obs θ T (z, ⟨W, h⟩) := by
    have h2 := (N39_2Fin.measurable_rd (B := W) (obs_spec θ T).meas le_rfl).comp ((measurable_const (a := z)).prodMk (measurable_id (α := Fld W)))
    convert h2 using 1
    funext h
    show _ = obs θ T (z, ⟨W, restrictField W h⟩)
    rw [_root_.IGBlueprint.Lib.N21_2.restrictField_self]
  convert h1 (meas_some_image hD) using 1
  ext h
  constructor
  · rintro ⟨Y, h2, h3⟩; exact ⟨Y, h3, h2.symm⟩
  · rintro ⟨Y, h3, h2⟩; exact ⟨Y, h2.symm, h3⟩

theorem meas_rq (hO : IsOpen O) (i : Rx) : MeasurableSet (rq θ z O i) := meas_rd _ _ (meas_inside hO).compl

theorem meas_rc (hO : IsOpen O) (t : Finset Rx) (i : Rx) : MeasurableSet (rc θ z O t i) := by
  refine (meas_rq hO i).inter (Finset.measurableSet_biInter _ fun j _ => ?_)
  by_cases h : ky j < ky i
  · simp only [h, forall_const]
    exact (meas_rd _ _ ((meas_inside hO).compl.inter (meas_inside (cw j.2).isOpen))).compl
  · simp only [h, IsEmpty.forall_iff]; exact MeasurableSet.univ

/-- The same events of the field on `U`. -/
def Rq (θ : ℝ) (z : ℂ) (O : Set ℂ) (i : Rx) : Set (Fld U) := restrictField (cw i.2) ⁻¹' rq θ z O i

def Rc (θ : ℝ) (z : ℂ) (O : Set ℂ) (t : Finset Rx) (i : Rx) : Set (Fld U) := restrictField (cw i.2) ⁻¹' rc θ z O t i

theorem Tr.rd_iff {γ : Ray} {h : Fld U} (H : Tr θ U z γ h) (T : ℚ) {s : Finset (ℕ × ℕ)} (hs : cw s ≤ U) (D : Set ℂ → Prop) :
    (∃ Y : Fork, rdg θ T (cw s) z h = some Y ∧ D Y.union) ↔ (T : ℝ) ∈ Alive (around U z) γ ∧ fr U z γ T ⊆ points (cw s) ∧ D (fr U z γ T) := by
  rw [H.read T s hs]
  constructor
  · rintro ⟨Y, h1, h2⟩
    split_ifs at h1 with h3
    rw [← Option.some_injective _ h1, union_const] at h2
    exact ⟨h3.1, h3.2, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, ite_eq_left ⟨h1, h2⟩, by rw [union_const]; exact h3⟩

theorem Tr.cell {γ : Ray} {h : Fld U} (H : Tr θ U z γ h) {t : Finset Rx} (ht : ∀ i ∈ t, cw i.2 ≤ U) {i : Rx} (hi : i ∈ t) :
    h ∈ Rc θ z O t i ↔ h ∈ Rq θ z O i ∧ ∀ j ∈ t, ky j < ky i → h ∉ Rq θ z O j := by
  have hq : ∀ j ∈ t, (h ∈ Rq θ z O j ↔ _) := fun j hj => H.rd_iff j.1 (ht j hj) fun K => ¬ K ⊆ O
  show h ∈ Rq θ z O i ∧ _ ↔ _
  refine and_congr_right fun h1 => ?_
  rw [mem_iInter₂]
  refine forall₂_congr fun j hj => forall_congr' fun hji => not_congr ?_
  have h2 := H.rd_iff j.1 (ht i hi) fun K => ¬ K ⊆ O ∧ K ⊆ points (cw j.2)
  refine h2.trans ((hq j hj).trans ?_).symm
  have h3 := (hq i hi).1 h1
  have h4 := H.mono (S := (j.1 : ℝ)) h3.1 (by exact_mod_cast ky_le hji)
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, h4.2.trans h3.2.1, c, b⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, d, c⟩

theorem meas_Rq (hO : IsOpen O) {i : Rx} (hi : cw i.2 ≤ U) : MeasurableSet (Rq θ z O i : Set (Fld U)) :=
  N25_2.measurable_restrictField hi (meas_rq hO i)

/-- A window with a plateau of bounded energy. -/
def Wide (U : Window) (E : ℝ) (i : Rx) : Prop := cw i.2 ≤ U ∧ ∃ g, plateau (closure (points (cw i.2))) U g 1 ∧ energy (points U) g ≤ E

theorem mean_two (hm : properMean U m) : properMean U fun z => 2 * m z :=
  ⟨hm.1, hm.2.1, hm.2.2.1, InnerProductSpace.HarmonicOnNhd.const_smul (c := (2 : ℝ)) hm.2.2.2⟩

theorem mean_zero (hm : properMean U m) : properMean U 0 := ⟨hm.1, hm.2.1, hm.2.2.1, fun _ _ => InnerProductSpace.harmonicAt_const 0⟩

theorem prob_mean (hm : properMean U m) : IsProbabilityMeasure (gffLaw U m) :=
  N25_2.isProbabilityMeasure_gffLaw hm.1.2 ((N25_2.continuousOn_of_harmonic hm.2.2.2).locallyIntegrableOn U.isOpen.measurableSet)

theorem fin_two (hD : Bornology.IsBounded (points U)) (hm : properMean U m) (hz : z ∈ points U) {C E : ℝ} (hC : ∀ v ∈ points U, |m v| ≤ C)
    (hE : 0 ≤ E) (hO : IsOpen O) (t : Finset Rx) (ht : ∀ i ∈ t, Wide U E i) :
    gffLaw U m (⋃ i ∈ t, Rq θ z O i) ^ 2 ≤ ENNReal.ofReal (Real.exp (C ^ 2 * E)) * gffLaw U 0 (⋃ i ∈ t, Rq θ z O i) := by
  have ht' : ∀ i ∈ t, cw i.2 ≤ U := fun i hi => (ht i hi).1
  have hP := prob_mean (mean_two hm)
  have hdis : ∀ n : ℂ → ℝ, properMean U n → (t : Set Rx).Pairwise fun i j => AEDisjoint (gffLaw U n) (Rc θ z O t i) (Rc θ z O t j) := by
    intro n hn i hi j hj hij
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [exists_tr θ hn hz] with h ⟨γ, H⟩ ⟨h1, h2⟩
    rw [H.cell ht' hi] at h1
    rw [H.cell ht' hj] at h2
    rcases lt_trichotomy (ky i) (ky j) with h3 | h3 | h3
    · exact h2.2 i hi h3 h1.1
    · exact hij (ky_inj h3)
    · exact h1.2 j hj h3 h2.1
  have h1 := sum_two (P := gffLaw U m) (P₀ := gffLaw U 0) (P₂ := gffLaw U fun z => 2 * m z) t (B := fun i => Rc θ z O t i)
    (fun i hi => N25_2.measurable_restrictField (ht' i hi) (meas_rc hO t i)) (fun i hi => by
      obtain ⟨g, hg, hgE⟩ := (ht i hi).2
      exact loc_two hD ⟨z, hz⟩ hm.2.2.2 hC hE hg hgE (ht' i hi) (meas_rc hO t i)) (hdis 0 (mean_zero hm)) (hdis _ (mean_two hm))
  have h2 : gffLaw U m (⋃ i ∈ t, Rq θ z O i) ≤ gffLaw U m (⋃ i ∈ t, Rc θ z O t i) := by
    refine measure_mono_ae ?_
    filter_upwards [exists_tr θ hm hz] with h ⟨γ, H⟩ h3
    obtain ⟨i, hi, h4⟩ := mem_iUnion₂.1 h3
    obtain ⟨j, hj, h5⟩ := Finset.exists_min_image (t.filter fun i => h ∈ Rq θ z O i) ky ⟨i, Finset.mem_filter.2 ⟨hi, h4⟩⟩
    rw [Finset.mem_filter] at hj
    exact mem_iUnion₂.2 ⟨j, hj.1, (H.cell ht' hj.1).2 ⟨hj.2, fun k hk h6 h7 => (h5 k (Finset.mem_filter.2 ⟨hk, h7⟩)).not_gt h6⟩⟩
  have h3 : (⋃ i ∈ t, Rc θ z O t i) ⊆ (⋃ i ∈ t, Rq θ z O i : Set (Fld U)) := iUnion₂_mono fun i _ h h4 => h4.1
  exact (pow_le_pow_left₀ zero_le h2 2).trans (h1.trans (mul_le_mul_right (measure_mono h3) _))

/-- All readings outside `O` in wide windows. -/
def Al (θ : ℝ) (U : Window) (z : ℂ) (E : ℝ) (O : Set ℂ) : Set (Fld U) := ⋃ i ∈ {i | Wide U E i}, Rq θ z O i

theorem meas_Al (hO : IsOpen O) (E : ℝ) : MeasurableSet (Al θ U z E O) :=
  MeasurableSet.biUnion (to_countable _) fun _ hi => meas_Rq hO hi.1

theorem cnt_two (hD : Bornology.IsBounded (points U)) (hm : properMean U m) (hz : z ∈ points U) {C E : ℝ} (hC : ∀ v ∈ points U, |m v| ≤ C)
    (hE : 0 ≤ E) (hO : IsOpen O) :
    gffLaw U m (Al θ U z E O) ^ 2 ≤ ENNReal.ofReal (Real.exp (C ^ 2 * E)) * gffLaw U 0 (Al θ U z E O) := by
  obtain ⟨e, he⟩ := exists_surjective_nat Rx
  let t : ℕ → Finset Rx := fun n => ((Finset.range n).image e).filter (Wide U E)
  have ht : ∀ n, ∀ i ∈ t n, Wide U E i := fun n i hi => (Finset.mem_filter.1 hi).2
  have e1 : (Al θ U z E O) = ⋃ n, ⋃ i ∈ t n, Rq θ z O i := by
    ext h
    simp only [Al, mem_iUnion]
    constructor
    · rintro ⟨i, hi, h1⟩
      obtain ⟨n, rfl⟩ := he i
      exact ⟨n + 1, e n, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.self_mem_range_succ n), hi⟩, h1⟩
    · rintro ⟨n, i, hi, h1⟩
      exact ⟨i, ht n i hi, h1⟩
  have hmono : Monotone fun n => ⋃ i ∈ t n, (Rq θ z O i : Set (Fld U)) := fun a b hab =>
    biUnion_subset_biUnion_left fun i hi => Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.range_mono hab)) hi
  have h1 := tendsto_measure_iUnion_atTop (μ := gffLaw U m) hmono
  rw [← e1] at h1
  refine le_of_tendsto (((ENNReal.continuous_pow 2).tendsto _).comp h1) (.of_forall fun n => ?_)
  refine (fin_two hD hm hz hC hE hO (t n) (ht n)).trans (mul_le_mul_right (measure_mono ?_) _)
  rw [e1]
  exact subset_iUnion (fun n => ⋃ i ∈ t n, (Rq θ z O i : Set (Fld U))) n

end IGBlueprint.Lib.N39_4Fin
