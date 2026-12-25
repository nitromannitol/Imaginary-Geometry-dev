import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# 13.G, part C: the lengths of the pieces as one measure on the times of a wall

`Banks lam u a b`: countably many pieces run along one wall in disjoint time intervals `(a i, b i)`; `u i x` is the time of the bank point at distance `x`, and
`lam i` the length on this bank. `T lam u` is the sum of the lengths as a measure on the times.
`agree`: two such measures, which have the same values up to all common times, are equal, if the times of the first are dense and the second is infinite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace MoT.S13G

/-- Banks of pieces in disjoint time intervals of one wall. -/
structure Banks {ι : Type} (lam : ι → Measure ℝ) (u : ι → ℝ → ℝ) (a b : ι → ℝ) : Prop where
  time : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1
  cont : ∀ i, ContinuousOn (u i) (Ioi 0)
  mono : ∀ i, StrictMonoOn (u i) (Ioi 0)
  onto : ∀ i, u i '' Ioi 0 = Ioo (a i) (b i)
  disj : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))
  diffuse : ∀ i, diffuseSupport (Ioi 0) (lam i)
  off : ∀ i, lam i (Ioi 0)ᶜ = 0

/-- The sum of the lengths, on the times. -/
def T {ι : Type} (lam : ι → Measure ℝ) (u : ι → ℝ → ℝ) : Measure ℝ := Measure.sum fun i => ((lam i).restrict (Ioi 0)).map (u i)

/-- The times of the open banks. -/
def Times {ι : Type} (a b : ι → ℝ) : Set ℝ := ⋃ i, Ioo (a i) (b i)

namespace Banks

variable {ι : Type} {lam : ι → Measure ℝ} {u : ι → ℝ → ℝ} {a b : ι → ℝ} (h : Banks lam u a b)
include h

theorem mem (i : ι) {x : ℝ} (hx : 0 < x) : u i x ∈ Ioo (a i) (b i) := h.onto i ▸ mem_image_of_mem _ hx

theorem apply {A : Set ℝ} (hA : MeasurableSet A) : T lam u A = ∑' i, lam i (u i ⁻¹' A ∩ Ioi 0) := by
  rw [T, Measure.sum_apply _ hA]
  refine tsum_congr fun i => ?_
  rw [Measure.map_apply_of_aemeasurable ((h.cont i).aemeasurable measurableSet_Ioi) hA, Measure.restrict_apply' measurableSet_Ioi]

theorem eq_of_mem {i j : ι} {t : ℝ} (hi : t ∈ Ioo (a i) (b i)) (hj : t ∈ Ioo (a j) (b j)) : i = j := by
  by_contra hne; exact disjoint_left.1 (h.disj i j hne) hi hj

theorem univ_eq (i : ι) : lam i univ = lam i (Ioi 0) := by
  refine le_antisymm ?_ (measure_mono (subset_univ _))
  rw [← union_compl_self (Ioi (0 : ℝ))]
  exact (measure_union_le _ _).trans (by rw [h.off, add_zero])

theorem image (i : ι) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) : T lam u (u i '' B) = lam i B := by
  rw [h.apply (hm.image_of_continuousOn_injOn ((h.cont i).mono hB) ((h.mono i).injOn.mono hB)), tsum_eq_single i]
  · congr 1
    ext x
    constructor
    · rintro ⟨⟨y, hy, e⟩, hx⟩; exact (h.mono i).injOn (hB hy) hx e ▸ hy
    · exact fun hx => ⟨mem_image_of_mem _ hx, hB hx⟩
  · intro j hj
    convert measure_empty (μ := lam j) using 2
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨y, hy, e⟩, hx⟩
    exact hj (h.eq_of_mem (h.mem j hx) (e ▸ h.mem i (hB hy)))

theorem supp : T lam u (Times a b)ᶜ = 0 := by
  have hm : MeasurableSet (Times a b)ᶜ := (isOpen_iUnion fun _ => isOpen_Ioo).measurableSet.compl
  rw [h.apply hm, ENNReal.tsum_eq_zero]
  intro i
  convert measure_empty (μ := lam i) using 2
  exact eq_empty_of_forall_notMem fun x hx => hx.1 (mem_iUnion.2 ⟨i, h.mem i hx.2⟩)

theorem atom (t : ℝ) : T lam u {t} = 0 := by
  rw [h.apply (measurableSet_singleton t), ENNReal.tsum_eq_zero]
  intro i
  by_cases h0 : ∃ x, x ∈ u i ⁻¹' {t} ∩ Ioi 0
  · obtain ⟨x, hx, hx0⟩ := h0
    refine measure_mono_null (fun y hy => ?_) ((h.diffuse i).1 x)
    exact (h.mono i).injOn hy.2 hx0 ((mem_singleton_iff.1 hy.1).trans (mem_singleton_iff.1 hx).symm)
  · rw [not_exists] at h0
    rw [eq_empty_of_forall_notMem h0, measure_empty]

theorem pos {s t : ℝ} (hO : (Ioo s t ∩ Times a b).Nonempty) : 0 < T lam u (Ioo s t) := by
  obtain ⟨_, hr, hr'⟩ := hO
  obtain ⟨i, hi⟩ := mem_iUnion.1 hr'
  obtain ⟨x, hx, rfl⟩ := (h.onto i).symm ▸ hi
  rw [h.apply measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum i)
  rw [inter_comm]
  exact (h.diffuse i).2 _ inter_subset_left ((h.cont i).isOpen_inter_preimage isOpen_Ioi isOpen_Ioo) ⟨x, hx, hr⟩

/-- The length up to a time is the position on the bank of the whole chain. -/
theorem upto (i : ι) {x : ℝ} (hx : 0 < x) :
    T lam u (Iio (u i x)) = (∑' j, if a j < a i then lam j univ else 0) + lam i (Ioc 0 x) := by
  classical
  have hi := h.mem i hx
  have e : ∀ j, lam j (u j ⁻¹' Iio (u i x) ∩ Ioi 0) = (if a j < a i then lam j univ else 0) + if j = i then lam i (Ioc 0 x) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
      have h1 : u j ⁻¹' Iio (u j x) ∩ Ioi 0 = Ioo 0 x := by
        ext y; exact ⟨fun hy => ⟨hy.2, ((h.mono j).lt_iff_lt hy.2 hx).1 hy.1⟩, fun hy => ⟨((h.mono j).lt_iff_lt hy.1 hx).2 hy.2, hy.1⟩⟩
      have : NullSingletonClass (lam j) := ⟨(h.diffuse j).1⟩
      rw [h1]; exact measure_congr Ioo_ae_eq_Ioc
    · rw [ite_eq_right hj, add_zero]
      split_ifs with hlt
      · have hb : b j ≤ a i := by
          by_contra hb
          rw [not_le] at hb
          obtain ⟨t, h1, h2⟩ := exists_between (lt_min hb (h.time i).2.1)
          exact hj (h.eq_of_mem ⟨hlt.trans h1, h2.trans_le (min_le_left _ _)⟩ ⟨h1, h2.trans_le (min_le_right _ _)⟩)
        rw [h.univ_eq]
        congr 1; ext y
        exact ⟨fun hy => hy.2, fun hy => ⟨((h.mem j hy).2.trans_le hb).trans hi.1, hy⟩⟩
      · have hb : b i ≤ a j := by
          by_contra hb
          rw [not_le] at hb
          obtain ⟨t, h1, h2⟩ := exists_between (lt_min hb (h.time j).2.1)
          exact hj (h.eq_of_mem ⟨h1, h2.trans_le (min_le_right _ _)⟩ ⟨(not_lt.1 hlt).trans_lt h1, h2.trans_le (min_le_left _ _)⟩)
        convert measure_empty (μ := lam j) using 2
        refine eq_empty_of_forall_notMem fun y hy => ?_
        exact absurd (hy.1 : u j y < u i x) (not_lt.2 (hi.2.le.trans (hb.trans (h.mem j hy.2).1.le)))
  rw [h.apply measurableSet_Iio, tsum_congr e, ENNReal.tsum_add, tsum_ite_eq]

theorem total : T lam u univ = ∑' i, lam i univ := by
  rw [h.apply MeasurableSet.univ]
  exact tsum_congr fun i => by rw [preimage_univ, univ_inter, h.univ_eq]

omit h in
theorem isOpen_times : IsOpen (Times a b) := isOpen_iUnion fun _ => isOpen_Ioo

theorem times_sub : Times a b ⊆ Ioo 0 1 := iUnion_subset fun i => Ioo_subset_Ioo (h.time i).1 (h.time i).2.2

end Banks

/-! ## Agreement on the common times is enough -/

section
variable {S R : Measure ℝ} {O P : Set ℝ}

theorem rat_between (hO : IsOpen O) (hP : IsOpen P) (hP1 : P ⊆ Ioo 0 1)
    (hd : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → (Ioo s t ∩ O).Nonempty) {x t : ℝ} (hx : x ∈ P) (hxt : x < t) :
    ∃ q : ℚ, ((q : ℝ) ∈ O ∧ (q : ℝ) ∈ P) ∧ x < q ∧ (q : ℝ) < t := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hP x hx
  have h1 : x < min (min (x + ε) t) 1 := lt_min (lt_min (by linarith) hxt) (hP1 hx).2
  obtain ⟨y, ⟨h2, h3⟩, h4⟩ := hd x _ (hP1 hx).1.le h1 (min_le_right _ _)
  obtain ⟨δ, hδ, hb'⟩ := Metric.isOpen_iff.1 hO y h4
  obtain ⟨q, h5, h6⟩ := exists_rat_btwn (show y < min (y + δ) (min (min (x + ε) t) 1) from lt_min (by linarith) h3)
  have h7 := h6.trans_le (min_le_left _ _)
  have h8 := h6.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨q, ⟨hb' ?_, hb ?_⟩, h2.trans h5, h8.trans_le (min_le_right _ _)⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  · have := h8.trans_le (min_le_left _ _)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Agreement.** -/
theorem agree (hO : IsOpen O) (hP : IsOpen P) (hO1 : O ⊆ Ioo 0 1) (hP1 : P ⊆ Ioo 0 1)
    (hd : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → (Ioo s t ∩ O).Nonempty) (hS : S Oᶜ = 0) (hR : R Pᶜ = 0) (aS : ∀ t, S {t} = 0) (aR : ∀ t, R {t} = 0)
    (he : ∀ t ∈ O, t ∈ P → S (Iio t) = R (Iio t)) (fS : ∀ t ∈ O, S (Iio t) < ⊤) (tR : R univ = ⊤) : S = R := by
  have fin : ∀ t < 1, S (Iio t) < ⊤ := fun t ht => by
    obtain ⟨t', h1, h2⟩ := hd (max t 0) 1 (le_max_right _ _) (max_lt ht one_pos) le_rfl
    exact (measure_mono (Iio_subset_Iio ((le_max_left _ _).trans h1.1.le))).trans_lt (fS t' h2)
  have s1 : ∀ t, R (Iio t) ≤ S (Iio t) := fun t => by
    let Q := {q : ℚ // ((q : ℝ) ∈ O ∧ (q : ℝ) ∈ P) ∧ (q : ℝ) < t}
    have h1 : Iio t ⊆ (⋃ q : Q, Iio ((q.1 : ℚ) : ℝ)) ∪ Pᶜ := fun x hx => by
      by_cases hxP : x ∈ P
      · obtain ⟨q, h1, h2, h3⟩ := rat_between hO hP hP1 hd hxP hx
        exact Or.inl (mem_iUnion.2 ⟨⟨q, h1, h3⟩, h2⟩)
      · exact Or.inr hxP
    refine ((measure_mono h1).trans (measure_union_le _ _)).trans ?_
    have hc : Countable Q := Subtype.countable
    have hdir : Directed (· ⊆ ·) fun q : Q => Iio ((q.1 : ℚ) : ℝ) := fun p q => by
      rcases le_total p.1 q.1 with h | h
      · exact ⟨q, Iio_subset_Iio (Rat.cast_le.2 h), Subset.rfl⟩
      · exact ⟨p, Subset.rfl, Iio_subset_Iio (Rat.cast_le.2 h)⟩
    rw [hR, add_zero, hdir.measure_iUnion]
    exact iSup_le fun q => by rw [← he _ q.2.1.1 q.2.1.2]; exact measure_mono (Iio_subset_Iio q.2.2.le)
  have iic : ∀ t, R (Iic t) = R (Iio t) := fun t => by
    have : NullSingletonClass R := ⟨aR⟩
    exact (measure_congr Iio_ae_eq_Iic).symm
  have iicS : ∀ t, S (Iic t) = S (Iio t) := fun t => by
    have : NullSingletonClass S := ⟨aS⟩
    exact (measure_congr Iio_ae_eq_Iic).symm
  have s2 : ∀ t < 1, S (Iio t) = R (Iio t) := fun t ht => by
    refine le_antisymm ?_ (s1 t)
    let Q := {q : ℚ // ((q : ℝ) ∈ O ∧ (q : ℝ) ∈ P) ∧ t < (q : ℝ)}
    have hne : ∃ x ∈ P, t < x := by
      by_contra hcon
      push Not at hcon
      have h1 : (univ : Set ℝ) ⊆ Iic t ∪ Pᶜ := fun x _ => by
        by_cases hx : x ∈ P
        · exact Or.inl (hcon x hx)
        · exact Or.inr hx
      have h2 := (measure_mono h1).trans (measure_union_le (μ := R) _ _)
      rw [hR, add_zero, iic, tR] at h2
      exact absurd (h2.trans (s1 t)) (not_le.2 (fin t ht))
    obtain ⟨x, hx, hxt⟩ := hne
    obtain ⟨q₀, h1, h2, -⟩ := rat_between hO hP hP1 hd hx (lt_add_one x)
    have hq₀ : R (Iio ((q₀ : ℚ) : ℝ)) ≠ ⊤ := ((he _ h1.1 h1.2).symm.trans_lt (fS _ h1.1)).ne
    have h3 : S (Iio t) ≤ ⨅ q : Q, R (Iio ((q.1 : ℚ) : ℝ)) := le_iInf fun q => by
      rw [← he _ q.2.1.1 q.2.1.2]; exact measure_mono (Iio_subset_Iio q.2.2.le)
    refine h3.trans ?_
    have hc : Countable Q := Subtype.countable
    have hdir : Directed (· ⊇ ·) fun q : Q => Iio ((q.1 : ℚ) : ℝ) := fun p q => by
      rcases le_total p.1 q.1 with h | h
      · exact ⟨p, Subset.rfl, Iio_subset_Iio (Rat.cast_le.2 h)⟩
      · exact ⟨q, Iio_subset_Iio (Rat.cast_le.2 h), Subset.rfl⟩
    rw [← hdir.measure_iInter (fun q => measurableSet_Iio.nullMeasurableSet) ⟨⟨q₀, h1, hxt.trans h2⟩, hq₀⟩, ← iic t]
    refine ((measure_mono (t := Iic t ∪ Pᶜ) fun y hy => ?_).trans (measure_union_le _ _)).trans (by rw [hR, add_zero])
    by_cases hyP : y ∈ P
    · refine Or.inl (show y ≤ t from not_lt.1 fun hty => ?_)
      -- a common time between `t` and `y`
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hP y hyP
      have h7 : max t (y - ε / 2) < y := max_lt hty (by linarith)
      obtain ⟨z, hz1, hz2⟩ := exists_between h7
      have hzP : z ∈ P := hb (by
        have := (le_max_right _ _).trans_lt hz1
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      obtain ⟨q', h8, h9, h10⟩ := rat_between hO hP hP1 hd hzP hz2
      exact absurd (mem_iInter.1 hy ⟨q', h8, ((le_max_left _ _).trans_lt hz1).trans h9⟩) (not_lt.2 h10.le)
    · exact Or.inr hyP
  -- the two measures are equal
  have r1 : ∀ n : ℕ, S.restrict (Iio (1 - 1 / ((n : ℝ) + 1))) = R.restrict (Iio (1 - 1 / ((n : ℝ) + 1))) := fun n => by
    have hn : 1 - 1 / ((n : ℝ) + 1) < 1 := sub_lt_self _ (by positivity)
    have : IsFiniteMeasure (S.restrict (Iio (1 - 1 / ((n : ℝ) + 1)))) := ⟨by rw [Measure.restrict_apply_univ]; exact fin _ hn⟩
    refine Measure.ext_of_Iic _ _ fun x => ?_
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    rcases lt_or_ge x (1 - 1 / ((n : ℝ) + 1)) with hx | hx
    · rw [inter_eq_left.2 (show Iic x ⊆ Iio (1 - 1 / ((n : ℝ) + 1)) from fun y hy => lt_of_le_of_lt hy hx), iic, iicS, s2 x (hx.trans hn)]
    · rw [inter_eq_right.2 (show Iio (1 - 1 / ((n : ℝ) + 1)) ⊆ Iic x from fun y hy => (le_of_lt hy).trans hx), s2 _ hn]
  have r2 : S.restrict (Ici 1) = R.restrict (Ici 1) := by
    have h1 : ∀ x ∈ Ici (1 : ℝ), x ∉ Ioo (0 : ℝ) 1 := fun x hx h => not_lt.2 hx h.2
    rw [Measure.restrict_eq_zero.2 (measure_mono_null (fun x hx h => h1 x hx (hO1 h)) hS),
      Measure.restrict_eq_zero.2 (measure_mono_null (fun x hx h => h1 x hx (hP1 h)) hR)]
  refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun n : Option ℕ => n.elim (Ici 1) fun n => Iio (1 - 1 / ((n : ℝ) + 1))) ?_).2 fun n => by
    cases n
    · exact r2
    · exact r1 _
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  rcases lt_or_ge x 1 with hx | hx
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
    exact ⟨some n, show x < 1 - 1 / ((n : ℝ) + 1) by linarith⟩
  · exact ⟨none, hx⟩

end

end MoT.S13G
