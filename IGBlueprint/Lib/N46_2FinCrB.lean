import IGBlueprint.Lib.N46_2FinCrA

/-!
# Node 46.2: the past of a label (`PastStep`)

The part of a filling path before a label is the closure of the labels which come before; the path in area is read from the areas of
the labels.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "𝕀" => unitInterval

variable {c : Curve} {z : SeedList}

theorem fin_open (h : c.cellFilling z) {i : ℕ} (hi : z i ∈ c.finiteTrace) : z i ∈ interior c.finiteTrace := by
  by_contra h1
  exact disjoint_left.1 h.2.2.2.2.1 (mem_range_self i) ⟨hi, h1⟩

theorem lab_once (h : c.cellFilling z) {i : ℕ} (hi : z i ∈ c.finiteTrace) {u : ℝ} (hu : u ∈ 𝕀) (h1 : c.run u = pt (z i)) :
    c.firstTime {pt (z i)} = u := once (h.2.2.2.2.2.1 i (fin_open h hi)) hu h1

theorem lab_run {i : ℕ} (hi : z i ∈ c.finiteTrace) : c.run (c.firstTime {pt (z i)}) = pt (z i) := (N17_2Step.firstTime_spec (c := c) (z := pt (z i)) hi).2

theorem lab_pos (h : c.cellFilling z) {i : ℕ} (hi : z i ∈ c.finiteTrace) : 0 < c.firstTime {pt (z i)} := by
  refine lt_of_le_of_ne (first_mem c _).1 fun h1 => ?_
  have h2 := lab_run hi
  rw [← h1, run_zero h] at h2
  exact OnePoint.infty_ne_coe _ h2

theorem lab_lt (h : c.cellFilling z) (h0 : ∀ i, z i ≠ 0) {i : ℕ} (hi : z i ∈ c.finiteTrace) : c.firstTime {pt (z i)} < 1 := by
  refine lt_of_le_of_ne (first_mem c _).2 fun h1 => ?_
  have h2 := lab_run hi
  rw [h1, show c.run 1 = pt 0 from h.2.1] at h2
  exact h0 i (OnePoint.coe_injective h2).symm

/-- A label is visited in each interval of times. -/
theorem lab_in (hz : DenseRange z) (h : c.cellFilling z) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ∃ j, z j ∈ c.finiteTrace ∧ c.firstTime {pt (z j)} ∈ Icc s t := by
  obtain ⟨O, hO, hne, hV, hu⟩ := piece_open h hs hst ht
  obtain ⟨j, hj⟩ := hz.exists_mem_open hO hne
  have h1 : z j ∈ c.finiteTrace := interior_subset (hV hj)
  obtain ⟨u, hu1, hu2⟩ := hu _ hj
  exact ⟨j, h1, by rw [lab_once h h1 ⟨hs.trans hu1.1, hu1.2.trans ht⟩ hu2]; exact hu1⟩

/-- Labels are visited near each time. -/
theorem lab_near (hz : DenseRange z) (h : c.cellFilling z) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (h0T : 0 < T) (hT : T ≤ 1) {N : Set ℝ}
    (hN : N ∈ 𝓝[𝕀] t) : ∃ j, z j ∈ c.finiteTrace ∧ c.firstTime {pt (z j)} ≤ T ∧ c.firstTime {pt (z j)} ∈ N := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hN
  have key : ∃ s s', 0 ≤ s ∧ s < s' ∧ s' ≤ T ∧ t - ε < s ∧ s' < t + ε := by
    rcases lt_or_eq_of_le htT with h2 | h2
    · refine ⟨t, min T (t+ε/2), ht, lt_min h2 (by linarith), min_le_left _ _, by linarith, (min_le_right _ _).trans_lt (by linarith)⟩
    · refine ⟨max 0 (t-ε/2), t, le_max_left _ _, max_lt (h2 ▸ h0T) (by linarith), htT, lt_of_lt_of_le (by linarith) (le_max_right _ _), by linarith⟩
  obtain ⟨s, s', a1, a2, a3, a4, a5⟩ := key
  obtain ⟨j, hj, hj'⟩ := lab_in hz h a1 a2 (a3.trans hT)
  refine ⟨j, hj, hj'.2.trans a3, h1 ⟨?_, first_mem c _⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hj'.1, hj'.2]

theorem pre_hull_eq (hz : DenseRange z) (h : c.cellFilling z) {T : ℝ} (h0T : 0 < T) (hT : T ≤ 1) :
    pre c T = hull z (fun j => z j ∈ c.finiteTrace ∧ c.firstTime {pt (z j)} ≤ T) := by
  refine Subset.antisymm ?_ (closure_minimal ?_ (pre_closed c T))
  · rintro _ ⟨t, ht, rfl⟩
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨j, a, b, d⟩ := lab_near hz h ht.1 ht.2 h0T hT (nhdsWithin_le_nhds ((cont_run c).continuousAt hN))
    refine ⟨pt (z j), ?_, ⟨j, ⟨a, b⟩, rfl⟩⟩
    have : c.run (c.firstTime {pt (z j)}) ∈ N := d
    rwa [lab_run a] at this
  · rintro _ ⟨j, hj, rfl⟩
    exact (mem_pre ⟨h0T.le, hT⟩).2 hj

/-! ### The past as a path -/

theorem cut_run {T : ℝ} (hT : T ∈ 𝕀) {v : ℝ} (hv : v ∈ 𝕀) : (c.part 0 T).run v = c.run (T*v) := N17_1Fin.part_run c hT hv

theorem cut_pre {T : ℝ} (hT : T ∈ 𝕀) {v : ℝ} (hv : v ∈ 𝕀) : pre (c.part 0 T) v = pre c (T*v) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨T*u, ⟨mul_nonneg hT.1 hu.1, mul_le_mul_of_nonneg_left hu.2 hT.1⟩, (cut_run hT ⟨hu.1, hu.2.trans hv.2⟩).symm⟩
  · rintro ⟨u, hu, rfl⟩
    rcases hT.1.eq_or_lt with h0 | h0
    · have : u = 0 := le_antisymm (by simpa [← h0] using hu.2) hu.1
      refine ⟨0, ⟨le_rfl, hv.1⟩, ?_⟩
      rw [cut_run hT ⟨le_rfl, zero_le_one⟩, mul_zero, this]
    · have h1 : u/T ≤ v := by rw [div_le_iff₀ h0, mul_comm]; exact hu.2
      refine ⟨u/T, ⟨div_nonneg hu.1 h0.le, h1⟩, ?_⟩
      rw [cut_run hT ⟨div_nonneg hu.1 h0.le, h1.trans hv.2⟩, mul_div_cancel₀ _ h0.ne']

theorem cut_sTime {T : ℝ} (hT : T ∈ 𝕀) {v : ℝ} (hv : v ∈ 𝕀) : (c.part 0 T).sTime v = ar c (T*v) := by
  rw [sTime_eq _ hv]; unfold ar; rw [cut_pre hT hv]

/-- The past in area, at an area reached at the time `t`. -/
theorem cut_sPath (h : c.cellFilling z) {T : ℝ} (hT : T ∈ 𝕀) {t : ℝ} (h0 : 0 < t) (h1 : t < T) : (c.part 0 T).sPath (ar c t) = c.run t := by
  have hm := ar_strict h
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have ht : t ∈ 𝕀 := ⟨h0.le, h1.le.trans hT.2⟩
  have hT0 : 0 < T := h0.trans h1
  have h2 : 0 < ar c t := by rw [← ar_zero h]; exact hm h0I ht h0
  unfold Curve.sPath
  rw [ite_eq_right (not_le.2 h2), cut_sTime hT h1I, mul_one, ite_eq_right (not_le.2 (hm ht hT h1))]
  have hq : t/T ∈ 𝕀 := ⟨div_nonneg h0.le hT0.le, (div_le_one hT0).2 h1.le⟩
  have e : {u ∈ 𝕀 | ar c t ≤ (c.part 0 T).sTime u} = Icc (t/T) 1 := by
    ext u
    have hu' : ∀ hu : u ∈ 𝕀, (ar c t ≤ (c.part 0 T).sTime u ↔ t/T ≤ u) := fun hu => by
      rw [cut_sTime hT hu, hm.le_iff_le ht ⟨mul_nonneg hT.1 hu.1, mul_le_one₀ hT.2 hu.1 hu.2⟩, div_le_iff₀ hT0, mul_comm]
    exact ⟨fun ⟨a, b⟩ => ⟨(hu' a).1 b, a.2⟩, fun a => ⟨⟨hq.1.trans a.1, a.2⟩, (hu' ⟨hq.1.trans a.1, a.2⟩).2 a.1⟩⟩
  rw [e, csInf_Icc hq.2, cut_run hT hq, mul_div_cancel₀ _ hT0.ne']

/-- Times converge if their areas do. -/
theorem time_lim (h : c.cellFilling z) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ 𝕀) {t : ℝ} (ht : t ∈ 𝕀) (hl : Tendsto (fun n => ar c (u n)) atTop (𝓝 (ar c t))) :
    Tendsto u atTop (𝓝 t) := by
  have hm := ar_strict h
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_cases h0 : 0 ≤ a
    · have haI : a ∈ 𝕀 := ⟨h0, ha.le.trans ht.2⟩
      filter_upwards [(tendsto_order.1 hl).1 _ (hm haI ht ha)] with n hn
      exact (hm.lt_iff_lt haI (hu n)).1 hn
    · exact Eventually.of_forall fun n => (not_le.1 h0).trans_le (hu n).1
  · by_cases h0 : a ≤ 1
    · have haI : a ∈ 𝕀 := ⟨ht.1.trans ha.le, h0⟩
      filter_upwards [(tendsto_order.1 hl).2 _ (hm ht haI ha)] with n hn
      exact (hm.lt_iff_lt (hu n) haI).1 hn
    · exact Eventually.of_forall fun n => (hu n).2.trans_lt (not_le.1 h0)

/-- **`PastStep`.** -/
theorem pastStep : PastStep := by
  intro c z hz h0 h i hi τ β a b
  have hT := first_mem c (pt (z i))
  have hT0 := lab_pos h hi
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have ha : ∀ k, z k ∈ c.finiteTrace → a k = ar c (τ k) := fun k hk => by
    show sphericalArea (hull z (β k)) = sphericalArea (pre c (τ k))
    rw [pre_hull_eq hz h (lab_pos h hk) (first_mem c _).2]
  have hb1 : b.sTime 1 = ar c (τ i) := by rw [show b.sTime 1 = _ from cut_sTime hT h1I, mul_one]
  refine ⟨(pre_part c hT).trans (pre_hull_eq hz h hT0 hT.2), hb1.trans (ha i hi).symm, ?_⟩
  funext t
  unfold areaPath
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht]
    unfold Curve.sPath
    rw [ite_eq_left ht]
    show b.run 0 = pole
    rw [show b.run 0 = _ from cut_run hT h0I, mul_zero, run_zero h]
  rw [ite_eq_right ht]
  by_cases ht' : a i ≤ t
  · rw [ite_eq_left ht']
    unfold Curve.sPath
    rw [ite_eq_right ht, ite_eq_left (by rw [hb1, ← ha i hi]; exact ht')]
    show b.run 1 = _
    rw [show b.run 1 = _ from cut_run hT h1I, mul_one]
    exact lab_run hi
  rw [ite_eq_right ht']
  rw [ha i hi] at ht'
  have hc := ar_cont c
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hT.1 (hc.mono (Icc_subset_Icc_right hT.2)) (show t ∈ Icc (ar c 0) (ar c (τ i)) from
    ⟨by rw [ar_zero h]; exact (not_le.1 ht).le, (not_le.1 ht').le⟩)
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun e => by rw [← e, ar_zero h] at hst; exact ht hst.ge
  have hs1 : s < τ i := lt_of_le_of_ne hs.2 fun e => by rw [e] at hst; exact ht' hst.le
  have hsI : s ∈ 𝕀 := ⟨hs.1, hs.2.trans hT.2⟩
  rw [← hst, show b.sPath (ar c s) = _ from cut_sPath h hT hs0 hs1]
  refine (Tendsto.limUnder_eq ?_).symm
  let J : ℕ → ℕ := fun n => sInf {j | β i j ∧ |a j - ar c s| < 1/((n : ℝ)+1)}
  have hJ : ∀ n, β i (J n) ∧ |a (J n) - ar c s| < 1/((n : ℝ)+1) := fun n => by
    refine Nat.sInf_mem (s := {j | β i j ∧ |a j - ar c s| < 1/((n : ℝ)+1)}) ?_
    have hp : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
    obtain ⟨j, h1, h2, h3⟩ := lab_near hz h hs.1 hs.2 hT0 hT.2 (hc s hsI (Metric.ball_mem_nhds _ hp))
    refine ⟨j, ⟨h1, h2⟩, ?_⟩
    rw [ha j h1]
    exact h3
  have h2 : Tendsto (fun n => ar c (τ (J n))) atTop (𝓝 (ar c s)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [Real.dist_eq, ← ha _ (hJ n).1.1]
    exact (hJ n).2.le
  have h3 := ((cont_run c).tendsto s).comp (time_lim h (fun n => first_mem c _) hsI h2)
  exact h3.congr fun n => lab_run (hJ n).1.1

end IGBlueprint.Lib.N46_2Fin
