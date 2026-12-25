import IGBlueprint.Lib.PrintedP5Record
import IGBlueprint.Lib.PrintedP5Stops
import IGBlueprint.Lib.PrintedP5Near
import IGBlueprint.Lib.PrintedP5HeightRead

/-!
# Theorem 1.7 of Imaginary Geometry IV: a whole line is a record which is seen in a window

A line which is reached by line stops of its own, through every size, is rebuilt from the stopped lines
(`joinRec_stopped`). So the record of the whole line, with the part of its closure which lies in the domain,
is a `SeenRecord` as soon as each stopped line is one (`seenRecord_line`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_2Fin IGBlueprint.PrintedP5.Stops

/-- A line stopped at a size which it has lies on the closure of its whole record. -/
theorem wholeSeen_subset {a : OffRay} (ha : Arcy a) {s : ℝ} (hs : Hit a s) :
    offSet (offStopped a s) ⊆ offWhole a.sample := by
  obtain ⟨t, ht, rfl⟩ := hs
  have h1 : a.size t < a.size (t + 1) := size_lt ha ht (lt_add_one t)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
  have h0 : 0 ≤ a.size t := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, size_start ha.1]
    · exact (size_start ha.1).symm.le.trans (size_lt ha le_rfl h).le
  have hq : Hit a q := hit_below ha.1 (s := a.size (t + 1)) ⟨t + 1, by linarith, rfl⟩
    ⟨h0.trans hq1.le, hq2.le⟩
  have hm := (offTime_least ha.1 hq).1
  have htq : t ≤ offTime a q := by
    by_contra h
    exact absurd (hm.2.symm.trans_lt (size_lt ha hm.1 (not_le.1 h))) (not_lt.2 hq1.le)
  have hsub : offSet (offStopped a (a.size t)) ⊆ offSet (offStopped a q) := by
    rw [offSet_stopped ha.1, offSet_stopped ha.1, offTime_size ha ht]
    exact image_mono (Icc_subset_Icc_right htq)
  refine hsub.trans fun z hz => subset_closure ?_
  exact mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨_, sample_some hq, hz⟩⟩

/-- The window which is left when the closure of a record is taken out is read from the record. -/
private theorem wholeSeen_window (U : Window) :
    Measurable fun R : ℚ → Option Curve => win (points U \ (points U ∩ offWhole R)) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨G, hG, rfl⟩
  have hO : IsOpen (G ∩ points U) := hG.inter U.isOpen
  have hm : MeasurableSet {c : Curve | ¬ Disjoint (offSet c) (G ∩ points U)} := by
    have h := (measurableSet_away hO isOpen_empty).compl
    simpa only [sdiff_empty, compl_ofPred] using h
  have hq : ∀ q : ℚ, MeasurableSet
      {R : ℚ → Option Curve | R q ∈ some '' {c : Curve | ¬ Disjoint (offSet c) (G ∩ points U)}} :=
    fun q => measurable_pi_apply q
      (MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, hm, rfl⟩))
  have e : (fun R : ℚ → Option Curve => win (points U \ (points U ∩ offWhole R))) ⁻¹'
      {W : Window | (G \ points W).Nonempty} =
      {_R | (G \ points U).Nonempty} ∪
        ⋃ q : ℚ, {R | R q ∈ some '' {c : Curve | ¬ Disjoint (offSet c) (G ∩ points U)}} := by
    ext R
    have e1 : interior (points U \ (points U ∩ offWhole R)) = points U \ offWhole R := by
      rw [sdiff_self_inter]
      exact (U.isOpen.sdiff isClosed_closure).interior_eq
    show (G \ interior (points U \ (points U ∩ offWhole R))).Nonempty ↔ _
    rw [e1, mem_union, mem_iUnion]
    constructor
    · rintro ⟨z, hz, hzc⟩
      by_cases hzU : z ∈ points U
      · have hzR : z ∈ offWhole R := by
          by_contra h
          exact hzc ⟨hzU, h⟩
        obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hzR _ hO ⟨hz, hzU⟩
        obtain ⟨q, hy⟩ := mem_iUnion.1 hy
        obtain ⟨c, hc, hy⟩ := mem_iUnion₂.1 hy
        exact Or.inr ⟨q, c, not_disjoint_iff.2 ⟨y, hy, hyO⟩, (Option.mem_def.1 hc).symm⟩
      · exact Or.inl ⟨z, hz, hzU⟩
    · rintro (⟨z, hz, hzU⟩ | ⟨q, c, hc, hcq⟩)
      · exact ⟨z, hz, fun h => hzU h.1⟩
      · obtain ⟨y, hy, hyG, -⟩ := not_disjoint_iff.1 hc
        exact ⟨y, hyG, fun h => h.2 (subset_closure
          (mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨c, hcq.symm, hy⟩⟩))⟩
  rw [e]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion hq)

/-- Whether the closure of a record misses the complement of a window is read from the record. -/
private theorem wholeSeen_away (U W : Window) : MeasurableSet
    {R : ℚ → Option Curve | Disjoint (points U ∩ offWhole R) (points U \ points W)} := by
  obtain ⟨F, hF, -, hFU', -⟩ := U.isOpen.exists_iUnion_isClosed
  have hFU : ⋃ n, F n = points U := hFU'
  set K : ℕ × ℕ → Set ℂ := fun i => (F i.1 ∩ Metric.closedBall 0 i.2) \ points W with hK
  have hKc : ∀ i, IsCompact (K i) := fun i =>
    ((isCompact_closedBall _ _).inter_left (hF i.1)).diff W.isOpen
  have hcover : points U \ points W = ⋃ i, K i := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨hzU, hzW⟩
      rw [← hFU] at hzU
      obtain ⟨n, hn⟩ := mem_iUnion.1 hzU
      obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
      exact ⟨(n, m), ⟨hn, mem_closedBall_zero_iff.2 hm⟩, hzW⟩
    · rintro ⟨i, ⟨hzF, -⟩, hzW⟩
      exact ⟨hFU ▸ mem_iUnion.2 ⟨i.1, hzF⟩, hzW⟩
  have hsub : ∀ i, K i ⊆ points U := fun i z hz => hFU ▸ mem_iUnion.2 ⟨i.1, hz.1.1⟩
  have key : ∀ (R : ℚ → Option Curve) i, Disjoint (offWhole R) (K i) ↔ ∃ m : ℕ, ∀ q : ℚ,
      R q ∉ some '' {c : Curve | ¬ Disjoint (offSet c) (Metric.thickening (1 / ((m : ℝ) + 1)) (K i))} := by
    intro R i
    constructor
    · intro h
      obtain ⟨d, hd, h1⟩ := (hKc i).exists_thickening_subset_open
        (isClosed_closure (s := ⋃ q : ℚ, ⋃ c ∈ R q, offSet c)).isOpen_compl
        fun z hz hz' => Set.disjoint_left.1 h hz' hz
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
      refine ⟨m, fun q => ?_⟩
      rintro ⟨c, hc, hcq⟩
      obtain ⟨y, hy, hyt⟩ := not_disjoint_iff.1 hc
      exact h1 (Metric.thickening_mono hm.le _ hyt) (subset_closure
        (mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨c, hcq.symm, hy⟩⟩))
    · rintro ⟨m, hm⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have h1 : Disjoint (⋃ q : ℚ, ⋃ c ∈ R q, offSet c)
          (Metric.thickening (1 / ((m : ℝ) + 1)) (K i)) := by
        refine Set.disjoint_left.2 fun y hy hyt => ?_
        obtain ⟨q, hy⟩ := mem_iUnion.1 hy
        obtain ⟨c, hc, hy⟩ := mem_iUnion₂.1 hy
        exact hm q ⟨c, not_disjoint_iff.2 ⟨y, hy, hyt⟩, (Option.mem_def.1 hc).symm⟩
      exact (h1.closure_left Metric.isOpen_thickening).mono_right (Metric.self_subset_thickening hpos _)
  have e : {R : ℚ → Option Curve | Disjoint (points U ∩ offWhole R) (points U \ points W)} =
      ⋂ i, ⋃ m : ℕ, ⋂ q : ℚ, {R : ℚ → Option Curve | R q ∈ some ''
        {c : Curve | ¬ Disjoint (offSet c) (Metric.thickening (1 / ((m : ℝ) + 1)) (K i))}}ᶜ := by
    ext R
    have e1 : Disjoint (points U ∩ offWhole R) (points U \ points W) ↔ ∀ i, Disjoint (offWhole R) (K i) := by
      rw [hcover, disjoint_iUnion_right]
      refine forall_congr' fun i => ⟨fun h => ?_, fun h => h.mono_left inter_subset_right⟩
      exact Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 h ⟨hsub i hz', hz⟩ hz'
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_compl_iff, e1, key]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
    MeasurableSet.compl ?_
  have hm : MeasurableSet
      {c : Curve | ¬ Disjoint (offSet c) (Metric.thickening (1 / ((m : ℝ) + 1)) (K i))} := by
    have h := (measurableSet_away (Metric.isOpen_thickening (δ := 1 / ((m : ℝ) + 1)) (E := K i))
      isOpen_empty).compl
    simpa only [sdiff_empty, compl_ofPred] using h
  exact measurable_pi_apply q (MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, hm, rfl⟩))

/-- **The whole line is a record which is seen in a window**, with the part of its closure in the domain. -/
theorem seenRecord_whole {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {u : ℂ} (_hu : Complex.exp u ∈ points b.U) {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {T : ℕ → Fld b.U → ℝ} (hT : ∀ n, LineStop b F (T n))
    (he : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f) :
    ∃ G : Set (Fld b.U), SeenRecord b (fun f => (F f).sample) (fun R => points b.U ∩ offWhole R) G := by
  have h := fun n => seenRecord_line hb hp hk hF (hT n).1 (hT n).2
  choose G R hc using h
  have hgood : ∀ᵐ f ∂b.law, (∀ n, f ∈ G n) ∧ Arcy (F f) ∧ (∀ n, Hit (F f) (T n f)) ∧
      ∀ t : ℝ, 0 ≤ t → ∃ n, (F f).size t ≤ T n f := by
    filter_upwards [ae_all_iff.2 fun n => (R n).ae, line_good hF, ae_all_iff.2 fun n => (hT n).2, he]
      with f h1 h2 h3 h4
    exact ⟨h1, h2.1, fun n => (h3 n).2, fun t ht => (h4 t ht).exists⟩
  have hjoin : ∀ f : Fld b.U, Arcy (F f) → (∀ n, Hit (F f) (T n f)) →
      (∀ t : ℝ, 0 ≤ t → ∃ n, (F f).size t ≤ T n f) →
      (F f).sample = joinRec 1 fun n => offStopped (F f) (T n f) := by
    intro f ha hh hpass
    rw [joinRec_stopped ha.1 hh fun t ht _ => hpass t ht, offPast_eq_sample (F f) le_rfl]
  have hsub : ∀ f, (∀ n, f ∈ G n) → Arcy (F f) → (∀ n, Hit (F f) (T n f)) → ∀ n,
      offSet (offStopped (F f) (T n f)) ⊆ points b.U ∩ offWhole (F f).sample :=
    fun f hG ha hh n => subset_inter ((R n).sub (hG n)) (wholeSeen_subset ha (hh n))
  refine ⟨{f | (∀ n, f ∈ G n) ∧ Arcy (F f) ∧ (∀ n, Hit (F f) (T n f)) ∧
    ∀ t : ℝ, 0 ≤ t → ∃ n, (F f).size t ≤ T n f}, ?_⟩
  refine
    { meas := ?_
      window := wholeSeen_window b.U
      away := fun W => wholeSeen_away b.U W
      ae := hgood
      wall := fun f _ => ?_
      nonempty := fun f hf => ?_
      allowed := fun f hf => ?_
      read := fun W hW f hf f' hf' e hd => ?_ }
  · refine ((measurable_joinRec 1).comp_aemeasurable (aemeasurable_pi_iff.2 fun n => (R n).meas)).congr ?_
    exact hgood.mono fun f hf => (hjoin f hf.2.1 hf.2.2.1 hf.2.2.2).symm
  · have e1 : points (win (points b.U \ (points b.U ∩ offWhole (F f).sample))) =
        points b.U \ offWhole (F f).sample := by
      rw [sdiff_self_inter]
      exact (b.U.isOpen.sdiff isClosed_closure).interior_eq
    show points b.U \ points (win (points b.U \ (points b.U ∩ offWhole (F f).sample))) =
      points b.U ∩ offWhole (F f).sample
    rw [e1, sdiff_sdiff_right_self]
  · exact ((R 0).nonempty f (hf.1 0)).mono (hsub f hf.1 hf.2.1 hf.2.2.1 0)
  · refine ⟨fun z hz => (interior_subset hz).1, fun hU => N26_1Fin.adm_mono (((R 0).allowed f (hf.1 0)).2 hU) ?_⟩
    exact interior_mono (sdiff_subset_sdiff_right (hsub f hf.1 hf.2.1 hf.2.2.1 0))
  · have hn : ∀ n, offStopped (F f') (T n f') = offStopped (F f) (T n f) := fun n =>
      (R n).read W hW f (hf.1 n) f' (hf'.1 n) e (hd.mono_left (hsub f hf.1 hf.2.1 hf.2.2.1 n))
    show (F f').sample = (F f).sample
    rw [hjoin f hf.2.1 hf.2.2.1 hf.2.2.2, hjoin f' hf'.2.1 hf'.2.2.1 hf'.2.2.2]
    exact congrArg (joinRec 1) (funext hn)

end IGBlueprint.PrintedP5
