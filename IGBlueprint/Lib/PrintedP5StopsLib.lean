import IGBlueprint.Lib.PrintedP5SizeCut
import IGBlueprint.Lib.PrintedP5PassStop
import IGBlueprint.Lib.N36_3Order
import IGBlueprint.Lib.N46_1TailValue

/-!
# IG IV, Theorem 1.7, last part: reading a line from its stopped curves

A stopped curve shows the record of the line up to its own size (`recTo_stopped`).
So a smaller stopping time, and the line stopped there, are measurable functions of it
(`cutBy_stopped`). Conversely the record of a line up to a size shows every earlier stopping time;
the line stopped there is a limit of samples (`lineOf_past`). Many stopped lines together show the
record (`joinRec_stopped`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5.Stops

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.PrintedP5.PassStop (stopOf measurable_stopOf stopOf_eq)

attribute [-instance] IGBlueprint.curveTopology

/-! ### The size of a line and of a curve -/

/-- The size of a curve. -/
def len (c : Curve) : ℝ := Curve.clock c.rep 1

theorem measurable_len : Measurable len :=
  (CurveRepMeasurable.measurable_clock 1).comp CurveRepMeasurable.measurable_rep

/-- The line attains the size `s`. -/
def Hit (a : OffRay) (s : ℝ) : Prop := ∃ t : ℝ, 0 ≤ t ∧ a.size t = s

variable {a : OffRay} {s r : ℝ}

theorem hit_nonneg (h : Hit a s) : 0 ≤ s := by
  obtain ⟨t, -, rfl⟩ := h
  exact N4_3Rep.clock_nonneg _ _

theorem hit_le_one (h : Hit a s) : s ≤ 1 := by
  obtain ⟨t, -, rfl⟩ := h
  exact N46_1.clock_le_one _ _

theorem hit_below (ha : Continuous a.u) (hs : Hit a s) (hr : r ∈ Icc 0 s) : Hit a r := by
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc ht (size_cont ha t)
    (show r ∈ Icc (a.size 0) (a.size t) from ⟨(size_start ha).trans_le hr.1, hr.2⟩)
  exact ⟨x, hx.1, hxr⟩

theorem len_stopped (ha : Continuous a.u) (hs : Hit a s) : len (offStopped a s) = s :=
  (offTime_least ha hs).1.2

/-- A curve cut at the size `r`. -/
def cutAt (c : Curve) (r : ℝ) : Curve := if len c = 0 then c else c.part 0 (r / len c)

theorem measurable_cutAt : Measurable fun x : Curve × ℝ => cutAt x.1 x.2 :=
  Measurable.ite ((measurable_len.comp measurable_fst) (measurableSet_singleton 0)) measurable_fst
    (CurveMeas.measurable_part.comp (measurable_fst.prodMk
      (measurable_const.prodMk (measurable_snd.div (measurable_len.comp measurable_fst)))))

theorem measurable_cut {α : Type*} [MeasurableSpace α] {f : α → Curve} {g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => cutAt (f x) (g x) := by
  have h1 := hf.prodMk hg
  have h2 := measurable_cutAt.comp h1
  exact h2

theorem cutAt_stopped (ha : Continuous a.u) (hs : Hit a s) (hr : r ∈ Icc 0 s) :
    cutAt (offStopped a s) r = offStopped a r := by
  have hT := offTime_least ha hs
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc hT.1.1 (size_cont ha _)
    (show r ∈ Icc (a.size 0) (a.size (offTime a s)) from
      ⟨(size_start ha).trans_le hr.1, hr.2.trans_eq hT.1.2.symm⟩)
  have hl := offTime_least ha ⟨t, ht.1, htr⟩
  symm
  show a.liftedPart (offTime a r) = if a.size (offTime a s) = 0 then a.liftedPart (offTime a s)
    else (a.liftedPart (offTime a s)).part 0 (r / a.size (offTime a s))
  split_ifs with h
  · have h1 : s = 0 := hT.1.2.symm.trans h
    rw [le_antisymm hr.2 (h1.trans_le hr.1)]
  · have h1 : 0 ≤ a.size (offTime a s) := hr.1.trans (hr.2.trans_eq hT.1.2.symm)
    rw [lifted_cut ha ⟨hl.1.1, (hl.2 ⟨ht.1, htr⟩).trans ht.2⟩ (h1.lt_of_ne (Ne.symm h)), hl.1.2]

/-! ### The record of a curve -/

/-- The sample of size `q` read from a curve; nothing if the curve is shorter. -/
def recOf (c : Curve) (q : ℚ) : Option Curve :=
  if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ len c then some (cutAt c q) else none

theorem measurable_recOf (q : ℚ) : Measurable fun c => recOf c q := by
  by_cases h0 : 0 ≤ (q : ℝ)
  · have h1 : Measurable fun c : Curve => cutAt c (q : ℝ) :=
      measurable_cut (f := fun c => c) (g := fun _ => (q : ℝ)) measurable_id measurable_const
    have h2 : MeasurableSet {c : Curve | (q : ℝ) ≤ len c} :=
      measurableSet_le measurable_const measurable_len
    have h3 := N21_3.measurable_some_comp h1
    have e : (fun c => recOf c q) =
        fun c => if (q : ℝ) ≤ len c then some (cutAt c (q : ℝ)) else none := by
      funext c
      unfold recOf
      by_cases h : (q : ℝ) ≤ len c
      · rw [ite_eq_left h, ite_eq_left ⟨h0, h⟩]
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
    rw [e]
    exact Measurable.ite h2 h3 measurable_const
  · have e : (fun c => recOf c q) = fun _ => none :=
      funext fun c => ite_eq_right fun h => h0 h.1
    rw [e]
    exact measurable_const

theorem sample_none {q : ℚ} (h : ¬ Hit a q) : a.sample q = none := ite_eq_right h

theorem sample_some {q : ℚ} (h : Hit a q) : a.sample q = some (offStopped a q) := ite_eq_left h

theorem sample_eq (ha : Continuous a.u) (hs : Hit a s) {q : ℚ} (hq : (q : ℝ) ≤ s) :
    recOf (offStopped a s) q = a.sample q := by
  unfold recOf
  rw [len_stopped ha hs]
  by_cases h0 : 0 ≤ (q : ℝ)
  · rw [ite_eq_left ⟨h0, hq⟩, cutAt_stopped ha hs ⟨h0, hq⟩, sample_some (hit_below ha hs ⟨h0, hq⟩)]
  · rw [ite_eq_right fun h => h0 h.1, sample_none fun h => h0 (hit_nonneg h)]

/-- The part of a record up to the size `s`. -/
def keep (s : ℝ) (R : ℚ → Option Curve) : ℚ → Option Curve :=
  fun q => if (q : ℝ) ≤ s then R q else none

theorem measurable_keep (s : ℝ) : Measurable (keep s) := by
  refine measurable_pi_iff.2 fun q => ?_
  by_cases hq : (q : ℝ) ≤ s
  · simp only [keep, hq, ↓reduceIte]; exact measurable_pi_apply q
  · simp only [keep, hq, ↓reduceIte]; exact measurable_const

theorem keep_past {q : ℝ} (h : s ≤ q) : keep s (offPast a q) = offPast a s := by
  funext r
  unfold keep offPast
  by_cases hr : (r : ℝ) ≤ s
  · rw [ite_eq_left hr, ite_eq_left (hr.trans h), ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]

/-- A stopped curve shows the record of the line up to its own size. -/
theorem recTo_stopped (ha : Continuous a.u) (hs : Hit a s) (hr : r ≤ s) :
    keep r (recOf (offStopped a s)) = offPast a r := by
  funext q
  unfold keep offPast
  by_cases hq : (q : ℝ) ≤ r
  · rw [ite_eq_left hq, ite_eq_left hq, sample_eq ha hs (hq.trans hr)]
  · rw [ite_eq_right hq, ite_eq_right hq]

/-! ### A stopping time read from a longer curve -/

/-- Events of the record which describe the time `s` of the line `a`. -/
def Tells (C : ℝ → Set (ℚ → Option Curve)) (a : OffRay) (s : ℝ) : Prop :=
  ∀ q : ℚ, s ≤ q ↔ offPast a q ∈ C q

/-- The events for a curve: it is no longer than `t`, or its record up to `t` lies in the event. -/
def cutEvent (C : ℝ → Set (ℚ → Option Curve)) (t : ℝ) : Set Curve :=
  {c | len c ≤ t} ∪ {c | keep t (recOf c) ∈ C t}

variable {C : ℝ → Set (ℚ → Option Curve)}

theorem measurable_cutEvent (hC : ∀ t, MeasurableSet (C t)) (t : ℝ) :
    MeasurableSet (cutEvent C t) :=
  (measurableSet_le measurable_len measurable_const).union
    (((measurable_keep t).comp (measurable_pi_iff.2 measurable_recOf)) (hC t))

/-- A curve cut at the time which the events describe. -/
def cutBy (C : ℝ → Set (ℚ → Option Curve)) (c : Curve) : Curve :=
  cutAt c (stopOf (fun _ c => c) (cutEvent C) c)

theorem measurable_cutBy (hC : ∀ t, MeasurableSet (C t)) : Measurable (cutBy C) := by
  have h : Measurable (stopOf (fun _ c => c) (cutEvent C)) :=
    measurable_stopOf (fun _ => measurable_id) (measurable_cutEvent hC)
  exact measurable_cut (f := fun c => c) (g := stopOf (fun _ c => c) (cutEvent C)) measurable_id h

theorem cutBy_stopped (ha : Continuous a.u) (hs : Hit a s) (hC : Tells C a r) (h0 : 0 ≤ r)
    (hr : r ≤ s) : cutBy C (offStopped a s) = offStopped a r := by
  have e : stopOf (fun _ c => c) (cutEvent C) (offStopped a s) = r := by
    refine stopOf_eq h0 fun q => ?_
    show (len (offStopped a s) ≤ q ∨ keep q (recOf (offStopped a s)) ∈ C q) ↔ r ≤ q
    rw [len_stopped ha hs]
    rcases le_total s (q : ℝ) with h | h
    · exact iff_of_true (Or.inl h) (hr.trans h)
    · rw [recTo_stopped ha hs h, hC q]
      exact or_iff_right_of_imp fun h1 => (hC q).1 (hr.trans h1)
  unfold cutBy
  rw [e, cutAt_stopped ha hs ⟨h0, hr⟩]

/-! ### Rational numbers just below a real number -/

/-- A rational number below `t`, at a distance of at most `1 / (n + 1)`. -/
def below (n : ℕ) (t : ℝ) : ℚ := ((⌈t * (n + 1)⌉ - 1 : ℤ) : ℚ) / (n + 1)

theorem measurable_below (n : ℕ) : Measurable (below n) :=
  (Measurable.of_discrete (f := fun k : ℤ => ((k - 1 : ℤ) : ℚ) / (n + 1))).comp
    (Int.measurable_ceil.comp (measurable_id.mul_const _))

theorem below_lt (n : ℕ) (t : ℝ) : (below n t : ℝ) < t := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h := Int.ceil_lt_add_one (t * (n + 1))
  unfold below
  push_cast
  rw [div_lt_iff₀ hn]
  linarith

theorem le_below (n : ℕ) (t : ℝ) : t - 1 / (n + 1) ≤ (below n t : ℝ) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h := Int.le_ceil (t * (n + 1))
  unfold below
  push_cast
  rw [le_div_iff₀ hn, sub_mul, one_div, inv_mul_cancel₀ hn.ne']
  linarith

theorem tendsto_below (t : ℝ) : Tendsto (fun n => (below n t : ℝ)) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun n => le_below n t)
    fun n => (below_lt n t).le

/-! ### A stopped line read from the record -/

/-- The events for a record up to `q`: the time is at least `q`, or the event holds. -/
def pastEvent (C : ℝ → Set (ℚ → Option Curve)) (q t : ℝ) : Set (ℚ → Option Curve) :=
  {_R | q ≤ t} ∪ keep t ⁻¹' C t

/-- The stopping time read from the record up to `q`. -/
def timeOf (C : ℝ → Set (ℚ → Option Curve)) (q : ℝ) (R : ℚ → Option Curve) : ℝ :=
  stopOf (fun _ R => R) (pastEvent C q) R

theorem measurable_timeOf (hC : ∀ t, MeasurableSet (C t)) (q : ℝ) : Measurable (timeOf C q) :=
  measurable_stopOf (fun _ => measurable_id) fun t =>
    (MeasurableSet.const _).union (measurable_keep t (hC t))

theorem timeOf_past {q : ℝ} (hC : Tells C a r) (h0 : 0 ≤ r) (hr : r ≤ q) :
    timeOf C q (offPast a q) = r := by
  refine stopOf_eq h0 fun t => ?_
  show (q ≤ t ∨ keep t (offPast a q) ∈ C t) ↔ r ≤ t
  rcases le_total q (t : ℝ) with h | h
  · exact iff_of_true (Or.inl h) (hr.trans h)
  · rw [keep_past h, hC t]
    exact or_iff_right_of_imp fun h1 => (hC t).1 (hr.trans h1)

/-- The line stopped at the time which the events describe, read from the record up to `q` as a
limit of samples. -/
def lineOf (C : ℝ → Set (ℚ → Option Curve)) (q : ℝ) (R : ℚ → Option Curve) : Curve :=
  limUnder atTop fun n : ℕ => (R (below n (timeOf C q R))).getD default

theorem measurable_lineOf (hC : ∀ t, MeasurableSet (C t)) (q : ℝ) : Measurable (lineOf C q) := by
  have h1 : Measurable fun z : (ℚ → Option Curve) × ℚ => z.1 z.2 :=
    measurable_from_prod_countable_left fun r => measurable_pi_apply r
  have h2 : ∀ n : ℕ, Measurable fun R : ℚ → Option Curve =>
      (R (below n (timeOf C q R))).getD default := fun n =>
    (N46_2Fin.measurable_get default).comp
      (h1.comp (measurable_id.prodMk ((measurable_below n).comp (measurable_timeOf hC q))))
  exact (StronglyMeasurable.limUnder fun n => (h2 n).stronglyMeasurable).measurable

/-- The stopped line is the limit of the samples of smaller rational sizes. -/
theorem lineOf_past (ha : Continuous a.u) {q : ℝ} (hs : Hit a r) (h0 : 0 < r) (hC : Tells C a r)
    (hr : r ≤ q) : lineOf C q (offPast a q) = offStopped a r := by
  have hcut : ∀ x ∈ Icc 0 r, (offStopped a r).part 0 (x / r) = offStopped a x := fun x hx => by
    have h := cutAt_stopped ha hs hx
    unfold cutAt at h
    rwa [len_stopped ha hs, ite_eq_right h0.ne'] at h
  have hlim : Tendsto (fun n => (offStopped a r).part 0 ((below n r : ℝ) / r)) atTop
      (𝓝 (offStopped a r)) := by
    have h := ((N36_3.continuous_part0 (offStopped a r)).tendsto (r / r)).comp
      ((tendsto_below r).div_const r)
    rwa [hcut r ⟨h0.le, le_rfl⟩] at h
  unfold lineOf
  rw [timeOf_past hC h0.le hr]
  refine Tendsto.limUnder_eq (hlim.congr' ?_)
  filter_upwards [(tendsto_below r).eventually (lt_mem_nhds h0)] with n hn
  have hx : (below n r : ℝ) ∈ Icc 0 r := ⟨hn.le, (below_lt n r).le⟩
  have e : offPast a q (below n r) = some (offStopped a (below n r)) := by
    unfold offPast
    rw [ite_eq_left (hx.2.trans hr), sample_some (hit_below ha hs hx)]
  rw [e, hcut _ hx]
  rfl

/-! ### The record read from many stopped lines -/

/-- The curve `n` is long enough for the size `q`, or no curve is. -/
def Long (q : ℚ) (n : ℕ) (c : ℕ → Curve) : Prop :=
  (q : ℝ) ≤ len (c n) ∨ ∀ m, len (c m) < q

theorem exists_long (q : ℚ) (c : ℕ → Curve) : ∃ n, Long q n c := by
  by_cases h : ∃ n, (q : ℝ) ≤ len (c n)
  · exact h.imp fun n hn => Or.inl hn
  · exact ⟨0, Or.inr fun m => not_le.1 fun hm => h ⟨m, hm⟩⟩

theorem measurable_long (q : ℚ) (n : ℕ) : MeasurableSet {c | Long q n c} := by
  have h : ∀ m : ℕ, Measurable fun c : ℕ → Curve => len (c m) := fun m =>
    measurable_len.comp (measurable_pi_apply m)
  have e : {c : ℕ → Curve | Long q n c} =
      {c | (q : ℝ) ≤ len (c n)} ∪ ⋂ m, {c | len (c m) < q} := by
    ext c
    rw [mem_union, mem_iInter]
    exact Iff.rfl
  rw [e]
  exact (measurableSet_le measurable_const (h n)).union
    (MeasurableSet.iInter fun m => measurableSet_lt (h m) measurable_const)

/-- The record up to `q`, read from a sequence of curves. -/
def joinRec (q : ℝ) (c : ℕ → Curve) : ℚ → Option Curve :=
  keep q fun r => recOf (c (Nat.find (exists_long r c))) r

theorem measurable_joinRec (q : ℝ) : Measurable (joinRec q) :=
  (measurable_keep q).comp (measurable_pi_iff.2 fun r =>
    Measurable.find (f := fun n (c : ℕ → Curve) => recOf (c n) r) (p := Long r)
      (fun n => (measurable_recOf r).comp (measurable_pi_apply n)) (measurable_long r)
      (exists_long r))

theorem joinRec_stopped (ha : Continuous a.u) {T : ℕ → ℝ} (hT : ∀ n, Hit a (T n)) {q : ℝ}
    (hq : ∀ t : ℝ, 0 ≤ t → a.size t ≤ q → ∃ n, a.size t ≤ T n) :
    joinRec q (fun n => offStopped a (T n)) = offPast a q := by
  funext r
  unfold joinRec keep offPast
  by_cases hr : (r : ℝ) ≤ q
  · rw [ite_eq_left hr, ite_eq_left hr]
    rcases Nat.find_spec (exists_long r fun n => offStopped a (T n)) with h | h
    · exact sample_eq ha (hT _) (h.trans_eq (len_stopped ha (hT _)))
    · have hno : ¬ Hit a r := by
        rintro ⟨t, ht, hs⟩
        obtain ⟨n, hn⟩ := hq t ht (hs.trans_le hr)
        have h1 : len (offStopped a (T n)) < r := h n
        rw [len_stopped ha (hT n)] at h1
        exact absurd (hs.symm.trans_le hn) (not_le.2 h1)
      rw [sample_none hno]
      exact ite_eq_right fun hc => absurd hc.2 (not_le.2 (h _))
  · rw [ite_eq_right hr, ite_eq_right hr]

end IGBlueprint.PrintedP5.Stops
