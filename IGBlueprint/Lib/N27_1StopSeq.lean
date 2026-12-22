import IGBlueprint.Lib.N27_1HitMeas

/-! Node 27.1 (board draft, igc-c2): **the cap chain's stop sequence is a sequence of exitStops**
((S-rec), assembled).

The stops are iterated truncated hitting stops. At stop `σ`, the next one is the first time after `σ`
that the ray meets the cap image `closure (Ψ n (σ a, a) '' E')` or leaves the window `V`, truncated at
the deterministic time `max (σ a) T`. Here `Ψ n (s, a)` is the `n`-th cap chart read from the past
at `s` (for the chain: `value ∘ Gc (prefixRead (s, a), ·) ∘ o.f`, HullRead + Lib `N22_1.prefixRead`),
and `E'` is a countable dense subset of the inner edge. Leaving `V` is part of the hitting set, so every
stop is `≤ exitTime`.

* `infDist_union_lt_iff`, `measurable_infDist_capSet`: the distance to the hitting set is jointly
  measurable on `Good × ℂ`;
* `measurable_hitStop_good_gen`: `HitMeas.measurable_hitStop_good` for any closed, nonempty hitting
  set with jointly measurable distance;
* `stopSeq`, `stopSeq_mono`, `measurable_stopSeq`, `galm_stopSeq`, `stopSeq_le_exitTime`;
* `exitStop_stopSeq`: every stop is an `exitStop`. Inputs, a.s. under the exit law: the ray is in
  `Good`, the first stop is Galmarino and `≤ exitTime`, the cap reads are past-determined, and the ray
  is outside `V` at its exit time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace StopSeq

open Galmarino

theorem infDist_union_lt_iff {Φ : ℂ → ℂ} {E' : Set ℂ} (hEn : E'.Nonempty) {C : Set ℂ}
    (hCn : C.Nonempty) {z : ℂ} {ε : ℝ} :
    Metric.infDist z (closure (Φ '' E') ∪ C) < ε ↔
      (∃ w ∈ E', dist z (Φ w) < ε) ∨ Metric.infDist z C < ε := by
  have hne : (closure (Φ '' E') ∪ C).Nonempty := ((hEn.image _).closure).mono subset_union_left
  rw [Metric.infDist_lt_iff hne]
  constructor
  · rintro ⟨y, hy | hy, hd⟩
    · left
      rw [← HitMeas.infDist_closure_image_lt_iff hEn]
      exact (Metric.infDist_le_dist_of_mem hy).trans_lt hd
    · right
      exact (Metric.infDist_le_dist_of_mem hy).trans_lt hd
  · rintro (⟨w, hw, hd⟩ | h)
    · exact ⟨Φ w, Or.inl (subset_closure ⟨w, hw, rfl⟩), hd⟩
    · obtain ⟨y, hy, hd⟩ := (Metric.infDist_lt_iff hCn).1 h
      exact ⟨y, Or.inr hy, hd⟩

theorem measurable_infDist_capSet {Φ : N24_5.Good → ℂ → ℂ} {E' : Set ℂ} (hE' : E'.Countable)
    (hEn : E'.Nonempty) (hΦ : ∀ w ∈ E', Measurable fun e => Φ e w) {C : Set ℂ}
    (hCn : C.Nonempty) :
    Measurable fun x : N24_5.Good × ℂ => Metric.infDist x.2 (closure (Φ x.1 '' E') ∪ C) := by
  refine measurable_of_Iio fun c => ?_
  have hset : (fun x : N24_5.Good × ℂ => Metric.infDist x.2 (closure (Φ x.1 '' E') ∪ C)) ⁻¹'
      Iio c = {x | ∃ w ∈ E', dist x.2 (Φ x.1 w) < c} ∪ {x | Metric.infDist x.2 C < c} := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq]
    exact infDist_union_lt_iff hEn hCn
  rw [hset]
  exact (HitMeas.measurableSet_exists_countable hE' fun w hw =>
    measurableSet_lt (measurable_snd.dist ((hΦ w hw).comp measurable_fst)) measurable_const).union
    (measurableSet_lt ((Metric.continuous_infDist_pt C).measurable.comp measurable_snd)
      measurable_const)

/-- The hitting stop read at rational times and at the two endpoints. -/
theorem hitStop_le_iff_rat {σ : PlaneRay → ℝ} {K : PlaneRay → Set ℂ} {T : ℝ} {a : PlaneRay}
    (hc : Continuous a.η) (hKc : IsClosed (K a)) (hKn : (K a).Nonempty) (t : ℝ) :
    hitStop σ K T a ≤ t ↔ σ a ≤ t ∧ (max (σ a) T ≤ t ∨ ∀ m : ℕ,
      ((∃ r : ℚ, σ a ≤ r ∧ (r : ℝ) ≤ t ∧ Metric.infDist (a.η r) (K a) < 1 / ((m : ℝ) + 1)) ∨
        Metric.infDist (a.η (σ a)) (K a) < 1 / ((m : ℝ) + 1)) ∨
        Metric.infDist (a.η t) (K a) < 1 / ((m : ℝ) + 1)) := by
  rw [HitMeas.hitStop_le_iff (σ := σ) (K := K) (T := T) hc hKc,
    N29_2Seq.hits_iff hKc hKn hc (σ a) t]
  constructor
  · rintro ⟨hσt, h | h⟩
    · exact ⟨hσt, Or.inl h⟩
    · refine ⟨hσt, Or.inr fun m => ?_⟩
      obtain ⟨q, hqmem, hqd⟩ := h m
      obtain ⟨hqI, hq⟩ := hqmem
      rcases hq with ⟨r, hr⟩ | hq
      · subst hr
        exact Or.inl (Or.inl ⟨r, hqI.1, hqI.2, hqd⟩)
      · rcases hq with hq | hq
        · rw [hq] at hqd
          exact Or.inl (Or.inr hqd)
        · rw [show q = t from hq] at hqd
          exact Or.inr hqd
  · rintro ⟨hσt, h | h⟩
    · exact ⟨hσt, Or.inl h⟩
    · refine ⟨hσt, Or.inr fun m => ?_⟩
      rcases h m with (⟨r, hr1, hr2, hrd⟩ | hd) | hd
      · exact ⟨r, ⟨⟨hr1, hr2⟩, Or.inl ⟨r, rfl⟩⟩, hrd⟩
      · exact ⟨σ a, ⟨⟨le_rfl, hσt⟩, Or.inr (Or.inl rfl)⟩, hd⟩
      · exact ⟨t, ⟨⟨hσt, le_rfl⟩, Or.inr (Or.inr rfl)⟩, hd⟩

set_option maxHeartbeats 4000000 in
/-- **The hitting stop is measurable on `Good`**, for a closed nonempty hitting set whose distance
is jointly measurable. -/
theorem measurable_hitStop_good_gen {σ : PlaneRay → ℝ}
    (hσ : Measurable fun e : N24_5.Good => σ e.1) {K : PlaneRay → Set ℂ}
    (hKc : ∀ a, IsClosed (K a)) (hKn : ∀ a, (K a).Nonempty)
    (hD : Measurable fun x : N24_5.Good × ℂ => Metric.infDist x.2 (K x.1.1)) (T : ℝ) :
    Measurable fun e : N24_5.Good => hitStop σ K T e.1 := by
  have hηr : ∀ r : ℝ, Measurable fun e : N24_5.Good => e.1.η r := fun r =>
    (N24_5.measurable_rayη r).comp measurable_subtype_coe
  have hησ : Measurable fun e : N24_5.Good => e.1.η (σ e.1) :=
    N29_2Seq.measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) N24_5.measurable_rayη hσ
  have hDr : ∀ r : ℝ, Measurable fun e : N24_5.Good => Metric.infDist (e.1.η r) (K e.1) :=
    fun r => hD.comp (measurable_id.prodMk (hηr r))
  have hDσ : Measurable fun e : N24_5.Good => Metric.infDist (e.1.η (σ e.1)) (K e.1) :=
    hD.comp (measurable_id.prodMk hησ)
  refine measurable_of_Iic fun t => ?_
  have hset : (fun e : N24_5.Good => hitStop σ K T e.1) ⁻¹' Iic t =
      {e | σ e.1 ≤ t} ∩ ({e | max (σ e.1) T ≤ t} ∪ ⋂ m : ℕ,
        ((⋃ r : ℚ, {e : N24_5.Good | σ e.1 ≤ r} ∩ ({_e : N24_5.Good | (r : ℝ) ≤ t} ∩
            {e : N24_5.Good | Metric.infDist (e.1.η r) (K e.1) < 1 / ((m : ℝ) + 1)})) ∪
          {e : N24_5.Good | Metric.infDist (e.1.η (σ e.1)) (K e.1) < 1 / ((m : ℝ) + 1)}) ∪
          {e : N24_5.Good | Metric.infDist (e.1.η t) (K e.1) < 1 / ((m : ℝ) + 1)}) := by
    ext e
    have h := hitStop_le_iff_rat (σ := σ) (K := K) (T := T) e.2.2.1 (hKc e.1) (hKn e.1) t
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_union, mem_iInter, mem_iUnion,
      mem_setOf_eq]
    exact h
  rw [hset]
  refine (measurableSet_le hσ measurable_const).inter
    ((measurableSet_le (hσ.max measurable_const) measurable_const).union
      (MeasurableSet.iInter fun m => ((MeasurableSet.iUnion fun r => ?_).union ?_).union ?_))
  · exact (measurableSet_le hσ measurable_const).inter ((MeasurableSet.const _).inter
      (measurableSet_lt (hDr r) measurable_const))
  · exact measurableSet_lt hDσ measurable_const
  · exact measurableSet_lt (hDr t) measurable_const

/-- The `n`-th hitting set: the cap image read at the current stop, or the outside of `V`. -/
def capSet (Ψ : ℝ × PlaneRay → ℂ → ℂ) (E' : Set ℂ) (V : Window) (σ : PlaneRay → ℝ)
    (a : PlaneRay) : Set ℂ :=
  closure (Ψ (σ a, a) '' E') ∪ (points V)ᶜ

/-- **The cap chain's stop sequence.** -/
def stopSeq (σ0 : PlaneRay → ℝ) (Ψ : ℕ → ℝ × PlaneRay → ℂ → ℂ) (E' : Set ℂ) (V : Window)
    (T : ℝ) : ℕ → PlaneRay → ℝ
  | 0 => σ0
  | n + 1 => hitStop (stopSeq σ0 Ψ E' V T n) (capSet (Ψ n) E' V (stopSeq σ0 Ψ E' V T n)) T

variable {σ0 : PlaneRay → ℝ} {Ψ : ℕ → ℝ × PlaneRay → ℂ → ℂ} {E' : Set ℂ} {V : Window} {T : ℝ}

theorem stopSeq_zero : stopSeq σ0 Ψ E' V T 0 = σ0 := rfl

theorem stopSeq_succ (n : ℕ) : stopSeq σ0 Ψ E' V T (n + 1) =
    hitStop (stopSeq σ0 Ψ E' V T n) (capSet (Ψ n) E' V (stopSeq σ0 Ψ E' V T n)) T := rfl

theorem stopSeq_mono (a : PlaneRay) (n : ℕ) :
    stopSeq σ0 Ψ E' V T n a ≤ stopSeq σ0 Ψ E' V T (n + 1) a := by
  rw [stopSeq_succ]
  exact hitStop_ge a

theorem measurable_stopSeq (hσ0 : Measurable fun e : N24_5.Good => σ0 e.1)
    (hΨ : ∀ n, ∀ w ∈ E', Measurable fun x : ℝ × PlaneRay => Ψ n x w) (hE' : E'.Countable)
    (hEn : E'.Nonempty) (hVc : ((points V)ᶜ).Nonempty) :
    ∀ n, Measurable fun e : N24_5.Good => stopSeq σ0 Ψ E' V T n e.1
  | 0 => hσ0
  | n + 1 => by
    have ih := measurable_stopSeq hσ0 hΨ hE' hEn hVc n
    rw [stopSeq_succ]
    refine measurable_hitStop_good_gen ih (fun a => isClosed_closure.union V.isOpen.isClosed_compl)
      (fun a => (((hEn.image _).closure).mono subset_union_left)) ?_ T
    exact measurable_infDist_capSet (Φ := fun e w => Ψ n (stopSeq σ0 Ψ E' V T n e.1, e.1) w) hE'
      hEn (fun w hw => (hΨ n w hw).comp (ih.prodMk measurable_subtype_coe)) hVc

/-- **Galmarino along the stop sequence.** -/
theorem galm_stopSeq {a : PlaneRay} (hc : Continuous a.η) (hσ0 : Galm σ0 a)
    (hpast : ∀ n s t, s ≤ t → Ψ n (s, a.absolute t) = Ψ n (s, a)) :
    ∀ n, Galm (stopSeq σ0 Ψ E' V T n) a
  | 0 => hσ0
  | n + 1 => by
    have ih := galm_stopSeq hc hσ0 hpast n
    rw [stopSeq_succ]
    refine galm_hitStop ih (fun t ht => ?_) hc (isClosed_closure.union V.isOpen.isClosed_compl)
    unfold capSet
    rw [(ih t).1 ht, hpast n _ t ht]

theorem stopSeq_le_exitTime {a : PlaneRay} (hhit : a.η (a.exitTime V) ∉ points V)
    (h0 : σ0 a ≤ a.exitTime V) : ∀ n, stopSeq σ0 Ψ E' V T n a ≤ a.exitTime V
  | 0 => h0
  | n + 1 => by
    have ih := stopSeq_le_exitTime hhit h0 n
    rw [stopSeq_succ]
    exact hitStop_le_of_mem ⟨ih, Or.inl (Or.inr hhit)⟩

/-- **Every stop of the sequence is an exitStop.** -/
theorem exitStop_stopSeq {U : Window} {J : Measure (ExitPair U)}
    (hσ0 : Measurable fun e : N24_5.Good => σ0 e.1)
    (hΨ : ∀ n, ∀ w ∈ E', Measurable fun x : ℝ × PlaneRay => Ψ n x w) (hE' : E'.Countable)
    (hEn : E'.Nonempty) (hVc : ((points V)ᶜ).Nonempty)
    (hG : ∀ᵐ a ∂J.map Prod.fst, a ∈ N24_5.Good ∧ Galm σ0 a ∧
      ∀ n s t, s ≤ t → Ψ n (s, a.absolute t) = Ψ n (s, a))
    (hle : ∀ᵐ x ∂J, x.1.η (x.1.exitTime V) ∉ points V ∧ σ0 x.1 ≤ x.1.exitTime V) (n : ℕ) :
    exitStop V J (stopSeq σ0 Ψ E' V T n) :=
  HitMeas.exitStop_of_good_galm (measurable_stopSeq hσ0 hΨ hE' hEn hVc n)
    (hG.mono fun a ha => ⟨ha.1, galm_stopSeq ha.1.2.1 ha.2.1 ha.2.2 n⟩)
    (hle.mono fun x hx => stopSeq_le_exitTime hx.1 hx.2 n)

end StopSeq

end IGBlueprint.Lib.N27_1
