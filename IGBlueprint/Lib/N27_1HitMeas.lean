import IGBlueprint.Lib.N27_1Galmarino
import IGBlueprint.Lib.N22_1ExitMeas

/-! Node 27.1 (board draft, igc-c2): **measurability of hitting stops, and RecordStop from
Galmarino** ((S-rec), measurability half).

The cap image is taken as `K a = closure (Φ a '' E')` for a countable `E'` (a dense subset of the
edge). It is closed for every ray and needs no continuity of `Φ a`. On the a.s. good set, where `Φ a`
is continuous on the compact edge `E ⊆ closure E'`, it equals `Φ a '' E`.

* `hitStop_le_iff`: for a continuous ray and closed `K a`, `hitStop ≤ t` iff `σ ≤ t` and (the
  truncation is reached by `t`, or the ray hits `K a` during `[σ, t]`);
* `measurable_hitStop_good`: on the subtype `Good` (Lib `N24_5.Good`: continuous `U, η, X`),
  `hitStop σ K T` is measurable once `σ` is and each `a ↦ Φ a w` (`w ∈ E'`) is. The hit is read at
  rational times and at the two endpoints (Lib `N29_2Seq.hits_iff`), with the random left endpoint
  read through Lib `N29_2Seq.measurable_at_time`;
* `absolute_mem_good`: freezing keeps a ray in `Good`;
* `recordStop_of_good_galm`: a stop that is measurable on `Good`, with a.s. `Good` and Galmarino, is
  a `RecordStop` for the absolute past; the witness is `{a ∈ Good | τ a ≤ t}` read at `a.absolute t`;
* `exitStop_of_good_galm`: the same, plus `τ ≤ exitTime` a.s., gives an `exitStop`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace HitMeas

open Galmarino

theorem infDist_closure_image_lt_iff {Φ : ℂ → ℂ} {E' : Set ℂ} (hEn : E'.Nonempty) {z : ℂ}
    {ε : ℝ} : Metric.infDist z (closure (Φ '' E')) < ε ↔ ∃ w ∈ E', dist z (Φ w) < ε := by
  rw [Metric.infDist_closure, Metric.infDist_lt_iff (hEn.image _)]
  constructor
  · rintro ⟨y, ⟨w, hw, rfl⟩, hy⟩
    exact ⟨w, hw, hy⟩
  · rintro ⟨w, hw, hy⟩
    exact ⟨_, ⟨w, hw, rfl⟩, hy⟩

theorem hitStop_le_iff {σ : PlaneRay → ℝ} {K : PlaneRay → Set ℂ} {T : ℝ} {a : PlaneRay}
    (hc : Continuous a.η) (hK : IsClosed (K a)) {t : ℝ} :
    hitStop σ K T a ≤ t ↔ σ a ≤ t ∧ (max (σ a) T ≤ t ∨ a ∈ N29_2Seq.hits (K a) (σ a) t) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := hitStop_mem (σ := σ) (T := T) hc hK
    refine ⟨h1.trans h, ?_⟩
    rcases h2 with hK' | hmax
    · exact Or.inr ⟨_, ⟨h1, h⟩, hK'⟩
    · left
      rw [← hmax]
      exact h
  · rintro ⟨-, hmax | ⟨u, hu, huK⟩⟩
    · exact (hitStop_le (σ := σ) (K := K) (T := T) a).trans hmax
    · exact (hitStop_le_of_mem (σ := σ) (K := K) (T := T) ⟨hu.1, Or.inl huK⟩).trans hu.2

theorem measurableSet_exists_countable {α : Type} [MeasurableSpace α] {E' : Set ℂ}
    (hE' : E'.Countable) {P : α → ℂ → Prop} (h : ∀ w ∈ E', MeasurableSet {e | P e w}) :
    MeasurableSet {e | ∃ w ∈ E', P e w} := by
  have : {e | ∃ w ∈ E', P e w} = ⋃ w ∈ E', {e | P e w} := by
    ext e
    simp
  rw [this]
  exact MeasurableSet.biUnion hE' h

/-- **The hitting stop is measurable on `Good`.** -/
theorem measurable_hitStop_good {σ : PlaneRay → ℝ}
    (hσ : Measurable fun e : N24_5.Good => σ e.1) {Φ : PlaneRay → ℂ → ℂ} {E' : Set ℂ}
    (hE' : E'.Countable) (hEn : E'.Nonempty)
    (hΦ : ∀ w ∈ E', Measurable fun e : N24_5.Good => Φ e.1 w) (T : ℝ) :
    Measurable fun e : N24_5.Good => hitStop σ (fun a => closure (Φ a '' E')) T e.1 := by
  refine measurable_of_Iic fun t => ?_
  have hset : (fun e : N24_5.Good => hitStop σ (fun a => closure (Φ a '' E')) T e.1) ⁻¹' Iic t =
      {e | σ e.1 ≤ t} ∩ ({e | max (σ e.1) T ≤ t} ∪ ⋂ m : ℕ,
        ((⋃ r : ℚ, {e : N24_5.Good | σ e.1 ≤ r ∧ (r : ℝ) ≤ t ∧
            ∃ w ∈ E', dist (e.1.η r) (Φ e.1 w) < 1 / ((m : ℝ) + 1)}) ∪
          {e : N24_5.Good | ∃ w ∈ E', dist (e.1.η (σ e.1)) (Φ e.1 w) < 1 / ((m : ℝ) + 1)}) ∪
          {e : N24_5.Good | ∃ w ∈ E', dist (e.1.η t) (Φ e.1 w) < 1 / ((m : ℝ) + 1)}) := by
    ext e
    have hc : Continuous e.1.η := e.2.2.1
    have hK : IsClosed (closure (Φ e.1 '' E')) := isClosed_closure
    have hKn : (closure (Φ e.1 '' E')).Nonempty := (hEn.image _).closure
    have hiff := hitStop_le_iff (σ := σ) (K := fun a => closure (Φ a '' E')) (T := T) hc hK
      (t := t)
    have hhits := N29_2Seq.hits_iff hK hKn hc (σ e.1) t
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_union, mem_iInter, mem_iUnion,
      mem_setOf_eq]
    rw [hiff, hhits]
    constructor
    · rintro ⟨hσt, h | h⟩
      · exact ⟨hσt, Or.inl h⟩
      · refine ⟨hσt, Or.inr fun m => ?_⟩
        obtain ⟨q, hqmem, hqd⟩ := h m
        rw [infDist_closure_image_lt_iff hEn] at hqd
        obtain ⟨hqI, hq⟩ := hqmem
        rcases hq with ⟨r, rfl⟩ | hq
        · exact Or.inl (Or.inl ⟨r, hqI.1, hqI.2, hqd⟩)
        · rcases hq with rfl | rfl
          · exact Or.inl (Or.inr hqd)
          · exact Or.inr hqd
    · rintro ⟨hσt, h | h⟩
      · exact ⟨hσt, Or.inl h⟩
      · refine ⟨hσt, Or.inr fun m => ?_⟩
        rcases h m with (⟨r, hr1, hr2, hrd⟩ | hd) | hd
        · exact ⟨r, ⟨⟨hr1, hr2⟩, Or.inl ⟨r, rfl⟩⟩, (infDist_closure_image_lt_iff hEn).2 hrd⟩
        · exact ⟨σ e.1, ⟨⟨le_rfl, hσt⟩, Or.inr (Or.inl rfl)⟩,
            (infDist_closure_image_lt_iff hEn).2 hd⟩
        · exact ⟨t, ⟨⟨hσt, le_rfl⟩, Or.inr (Or.inr rfl)⟩, (infDist_closure_image_lt_iff hEn).2 hd⟩
  rw [hset]
  have hηr : ∀ r : ℝ, Measurable fun e : N24_5.Good => e.1.η r := fun r =>
    (N24_5.measurable_rayη r).comp measurable_subtype_coe
  have hησ : Measurable fun e : N24_5.Good => e.1.η (σ e.1) :=
    N29_2Seq.measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) N24_5.measurable_rayη hσ
  refine (measurableSet_le hσ measurable_const).inter
    ((measurableSet_le (hσ.max measurable_const) measurable_const).union
      (MeasurableSet.iInter fun m => ((MeasurableSet.iUnion fun r => ?_).union ?_).union ?_))
  · exact (measurableSet_le hσ measurable_const).inter ((MeasurableSet.const _).inter
      (measurableSet_exists_countable hE' fun w hw =>
        measurableSet_lt ((hηr r).dist (hΦ w hw)) measurable_const))
  · exact measurableSet_exists_countable hE' fun w hw =>
      measurableSet_lt (hησ.dist (hΦ w hw)) measurable_const
  · exact measurableSet_exists_countable hE' fun w hw =>
      measurableSet_lt ((hηr t).dist (hΦ w hw)) measurable_const

/-- Freezing keeps a ray in `Good`. -/
theorem absolute_mem_good {a : PlaneRay} (ha : a ∈ N24_5.Good) (t : ℝ) :
    a.absolute t ∈ N24_5.Good :=
  ⟨ha.1.comp (continuous_const.min continuous_id), ha.2.1.comp (continuous_const.min continuous_id),
    ha.2.2.comp (continuous_const.min continuous_id)⟩

/-- **RecordStop from Galmarino**, for a stop measurable on `Good`. -/
theorem recordStop_of_good_galm {P : Measure PlaneRay} {τ : PlaneRay → ℝ}
    (hm : Measurable fun e : N24_5.Good => τ e.1)
    (hG : ∀ᵐ a ∂P, a ∈ N24_5.Good ∧ Galm τ a) : RecordStop P PlaneRay.absolute τ := by
  classical
  refine ⟨?_, fun t => ?_⟩
  · let τ' : PlaneRay → ℝ := fun a => if h : a ∈ N24_5.Good then τ a else 0
    have hτ' : Measurable τ' :=
      Measurable.dite (s := N24_5.Good) hm measurable_const N24_5.measurableSet_good
    refine ⟨τ', hτ', ?_⟩
    filter_upwards [hG] with a ha
    show τ a = if h : a ∈ N24_5.Good then τ a else 0
    rw [dif_pos ha.1]
  · refine ⟨(fun e : PlaneRay => e.absolute t) ⁻¹'
      (Subtype.val '' ((fun e : N24_5.Good => τ e.1) ⁻¹' Iic t)),
      MeasurableSpace.measurableSet_comap.2 ⟨_,
        MeasurableSet.subtype_image N24_5.measurableSet_good (hm measurableSet_Iic), rfl⟩, ?_⟩
    filter_upwards [hG] with a ha
    have hpd := pastDetermined_of_galm ha.2 t
    constructor
    · intro h
      exact ⟨⟨a.absolute t, absolute_mem_good ha.1 t⟩, hpd.1 h, rfl⟩
    · rintro ⟨e, he, hea⟩
      have he' : τ e.1 ≤ t := he
      rw [hea] at he'
      exact hpd.2 he'

/-- **exitStop from Galmarino.** -/
theorem exitStop_of_good_galm {U V : Window} {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ}
    (hm : Measurable fun e : N24_5.Good => τ e.1)
    (hG : ∀ᵐ a ∂J.map Prod.fst, a ∈ N24_5.Good ∧ Galm τ a)
    (hle : ∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V) : exitStop V J τ :=
  ⟨recordStop_of_good_galm hm hG, hle⟩

end HitMeas

end IGBlueprint.Lib.N27_1
