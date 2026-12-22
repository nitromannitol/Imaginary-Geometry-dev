import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N27_1HitMeas

/-! Node 28.2, the marked policy test: the first returns to an old arc of the ray are countably
many record stops, and near the contact the obstacle does not change when its times are made
rational. The law of the field is not used here. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Galmarino IGBlueprint.Lib.N27_1.HitMeas

/-- The first time from `q` on at which the ray meets its arc `[a, d]`, cut at `max q T`. -/
def gapStop (a d q T : ℝ) : PlaneRay → ℝ :=
  hitStop (fun _ => q) (fun e => e.η '' Icc a d) T

theorem meets_iff {η : ℝ → ℂ} (hc : Continuous η) {a d q t : ℝ}
    {E : Set (Icc q t × Icc a d)} (hE : Dense E) :
    (∃ u ∈ Icc q t, η u ∈ η '' Icc a d) ↔
      ∀ m : ℕ, ∃ x ∈ E, dist (η x.1) (η x.2) < 1 / ((m : ℝ) + 1) := by
  have hf : Continuous fun x : Icc q t × Icc a d => dist (η x.1) (η x.2) :=
    (hc.comp (continuous_subtype_val.comp continuous_fst)).dist
      (hc.comp (continuous_subtype_val.comp continuous_snd))
  constructor
  · rintro ⟨u, hu, v, hv, he⟩ m
    have hopen : IsOpen {x : Icc q t × Icc a d | dist (η x.1) (η x.2) < 1 / ((m : ℝ) + 1)} :=
      isOpen_lt hf continuous_const
    have hne : {x : Icc q t × Icc a d |
        dist (η x.1) (η x.2) < 1 / ((m : ℝ) + 1)}.Nonempty := by
      refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩
      show dist (η u) (η v) < _
      rw [he, dist_self]
      positivity
    obtain ⟨x, hx, hxE⟩ := hE.inter_open_nonempty _ hopen hne
    exact ⟨x, hxE, hx⟩
  · intro h
    obtain ⟨x0, -, -⟩ := h 0
    have : Nonempty (Icc q t × Icc a d) := ⟨x0⟩
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    have hz : dist (η x.1) (η x.2) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨y, -, hy⟩ := h m
      have h1 : dist (η x.1) (η x.2) ≤ dist (η y.1) (η y.2) := hx (mem_univ y)
      linarith
    exact ⟨x.1, x.1.2, x.2, x.2.2, (dist_eq_zero.1 hz).symm⟩

/-- **The first return to an old arc is a record stop.** -/
theorem recordStop_gapStop {P : Measure PlaneRay} (hc : ∀ᵐ e ∂P, Continuous e.η)
    {a d q : ℝ} (hd : d ≤ q) (T : ℝ) : RecordStop P PlaneRay.past (gapStop a d q T) := by
  have hknown : ∀ t, Known P (observed fun e : PlaneRay => e.past t)
      {e | gapStop a d q T e ≤ t} := by
    intro t
    rcases lt_or_ge t q with htq | hqt
    · refine ⟨∅, @MeasurableSet.empty _ (observed fun e : PlaneRay => e.past t),
        .of_forall fun e => ?_⟩
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      exact htq.trans_le (hitStop_ge (σ := fun _ => q) e)
    rcases le_or_gt (max q T) t with hTt | htT
    · refine ⟨univ, @MeasurableSet.univ _ (observed fun e : PlaneRay => e.past t),
        .of_forall fun e => ?_⟩
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact (hitStop_le (σ := fun _ => q) e).trans hTt
    obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense (Icc q t × Icc a d)
    let B : Set (ℝ → ℂ × ℝ × ℂ) := ⋂ m : ℕ, ⋃ x ∈ E,
      {r | dist (r x.1).2.2 (r x.2).2.2 < 1 / ((m : ℝ) + 1)}
    have hB : MeasurableSet B := by
      refine MeasurableSet.iInter fun m => MeasurableSet.biUnion hEc fun x _ => ?_
      have hr : ∀ u : ℝ, Measurable fun r : ℝ → ℂ × ℝ × ℂ => (r u).2.2 := fun u =>
        measurable_snd.comp (measurable_snd.comp (measurable_pi_apply u))
      exact measurableSet_lt ((hr _).dist (hr _)) measurable_const
    refine ⟨(fun e : PlaneRay => e.past t) ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
    filter_upwards [hc] with e he
    have hK : IsClosed (e.η '' Icc a d) := (isCompact_Icc.image he).isClosed
    have h1 := hitStop_le_iff (σ := fun _ => q) (K := fun e : PlaneRay => e.η '' Icc a d)
      (T := T) he hK (t := t)
    have hu : ∀ x : Icc q t × Icc a d, (e.past t x.1).2.2 = e.η x.1 ∧
        (e.past t x.2).2.2 = e.η x.2 := by
      intro x
      have hx1 : (x.1 : ℝ) ≤ t := x.1.2.2
      have hx2 : (x.2 : ℝ) ≤ t := (x.2.2.2.trans hd).trans hqt
      simp [PlaneRay.past, min_eq_left hx1, min_eq_left hx2]
    have h2 : e ∈ (fun e : PlaneRay => e.past t) ⁻¹' B ↔
        ∀ m : ℕ, ∃ x ∈ E, dist (e.η x.1) (e.η x.2) < 1 / ((m : ℝ) + 1) := by
      simp only [B, mem_preimage, mem_iInter, mem_iUnion, mem_setOf_eq, exists_prop, (hu _).1,
        (hu _).2]
    rw [h2, ← meets_iff he hEd]
    show hitStop _ _ T e ≤ t ↔ _
    rw [h1]
    constructor
    · rintro ⟨-, h | h⟩
      · exact absurd h (not_le.2 htT)
      · exact h
    · exact fun h => ⟨hqt, Or.inr h⟩
  refine ⟨?_, hknown⟩
  have hnull : ∀ t, NullMeasurableSet {e | gapStop a d q T e ≤ t} P := fun t =>
    N21_3.nullMeasurableSet_of_known (N21_3.measurable_past t) (hknown t)
  have h := measurable_of_Iic (δ := NullMeasurableSpace PlaneRay P) (f := gapStop a d q T) hnull
  have hnm : NullMeasurable (gapStop a d q T) P := fun B hB => h hB
  exact hnm.aemeasurable

/-- **A later contact is one of these stops.** After the closure of the loop `[u, t]` the ray
meets `[u, t]` only in `(u, d)`. If it is off `[a, d]` just before `j` and on it at `j`, then `j`
is the first return to `[a', d']` from a rational time on. -/
theorem gapStop_eq {e : PlaneRay} (hc : Continuous e.η) {c u d t S a a' d' j o : ℝ}
    (hinj : InjOn e.η (Ico c t))
    (hret : ∀ v ∈ Ioc t S, e.η v ∈ e.η '' Icc u t → e.η v ∈ e.η '' Ioo u d)
    (ha : a ∈ Ioo c u) (ha' : a' ∈ Ioo c a) (hd' : d' ∈ Ioo d t) (hj : j ∈ Ioc t S)
    (ho : o ∈ Ico u d) (hmeet : e.η o = e.η j)
    (hfree : ∀ᶠ z in 𝓝[<] j, e.η z ∉ e.η '' Icc a d) :
    ∃ q : ℚ, t < q ∧ (q : ℝ) < j ∧ ∀ T, j ≤ T → gapStop a' d' q T e = j := by
  have hud : u < d := ho.1.trans_lt ho.2
  have hK : IsClosed (e.η '' Icc a' a) := (isCompact_Icc.image hc).isClosed
  have hoff : e.η j ∉ e.η '' Icc a' a := by
    rintro ⟨x, hx, he⟩
    have h1 : x = o := hinj ⟨ha'.1.le.trans hx.1, by linarith [hx.2, ha.2, hd'.1, hd'.2]⟩
      ⟨by linarith [ha.1, ha.2, ho.1], by linarith [ho.2, hd'.1, hd'.2]⟩ (he.trans hmeet.symm)
    linarith [hx.2, ha.2, ho.1]
  have h2 : ∀ᶠ z in 𝓝[<] j, e.η z ∉ e.η '' Icc a' a :=
    nhdsWithin_le_nhds (hc.continuousAt (hK.isOpen_compl.mem_nhds hoff))
  obtain ⟨l, hl, hlj⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hj.1).1 (hfree.and h2)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hj.1 hl)
  have htq : t < q := (le_max_left _ _).trans_lt hq1
  have hlq : l < q := (le_max_right _ _).trans_lt hq1
  refine ⟨q, htq, hq2, fun T hT => ?_⟩
  refine hitStop_eq_of_first (σ := fun _ => (q : ℝ)) hq2.le ?_ ?_ (hT.trans (le_max_right _ _))
  · exact ⟨o, ⟨by linarith [ha'.2, ha.2, ho.1], by linarith [ho.2, hd'.1]⟩, hmeet⟩
  · rintro z hz hzj ⟨x, hx, he⟩
    obtain ⟨hz1, hz2⟩ := hlj ⟨hlq.trans_le hz, hzj⟩
    rcases le_total x a with hxa | hxa
    · exact hz2 ⟨x, ⟨hx.1, hxa⟩, he⟩
    rcases le_total x d with hxd | hxd
    · exact hz1 ⟨x, ⟨hxa, hxd⟩, he⟩
    · obtain ⟨y, hy, hy'⟩ := hret z ⟨htq.trans_le hz, hzj.le.trans hj.2⟩
        ⟨x, ⟨hud.le.trans hxd, hx.2.trans hd'.2.le⟩, he⟩
      exact hz1 ⟨y, ⟨ha.2.le.trans hy.1.le, hy.2.le⟩, hy'⟩

/-- **Rational times suffice.** Near the old point `η w` the obstacle made from the real times
`a, d, b` equals the one made from rational times, for every later end `j`. -/
theorem rational_history {η : ℝ → ℂ} (hc : Continuous η) {c u d t a b w : ℝ}
    (hinj : InjOn η (Ico c t)) (ha : a ∈ Ioo c u) (hb : b ∈ Ioo d t) (hw : w ∈ Ico u d) :
    ∃ r > 0, ∃ a' d' b' : ℚ, (a' : ℝ) ∈ Ioo c a ∧ (d' : ℝ) ∈ Ioo d t ∧ (b' : ℝ) ∈ Ioo (d' : ℝ) t ∧
      ∀ P ⊆ ball (η w) r, ∀ j, t ≤ j →
        (η '' Icc a d ∪ η '' Icc b j) ∩ P = (η '' Icc a' d' ∪ η '' Icc b' j) ∩ P := by
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn ha.1
  obtain ⟨d', hd1, hd2⟩ := exists_rat_btwn (hb.1.trans hb.2)
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn hd2
  let F : Set ℂ := η '' (Icc (a' : ℝ) a ∪ Icc d d' ∪ Icc (min b b') (max b b'))
  have hF : IsClosed F :=
    (((isCompact_Icc.union isCompact_Icc).union isCompact_Icc).image hc).isClosed
  have hmin : d < min b b' := lt_min hb.1 (hd1.trans hb1)
  have hmax : max b b' < t := max_lt hb.2 hb2
  have hwF : η w ∉ F := by
    rintro ⟨x, hx, he⟩
    have hxt : x ∈ Ico c t := by
      rcases hx with (hx | hx) | hx
      · exact ⟨ha1.le.trans hx.1, by linarith [hx.2, ha.2, hw.1, hw.2, hb.1, hb.2]⟩
      · exact ⟨by linarith [hx.1, ha.1, ha.2, hw.1, hw.2], hx.2.trans_lt hd2⟩
      · exact ⟨by linarith [hx.1, ha.1, ha.2, hw.1, hw.2], hx.2.trans_lt hmax⟩
    have hxw : x = w := hinj hxt ⟨by linarith [ha.1, ha.2, hw.1], by linarith [hw.2, hb.1, hb.2]⟩ he
    rcases hx with (hx | hx) | hx
    · linarith [hx.2, ha.2, hw.1]
    · linarith [hx.1, hw.2]
    · linarith [hx.1, hw.2]
  obtain ⟨r, hr, hrF⟩ := Metric.isOpen_iff.1 hF.isOpen_compl (η w) hwF
  refine ⟨r, hr, a', d', b', ⟨ha1, ha2⟩, ⟨hd1, hd2⟩, ⟨hb1, hb2⟩, fun P hP j _ => ?_⟩
  ext z
  refine and_congr_left fun hz => ?_
  have hzF : z ∉ F := hrF (hP hz)
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨x, ⟨ha2.le.trans hx.1, hx.2.trans hd1.le⟩, rfl⟩
    · rcases le_total (b' : ℝ) x with h | h
      · exact Or.inr ⟨x, ⟨h, hx.2⟩, rfl⟩
      · exact absurd ⟨x, Or.inr ⟨(min_le_left _ _).trans hx.1, h.trans (le_max_right _ _)⟩, rfl⟩ hzF
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rcases le_total x a with h | h
      · exact absurd ⟨x, Or.inl (Or.inl ⟨hx.1, h⟩), rfl⟩ hzF
      rcases le_total x d with h' | h'
      · exact Or.inl ⟨x, ⟨h, h'⟩, rfl⟩
      · exact absurd ⟨x, Or.inl (Or.inr ⟨h', hx.2⟩), rfl⟩ hzF
    · rcases le_total b x with h | h
      · exact Or.inr ⟨x, ⟨h, hx.2⟩, rfl⟩
      · exact absurd ⟨x, Or.inr ⟨(min_le_right _ _).trans hx.1, h.trans (le_max_left _ _)⟩, rfl⟩ hzF

end IGBlueprint.Lib.N28_2
