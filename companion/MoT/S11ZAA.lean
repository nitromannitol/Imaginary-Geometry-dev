import MoT.Anc11Def

/-!
# 11.Za, part A: the first point where a size is attained

`scaleOf A r m` for a size `A` which is monotone, continuous from the right and small near `0`: the first point is attained
(`Good.mem`), it is positive (`Good.pos`), and it is a Borel function of the parameters (`measurable_scale`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA

open Anc

/-- What is needed of the size `A` on `(0,r)`. -/
structure Good (A : ℝ → ℝ≥0∞) (r : ℝ) : Prop where
  mono : Monotone A
  right : ∀ a, 0 < a → a < r → A a = ⨅ q : ℚ, if a < q ∧ (q : ℝ) < r then A q else ⊤
  small : ∀ a, 0 < a → a < r → A a < ⊤ → ∀ m, 0 < m → ∃ a₀ > 0, A a₀ < m

/-- The points where the size `m` is attained. -/
def pts (A : ℝ → ℝ≥0∞) (r : ℝ) (m : ℝ≥0∞) : Set ℝ := {a | 0 < a ∧ ENNReal.ofReal a < ENNReal.ofReal r ∧ A a = m}

/-- The first rational place where the size is at least `m`, in the limit. -/
def fst (A : ℝ → ℝ≥0∞) (r : ℝ) (m : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ q : ℚ, if (0 : ℝ) < q ∧ (q : ℝ) < r ∧ m ≤ A q then ENNReal.ofReal q else ⊤

/-- The size there, read from rational places. -/
def szAt (A : ℝ → ℝ≥0∞) (r : ℝ) (m : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ q : ℚ, if fst A r m < ENNReal.ofReal q ∧ (q : ℝ) < r then A q else ⊤

variable {A : ℝ → ℝ≥0∞} {r : ℝ} {m : ℝ≥0∞}

theorem fst_le (hA : Monotone A) {a : ℝ} (h0 : 0 < a) (hr : a < r) (hm : m ≤ A a) : fst A r m ≤ ENNReal.ofReal a := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨d, hd1, hd2⟩ := exists_between hc
  have hdt : d ≠ ⊤ := (hd2.trans_le le_top).ne
  have hd : a < d.toReal := (ENNReal.ofReal_lt_iff_lt_toReal h0.le hdt).1 hd1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hd hr)
  refine (iInf_le _ q).trans ?_
  rw [ite_eq_left ⟨h0.trans hq1, hq2.trans_le (min_le_right _ _), hm.trans (hA hq1.le)⟩]
  refine le_trans ?_ hd2.le
  exact (ENNReal.ofReal_le_iff_le_toReal hdt).2 (hq2.le.trans (min_le_left _ _))

theorem lt_of_ofReal {a : ℝ} (h0 : 0 < a) (h : ENNReal.ofReal a < ENNReal.ofReal r) : a < r :=
  (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).1 h

/-- If the first place has the size `m`, it is the least point. -/
theorem least (h : Good A r) (h0 : 0 < fst A r m) (h1 : fst A r m < ENNReal.ofReal r) (h2 : szAt A r m = m) :
    IsLeast (pts A r m) (fst A r m).toReal := by
  have ht : fst A r m ≠ ⊤ := (h1.trans_le le_top).ne
  have e : ENNReal.ofReal (fst A r m).toReal = fst A r m := ENNReal.ofReal_toReal ht
  have hp : 0 < (fst A r m).toReal := ENNReal.toReal_pos h0.ne' ht
  have hr : (fst A r m).toReal < r := lt_of_ofReal hp (by rwa [e])
  refine ⟨⟨hp, by rwa [e], ?_⟩, fun a ha => ?_⟩
  · rw [h.right _ hp hr]
    refine Eq.trans (iInf_congr fun q => ?_) h2
    have : (fst A r m).toReal < q ↔ fst A r m < ENNReal.ofReal q := (ENNReal.lt_ofReal_iff_toReal_lt ht).symm
    simp only [this]
  · exact ENNReal.toReal_le_of_le_ofReal ha.1.le (fst_le h.mono ha.1 (lt_of_ofReal ha.1 ha.2.1) ha.2.2.ge)

/-- If the size `m` is attained at all, then at the first place. -/
theorem attained (h : Good A r) (hm : 0 < m) (hm' : m < ⊤) (hne : (pts A r m).Nonempty) :
    0 < fst A r m ∧ fst A r m < ENNReal.ofReal r ∧ szAt A r m = m := by
  obtain ⟨a, h0, h1, h2⟩ := hne
  have hr := lt_of_ofReal h0 h1
  have hle : fst A r m ≤ ENNReal.ofReal a := fst_le h.mono h0 hr h2.ge
  have hlt : fst A r m < ENNReal.ofReal r := hle.trans_lt h1
  have hpos : 0 < fst A r m := by
    obtain ⟨a₀, ha₀, hs⟩ := h.small a h0 hr (h2 ▸ hm') m hm
    refine (ENNReal.ofReal_pos.2 ha₀).trans_le (le_iInf fun q => ?_)
    split_ifs with hq
    · refine ENNReal.ofReal_le_ofReal (le_of_lt ?_)
      by_contra hc
      exact absurd (hq.2.2.trans (h.mono (not_lt.1 hc))) (not_le.2 hs)
    · exact le_top
  refine ⟨hpos, hlt, le_antisymm ?_ ?_⟩
  · refine le_trans ?_ ((h.right a h0 hr).symm.trans h2).le
    refine le_iInf fun q => ?_
    split_ifs with hq
    · refine (iInf_le _ q).trans ?_
      rw [ite_eq_left ⟨hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (h0.trans hq.1)).2 hq.1), hq.2⟩]
    · exact le_top
  · refine le_iInf fun q => ?_
    split_ifs with hq
    · obtain ⟨p, hp⟩ := iInf_lt_iff.1 hq.1
      split_ifs at hp with hp'
      · exact hp'.2.2.trans (h.mono ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp'.1.le).1 hp).le)
      · exact absurd hp not_top_lt
    · exact le_top

/-- The first point, by a formula which is countable. -/
theorem scale_eq (h : Good A r) (hm : 0 < m) (hm' : m < ⊤) : scaleOf A (ENNReal.ofReal r) m =
    if 0 < fst A r m ∧ fst A r m < ENNReal.ofReal r ∧ szAt A r m = m then (fst A r m).toReal else 1 := by
  unfold scaleOf
  by_cases hne : (pts A r m).Nonempty
  · have ha := attained h hm hm' hne
    rw [ite_eq_left ha, ite_eq_left (show Set.Nonempty {a : ℝ | _} from hne)]
    exact (least h ha.1 ha.2.1 ha.2.2).csInf_eq
  · rw [ite_eq_right (show ¬Set.Nonempty {a : ℝ | _} from hne), ite_eq_right]
    exact fun ha => hne ⟨_, (least h ha.1 ha.2.1 ha.2.2).1⟩

theorem scale_pos (h : Good A r) (hm : 0 < m) (hm' : m < ⊤) : 0 < scaleOf A (ENNReal.ofReal r) m := by
  rw [scale_eq h hm hm']
  split_ifs with ha
  · exact ENNReal.toReal_pos ha.1.ne' (ha.2.1.trans_le le_top).ne
  · exact one_pos

/-- **The first point is a Borel function of the parameters.** -/
theorem measurable_scale {Θ : Type} [MeasurableSpace Θ] {A : Θ → ℝ → ℝ≥0∞} {r : Θ → ℝ} {m : Θ → ℝ≥0∞}
    (hA : ∀ a, Measurable fun t => A t a) (hr : Measurable r) (hm : Measurable m) (hg : ∀ t, Good (A t) (r t))
    (h0 : ∀ t, 0 < m t) (h1 : ∀ t, m t < ⊤) : Measurable fun t => scaleOf (A t) (ENNReal.ofReal (r t)) (m t) := by
  have hf : Measurable fun t => fst (A t) (r t) (m t) := Measurable.iInf fun q =>
    Measurable.ite ((MeasurableSet.const _).inter ((measurableSet_lt measurable_const hr).inter (measurableSet_le hm (hA q))))
      measurable_const measurable_const
  have hs : Measurable fun t => szAt (A t) (r t) (m t) := Measurable.iInf fun q =>
    Measurable.ite ((measurableSet_lt hf measurable_const).inter (measurableSet_lt measurable_const hr)) (hA q) measurable_const
  simp only [fun t => scale_eq (hg t) (h0 t) (h1 t)]
  exact Measurable.ite ((measurableSet_lt measurable_const hf).inter ((measurableSet_lt hf hr.ennreal_ofReal).inter
    (measurableSet_eq_fun hs hm))) hf.ennreal_toReal measurable_const

end MoT.S11ZA
