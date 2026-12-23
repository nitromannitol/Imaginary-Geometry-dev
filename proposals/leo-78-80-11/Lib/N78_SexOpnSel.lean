import IGBlueprint.Lib.N78_SexOpnRet
import IGBlueprint.Lib.N77_5RayMeas

/-!
# 78.1, `OpenPointStep`: the last repeat, and the first repeat after a time

`Rep f x`: the path `f` is at the time `x` where it was before. `lastRep s f` is the point of the last repeat before `s`, `firstRep q t f`
the point of the first repeat between `q` and `t` (`0` if there is none). Both are universally measurable (`aem_last`, `aem_first`), and so are the
sets of paths which come back to such a point (`null_back`).
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_SexOpn

open IGBlueprint IGBlueprint.Lib

/-- A repeat. -/
def Rep (f : ℝ → ℂ) (x : ℝ) : Prop := ∃ u < x, f u = f x

/-- The repeats in a window. -/
def win (J : Set ℝ) (f : ℝ → ℂ) : Set ℝ := {x ∈ J | Rep f x}

open Classical in
/-- The point at the time `T f`, if there is a repeat in the window and `T f < t`. -/
def pick (J : Set ℝ) (t : ℝ) (T : Set ℝ → ℝ) (f : C(ℝ, ℂ)) : ℂ :=
  if (win J f).Nonempty ∧ T (win J f) < t then f (T (win J f)) else 0

/-- The point of the last repeat before `s`. -/
def lastRep (s : ℝ) : C(ℝ, ℂ) → ℂ := pick (Iio s) s sSup

/-- The point of the first repeat between `q` and `t`. -/
def firstRep (q t : ℝ) : C(ℝ, ℂ) → ℂ := pick (Ioo q t) t sInf

variable {μ : Measure C(ℝ, ℂ)} [IsFiniteMeasure μ]

theorem null_win {J : Set ℝ} (hJ : MeasurableSet J) : NullMeasurableSet {f : C(ℝ, ℂ) | (win J f).Nonempty} μ := by
  have hT : MeasurableSet {q : C(ℝ, ℂ) × (ℝ × ℝ) | q.2.1 ∈ J ∧ q.2.2 < q.2.1 ∧ q.1 q.2.2 = q.1 q.2.1} := by
    have h1 : Continuous fun q : C(ℝ, ℂ) × (ℝ × ℝ) => q.1 q.2.2 := by fun_prop
    have h2 : Continuous fun q : C(ℝ, ℂ) × (ℝ × ℝ) => q.1 q.2.1 := by fun_prop
    exact (measurable_snd.fst hJ).inter ((measurableSet_lt measurable_snd.snd measurable_snd.fst).inter
      (measurableSet_eq_fun h1.measurable h2.measurable))
  have := N36_3.nullMeasurableSet_of_analytic μ (hT.analyticSet_image measurable_fst)
  convert this using 1
  ext f
  constructor
  · rintro ⟨x, hx, u, hu, h⟩
    exact ⟨(f, (x, u)), ⟨hx, hu, h⟩, rfl⟩
  · rintro ⟨⟨f', x, u⟩, ⟨hx, hu, h⟩, rfl⟩
    exact ⟨x, hx, u, hu, h⟩

theorem aem_sup {J : Set ℝ} (hJ : MeasurableSet J) (hb : BddAbove J) : AEMeasurable (fun f : C(ℝ, ℂ) => sSup (win J f)) μ := by
  refine NullMeasurable.aemeasurable (measurable_of_Ioi (δ := NullMeasurableSpace C(ℝ, ℂ) μ) fun c => ?_)
  have h1 := null_win (μ := μ) hJ
  have h2 := null_win (μ := μ) (hJ.inter (measurableSet_Ioi (a := c)))
  have e : (fun f : C(ℝ, ℂ) => sSup (win J f)) ⁻¹' Ioi c =
      {f : C(ℝ, ℂ) | (win (J ∩ Ioi c) f).Nonempty} ∪ ({f : C(ℝ, ℂ) | (win J f).Nonempty}ᶜ ∩ {_f | c < 0}) := by
    ext f
    have hbf : BddAbove (win J f) := hb.mono fun x hx => hx.1
    constructor
    · intro (h : c < sSup (win J f))
      by_cases hn : (win J f).Nonempty
      · obtain ⟨x, hx, hc⟩ := exists_lt_of_lt_csSup hn h
        exact Or.inl ⟨x, ⟨hx.1, hc⟩, hx.2⟩
      · rw [not_nonempty_iff_eq_empty.1 hn, Real.sSup_empty] at h
        exact Or.inr ⟨hn, h⟩
    · rintro (⟨x, ⟨hx, hc⟩, hr⟩ | ⟨hn, h⟩)
      · exact (mem_Ioi.1 hc).trans_le (le_csSup hbf ⟨hx, hr⟩)
      · change c < sSup (win J f)
        rw [not_nonempty_iff_eq_empty.1 hn, Real.sSup_empty]; exact h
  exact (congrArg (fun S => NullMeasurableSet S μ) e).mpr (h2.union (h1.compl.inter (MeasurableSet.const _).nullMeasurableSet))

theorem aem_inf {J : Set ℝ} (hJ : MeasurableSet J) (hb : BddBelow J) : AEMeasurable (fun f : C(ℝ, ℂ) => sInf (win J f)) μ := by
  refine NullMeasurable.aemeasurable (measurable_of_Iio (δ := NullMeasurableSpace C(ℝ, ℂ) μ) fun c => ?_)
  have h1 := null_win (μ := μ) hJ
  have h2 := null_win (μ := μ) (hJ.inter (measurableSet_Iio (a := c)))
  have e : (fun f : C(ℝ, ℂ) => sInf (win J f)) ⁻¹' Iio c =
      {f : C(ℝ, ℂ) | (win (J ∩ Iio c) f).Nonempty} ∪ ({f : C(ℝ, ℂ) | (win J f).Nonempty}ᶜ ∩ {_f | 0 < c}) := by
    ext f
    have hbf : BddBelow (win J f) := hb.mono fun x hx => hx.1
    constructor
    · intro (h : sInf (win J f) < c)
      by_cases hn : (win J f).Nonempty
      · obtain ⟨x, hx, hc⟩ := exists_lt_of_csInf_lt hn h
        exact Or.inl ⟨x, ⟨hx.1, hc⟩, hx.2⟩
      · rw [not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty] at h
        exact Or.inr ⟨hn, h⟩
    · rintro (⟨x, ⟨hx, hc⟩, hr⟩ | ⟨hn, h⟩)
      · exact (csInf_le hbf ⟨hx, hr⟩).trans_lt (mem_Iio.1 hc)
      · change sInf (win J f) < c
        rw [not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty]; exact h
  exact (congrArg (fun S => NullMeasurableSet S μ) e).mpr (h2.union (h1.compl.inter (MeasurableSet.const _).nullMeasurableSet))

theorem aem_pick {J : Set ℝ} (hJ : MeasurableSet J) (t : ℝ) {T : Set ℝ → ℝ}
    (hT : AEMeasurable (fun f : C(ℝ, ℂ) => T (win J f)) μ) : AEMeasurable (pick J t T) μ := by
  have hv : AEMeasurable (fun f : C(ℝ, ℂ) => f (T (win J f))) μ := by
    have h1 : Continuous fun q : C(ℝ, ℂ) × ℝ => q.1 q.2 := by fun_prop
    exact h1.measurable.comp_aemeasurable (aemeasurable_id.prodMk hT)
  have hs : NullMeasurableSet {f : C(ℝ, ℂ) | (win J f).Nonempty ∧ T (win J f) < t} μ :=
    (null_win hJ).inter (hT.nullMeasurableSet_preimage measurableSet_Iio)
  refine NullMeasurable.aemeasurable fun B hB => ?_
  have e : pick J t T ⁻¹' B = ({f : C(ℝ, ℂ) | (win J f).Nonempty ∧ T (win J f) < t} ∩ (fun f : C(ℝ, ℂ) => f (T (win J f))) ⁻¹' B) ∪
      ({f : C(ℝ, ℂ) | (win J f).Nonempty ∧ T (win J f) < t}ᶜ ∩ {_f | (0 : ℂ) ∈ B}) := by
    ext f
    by_cases h : (win J f).Nonempty ∧ T (win J f) < t
    · simp [pick, h.1, h.2]
    · have : pick J t T f = 0 := ite_eq_right h
      simp only [mem_preimage, this, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, h, not_false_eq_true, true_and,
        false_and, false_or]
  exact (congrArg (fun S => NullMeasurableSet S μ) e).mpr ((hs.inter (hv.nullMeasurableSet_preimage hB)).union
    (hs.compl.inter (MeasurableSet.const _).nullMeasurableSet))

theorem aem_last (s : ℝ) : AEMeasurable (lastRep s) μ :=
  aem_pick measurableSet_Iio s (aem_sup measurableSet_Iio bddAbove_Iio)

theorem aem_first (q t : ℝ) : AEMeasurable (firstRep q t) μ :=
  aem_pick measurableSet_Ioo t (aem_inf measurableSet_Ioo bddBelow_Ioo)

/-- A window up to `t` is the same for the path stopped at `t`. -/
theorem win_stop {J : Set ℝ} {t : ℝ} (hJ : ∀ x ∈ J, x < t) (f : C(ℝ, ℂ)) : win J (stop t f) = win J f := by
  ext x
  refine and_congr_right fun hx => ?_
  have hxt := (hJ x hx).le
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [stop_le f hxt, stop_le f (hu.le.trans hxt)]

theorem pick_stop {J : Set ℝ} {t : ℝ} (hJ : ∀ x ∈ J, x < t) (T : Set ℝ → ℝ) (f : C(ℝ, ℂ)) :
    pick J t T (stop t f) = pick J t T f := by
  unfold pick
  rw [win_stop hJ]
  split_ifs with h
  · exact stop_le f h.2.le
  · rfl

theorem pick_old {J : Set ℝ} (t : ℝ) (T : Set ℝ → ℝ) (f : C(ℝ, ℂ)) : pick J t T f = 0 ∨ ∃ r < t, pick J t T f = f r := by
  unfold pick
  split_ifs with h
  · exact Or.inr ⟨_, h.2, rfl⟩
  · exact Or.inl rfl

/-- The paths which come back to the point `Φ f` after the time `t`. -/
def Back (Φ : C(ℝ, ℂ) → ℂ) (t : ℝ) : Set C(ℝ, ℂ) := {f | Φ f ≠ 0 ∧ ∃ w ≥ t, f w = Φ f}

theorem null_back {Φ : C(ℝ, ℂ) → ℂ} (hΦ : AEMeasurable Φ μ) (t : ℝ) : NullMeasurableSet (Back Φ t) μ := by
  have hm := hΦ.measurable_mk
  have hT : MeasurableSet {q : C(ℝ, ℂ) × ℝ | hΦ.mk Φ q.1 ≠ 0 ∧ t ≤ q.2 ∧ q.1 q.2 = hΦ.mk Φ q.1} := by
    have h1 : Continuous fun q : C(ℝ, ℂ) × ℝ => q.1 q.2 := by fun_prop
    exact ((hm.comp measurable_fst) (measurableSet_singleton 0)).compl.inter ((measurable_snd measurableSet_Ici).inter
      (measurableSet_eq_fun h1.measurable (hm.comp measurable_fst)))
  refine (N36_3.nullMeasurableSet_of_analytic μ (hT.analyticSet_image measurable_fst)).congr ?_
  filter_upwards [hΦ.ae_eq_mk] with f hf
  refine propext ?_
  constructor
  · rintro ⟨⟨f', w⟩, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨hf.symm ▸ h1, w, h2, hf.symm ▸ h3⟩
  · rintro ⟨h1, w, h2, h3⟩
    exact ⟨(f, w), ⟨hf ▸ h1, h2, hf ▸ h3⟩, rfl⟩

/-- **The ray does not come back** to the point which is picked in a window before `t`. -/
theorem ae_not_back (p : Seed) (hp : p.good) (hq : p.q < 4) {J : Set ℝ} (t : ℝ) (hJ : ∀ x ∈ J, x < t) (T : Set ℝ → ℝ)
    (hΦ : ∀ μ : Measure C(ℝ, ℂ), IsFiniteMeasure μ → AEMeasurable (pick J t T) μ) :
    ∀ᵐ a ∂p.rayLaw, ∀ f : C(ℝ, ℂ), ⇑f = a.η → f ∉ Back (pick J t T) t := by
  filter_upwards [ae_no_return_read p hp hq t hΦ fun f => by rw [pick_stop hJ]; exact pick_old t T f] with a h f hf
  rintro ⟨h0, w, hw, he⟩
  have := h f hf (by rwa [pick_stop hJ]) ⟨w - t, sub_nonneg.2 hw⟩
  rw [pick_stop hJ, ← he, hf] at this
  exact this (congrArg a.η (by change t + (w - t) = w; ring))

end IGBlueprint.Lib.N78_SexOpn
