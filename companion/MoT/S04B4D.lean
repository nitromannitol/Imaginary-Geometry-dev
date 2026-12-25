import MoT.S04L2A

/-!
# B4, part D: the killed Bessel path is determined by the driving path

`Sol a u b w`: `w` starts at `u > 0`, solves `w = u + b + ∫ a/w` before its first zero, and is zero from then on. The set of these pairs is Borel
(`measurableSet_sol`), and `w` is determined by `b` (`Sol.unique`, Gronwall before the first zero), for every real `a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B4

/-- A dense sequence of times. -/
abbrev qq (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

/-- The killed solution. A path without zero has `w (hitZero w) ≠ 0`, and then the equation holds at all times. -/
def Sol (a u : ℝ) (b w : HalfPath) : Prop :=
  w 0 = u ∧ (w (Lev.hitZero w) = 0 → ∀ n, w (Lev.hitZero w + qq n) = 0) ∧
    ∀ n, (w (Lev.hitZero w) = 0 → qq n < Lev.hitZero w) → w (qq n) = u + b (qq n) + ∫ r in (0 : ℝ)..qq n, a / w r.toNNReal

theorem measurable_int (a : ℝ) (y : ℝ≥0) : Measurable fun w : HalfPath => ∫ r in (0 : ℝ)..y, a / w r.toNNReal := by
  have h1 : Measurable fun p : HalfPath × ℝ => a / p.1 p.2.toNNReal :=
    measurable_const.div (measurable_eval_path.comp (measurable_fst.prodMk measurable_snd.real_toNNReal))
  have h := h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) y))
  simp only [intervalIntegral.integral_of_le y.coe_nonneg]
  exact h.measurable

theorem measurable_atHit : Measurable fun w : HalfPath => w (Lev.hitZero w) := measurable_eval_path.comp (measurable_id.prodMk S04L2.measurable_hitZero)

theorem measurableSet_forall_nat {α : Type*} [MeasurableSpace α] {p : ℕ → α → Prop} (h : ∀ n, MeasurableSet {x | p n x}) :
    MeasurableSet {x | ∀ n, p n x} := by
  have e : {x | ∀ n, p n x} = ⋂ n, {x | p n x} := by ext x; simp
  rw [e]; exact MeasurableSet.iInter h

theorem measurableSet_sol (a u : ℝ) : MeasurableSet {p : HalfPath × HalfPath | Sol a u p.1 p.2} := by
  have hH : Measurable fun p : HalfPath × HalfPath => Lev.hitZero p.2 := S04L2.measurable_hitZero.comp measurable_snd
  have h0 : MeasurableSet {p : HalfPath × HalfPath | p.2 (Lev.hitZero p.2) = 0} := (measurable_atHit.comp measurable_snd) (measurableSet_singleton 0)
  have ev : ∀ t : ℝ≥0, Measurable fun w : HalfPath => w t := fun t => ContinuousMap.measurable_eval t
  refine MeasurableSet.inter (measurableSet_eq_fun ((ev 0).comp measurable_snd) measurable_const) (MeasurableSet.inter ?_ ?_)
  · refine h0.imp (measurableSet_forall_nat fun n => ?_)
    exact measurableSet_eq_fun (measurable_eval_path.comp (measurable_snd.prodMk (hH.add_const _))) measurable_const
  · refine measurableSet_forall_nat fun n => ?_
    refine (h0.imp (measurableSet_lt measurable_const hH)).imp (measurableSet_eq_fun ((ev _).comp measurable_snd) ?_)
    exact (measurable_const.add ((ev _).comp measurable_fst)).add ((measurable_int a (qq n)).comp measurable_snd)

variable {a u : ℝ} {b w w' : HalfPath}

/-- No zero up to the time `t`. -/
def Alive (w : HalfPath) (t : ℝ≥0) : Prop := ∀ r ≤ t, w r ≠ 0

theorem alive_iff {t : ℝ≥0} : Alive w t ↔ (w (Lev.hitZero w) = 0 → t < Lev.hitZero w) := by
  constructor
  · intro h h0
    by_contra hc
    exact h _ (not_lt.1 hc) h0
  · intro h r hr h0
    have h1 : w (Lev.hitZero w) = 0 := (isClosed_eq w.continuous continuous_const).csInf_mem ⟨r, h0⟩ (OrderBot.bddBelow _)
    exact absurd ((csInf_le (OrderBot.bddBelow _) h0 : Lev.hitZero w ≤ r).trans hr) (not_le.2 (h h1))

theorem Alive.pos (h0 : 0 < w 0) {t : ℝ≥0} (h : Alive w t) {r : ℝ≥0} (hr : r ≤ t) : 0 < w r := by
  by_contra hc
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ r) w.continuous.continuousOn ⟨not_lt.1 hc, h0.le⟩
  exact h s (hs.2.trans hr) e

theorem Alive.mono {t s : ℝ≥0} (h : Alive w t) (hs : s ≤ t) : Alive w s := fun r hr => h r (hr.trans hs)

/-- The integrand, constant after the time `t`. -/
def drift (a : ℝ) (w : HalfPath) (t : ℝ≥0) (r : ℝ) : ℝ := a / w (min r.toNNReal t)

theorem continuous_drift {t : ℝ≥0} (h : Alive w t) : Continuous (drift a w t) :=
  continuous_const.div (w.continuous.comp (continuous_real_toNNReal.min continuous_const)) fun _ => h _ (min_le_right _ _)

/-- The equation holds at all times before the first zero. -/
theorem Sol.eq_at (h : Sol a u b w) {t : ℝ≥0} (ht0 : 0 < t) (ht : Alive w t) {s : ℝ≥0} (hs : s ≤ t) :
    w s = u + b s + ∫ r in (0 : ℝ)..s, drift a w t r := by
  have hd := continuous_drift (a := a) ht
  have hc : IsClosed {s : ℝ≥0 | w s = u + b s + ∫ r in (0 : ℝ)..s, drift a w t r} := by
    refine isClosed_eq w.continuous ((continuous_const.add b.continuous).add ?_)
    exact (intervalIntegral.continuous_primitive (fun _ _ => hd.intervalIntegrable _ _) 0).comp NNReal.continuous_coe
  have h1 : Iio t ∩ range (TopologicalSpace.denseSeq ℝ≥0) ⊆ {s : ℝ≥0 | w s = u + b s + ∫ r in (0 : ℝ)..s, drift a w t r} := by
    rintro _ ⟨hs, n, rfl⟩
    have e := h.2.2 n (alive_iff.1 (ht.mono (le_of_lt hs)))
    refine e.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hr
    have : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans (le_of_lt hs)
    simp only [drift, min_eq_left this]
  have h2 : Iio t ⊆ {s : ℝ≥0 | w s = u + b s + ∫ r in (0 : ℝ)..s, drift a w t r} :=
    ((TopologicalSpace.denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Iio).trans (closure_minimal h1 hc)
  have h3 := closure_minimal h2 hc
  rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, ht0⟩)] at h3
  exact h3 hs

/-- Two solutions agree as long as both are positive. -/
theorem Sol.eq_of_alive (hu : 0 < u) (h : Sol a u b w) (h' : Sol a u b w') {t : ℝ≥0} (ht : Alive w t) (ht' : Alive w' t) : w t = w' t := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [h.1, h'.1]
  have ht0 := pos_iff_ne_zero.2 h0
  have hd := continuous_drift (a := a) ht
  have hd' := continuous_drift (a := a) ht'
  let D : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, (drift a w t r - drift a w' t r)
  have hD : ∀ s : ℝ, HasDerivAt D (drift a w t s - drift a w' t s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right ((hd.sub hd').intervalIntegrable _ _) ((hd.sub hd').stronglyMeasurableAtFilter _ _)
      (hd.sub hd').continuousAt
  have hDw : ∀ s : ℝ≥0, s ≤ t → D s = w s - w' s := fun s hs => by
    rw [h.eq_at ht0 ht hs, h'.eq_at ht0 ht' hs]
    show ∫ r in (0 : ℝ)..s, (drift a w t r - drift a w' t r) = _
    rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _) (hd'.intervalIntegrable _ _)]; ring
  obtain ⟨s₁, hs₁, hm₁⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn ⟨0, left_mem_Icc.2 zero_le⟩ w.continuous.continuousOn
  obtain ⟨s₂, hs₂, hm₂⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn ⟨0, left_mem_Icc.2 zero_le⟩ w'.continuous.continuousOn
  have p₁ : 0 < w s₁ := ht.pos (by rw [h.1]; exact hu) hs₁.2
  have p₂ : 0 < w' s₂ := ht'.pos (by rw [h'.1]; exact hu) hs₂.2
  have hb : ∀ s ∈ Ico (0 : ℝ) t, ‖drift a w t s - drift a w' t s‖ ≤ |a| / (w s₁ * w' s₂) * ‖D s‖ + 0 := fun s hs => by
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2.le
    have q₁ : w s₁ ≤ w s.toNNReal := hm₁ ⟨zero_le, hst⟩
    have q₂ : w' s₂ ≤ w' s.toNNReal := hm₂ ⟨zero_le, hst⟩
    have e := hDw s.toNNReal hst
    rw [Real.coe_toNNReal s hs.1] at e
    have r₁ := p₁.trans_le q₁
    have r₂ := p₂.trans_le q₂
    have e2 : drift a w t s - drift a w' t s = -(a / (w s.toNNReal * w' s.toNNReal)) * D s := by
      rw [e, drift, drift, min_eq_left hst]; field_simp; ring
    rw [e2, norm_mul, norm_neg, add_zero, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos r₁ r₂)]
    gcongr
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := D) (δ := 0) (a := 0) (b := t)
    (fun s _ => (hD s).continuousAt.continuousWithinAt) (fun s _ => (hD s).hasDerivWithinAt) (by simp [D]) hb t ⟨t.coe_nonneg, le_rfl⟩
  rw [gronwallBound_ε0_δ0, hDw t le_rfl] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

theorem Sol.dead (h : Sol a u b w) {t : ℝ≥0} (ht : ¬Alive w t) : w t = 0 := by
  rw [alive_iff, Classical.not_imp, not_lt] at ht
  have hc : IsClosed {s : ℝ≥0 | w (Lev.hitZero w + s) = 0} := isClosed_eq (by fun_prop) continuous_const
  have h1 := closure_minimal (range_subset_iff.2 (h.2.1 ht.1)) hc
  rw [(TopologicalSpace.denseRange_denseSeq ℝ≥0).closure_range] at h1
  have h2 := h1 (mem_univ (t - Lev.hitZero w))
  rwa [mem_ofPred_eq, add_tsub_cancel_of_le ht.2] at h2

theorem Sol.alive_of (hu : 0 < u) (h : Sol a u b w) (h' : Sol a u b w') {t : ℝ≥0} (ht : Alive w t) : Alive w' t := by
  by_contra hc
  rw [alive_iff, Classical.not_imp, not_lt] at hc
  set τ := Lev.hitZero w' with hτ
  have hτ0 : 0 < τ := by
    rw [pos_iff_ne_zero]; intro h0
    have := hc.1
    rw [h0, h'.1] at this; exact hu.ne' this
  have h1 : Iio τ ⊆ {s | w s = w' s} := fun s hs =>
    h.eq_of_alive hu h' (ht.mono ((le_of_lt hs).trans hc.2)) (alive_iff.2 fun _ => hs)
  have h2 := closure_minimal h1 (isClosed_eq w.continuous w'.continuous)
  rw [closure_Iio' (show (Iio τ).Nonempty from ⟨0, hτ0⟩)] at h2
  exact ht τ hc.2 ((h2 (mem_Iic.2 le_rfl)).trans hc.1)

/-- **Uniqueness of the killed path.** -/
theorem Sol.unique (hu : 0 < u) (h : Sol a u b w) (h' : Sol a u b w') : w = w' := by
  ext t
  by_cases ht : Alive w t
  · exact h.eq_of_alive hu h' ht (h.alive_of hu h' ht)
  · rw [h.dead ht, h'.dead fun hc => ht (h'.alive_of hu h hc)]

/-- The killed process of the statement, with its lifetime `ζ`. -/
theorem sol_of_life {ζ : ℝ≥0∞} (h0 : w 0 = u)
    (h1 : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ → 0 < w s ∧ w s = u + b s + ∫ r in (0 : ℝ)..s, a / w r.toNNReal) (h2 : ∀ s : ℝ≥0, ζ ≤ s → w s = 0) :
    Sol a u b w ∧ (ζ ≠ ⊤ → w (Lev.hitZero w) = 0 ∧ Lev.hitZero w = ζ.toNNReal) ∧ (w (Lev.hitZero w) = 0 → ζ ≠ ⊤) := by
  have h3 : w (Lev.hitZero w) = 0 → ζ ≠ ⊤ := fun hz e => (h1 _ (by rw [e]; exact ENNReal.coe_lt_top)).1.ne' hz
  have h4 : ζ ≠ ⊤ → Lev.hitZero w = ζ.toNNReal := fun hζ => by
    refine IsLeast.csInf_eq ⟨h2 _ (ENNReal.coe_toNNReal hζ).ge, fun s hs => ?_⟩
    by_contra hc
    refine (h1 s ?_).1.ne' hs
    rw [← ENNReal.coe_toNNReal hζ]; exact_mod_cast not_le.1 hc
  have h5 : ζ ≠ ⊤ → w (Lev.hitZero w) = 0 := fun hζ => by rw [h4 hζ]; exact h2 _ (ENNReal.coe_toNNReal hζ).ge
  refine ⟨⟨h0, fun hz n => h2 _ ?_, fun n hn => (h1 _ ?_).2⟩, fun hζ => ⟨h5 hζ, h4 hζ⟩, h3⟩
  · rw [h4 (h3 hz), ← ENNReal.coe_toNNReal (h3 hz)]; exact_mod_cast le_self_add
  · by_cases hζ : ζ = ⊤
    · rw [hζ]; exact ENNReal.coe_lt_top
    · have := hn (h5 hζ)
      rw [h4 hζ] at this
      rw [← ENNReal.coe_toNNReal hζ]; exact_mod_cast this

end MoT.S04B4
