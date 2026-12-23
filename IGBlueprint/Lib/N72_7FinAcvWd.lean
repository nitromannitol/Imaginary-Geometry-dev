import IGBlueprint.Lib.N72_7FinAcnPts
import IGBlueprint.Lib.N21_1PartsWord

/-!
# Node 72.7, `WinStep`: the allowed words are a Borel set

`legal_meas`: the legal circle words are Borel: it is enough to look at rational angles and at the two ends. `far_meas`: so are the words with `Far`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts

/-- A sum over the marks is measurable in the word. -/
theorem sum_meas {f : ℝ → ℝ × ℝ × ℤ → ℝ} (hf : Measurable (Function.uncurry f)) : Measurable fun b : CircleWord => ∑ i : b.Idx, f b.w (b.data.get i) := by
  refine measurable_word_of_fixedLength fun N => ?_
  have e : (fun b : CircleWord => ∑ i : b.Idx, f b.w (b.data.get i)) ∘ paramWord N = fun u : ParamWord N => ∑ i : Fin N, f u.1 (u.2 i) := by
    funext u
    refine (Fintype.sum_equiv (finCongr (paramWord_length N u).symm) _ _ fun i => ?_).symm
    congr 1
    simp [paramWord]
    rfl
  rw [e]
  exact Finset.measurable_sum _ fun i _ => hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- A condition on each mark is Borel. -/
theorem all_meas {P : ℝ → ℝ × ℝ × ℤ → Prop} (hP : MeasurableSet {q : ℝ × (ℝ × ℝ × ℤ) | P q.1 q.2}) : MeasurableSet {b : CircleWord | ∀ i : b.Idx, P b.w (b.data.get i)} := by
  have h := sum_meas (f := fun w d => if P w d then 0 else 1) (Measurable.ite hP measurable_const measurable_const)
  have e : {b : CircleWord | ∀ i : b.Idx, P b.w (b.data.get i)} = (fun b : CircleWord => ∑ i : b.Idx, if P b.w (b.data.get i) then (0:ℝ) else 1) ⁻¹' {0} := by
    ext b
    show (∀ i : b.Idx, P b.w (b.data.get i)) ↔ ∑ i : b.Idx, (if P b.w (b.data.get i) then (0:ℝ) else 1) = 0
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by split_ifs <;> norm_num]
    simp
  rw [e]; exact h (measurableSet_singleton 0)

/-- The gap of a mark. -/
def gpc (w : ℝ) (d : ℝ × ℝ × ℤ) : ℝ := d.1 + 2 * π * (d.2.2 : ℝ) - w

theorem gpc_meas : Measurable (Function.uncurry gpc) := by
  have h : Measurable fun n : ℤ => (n : ℝ) := measurable_from_top
  exact (measurable_snd.fst.add (measurable_const.mul (h.comp measurable_snd.snd.snd))).sub measurable_fst

/-- The angles which are tested. -/
def Tst : Set ℝ := (range ((↑) : ℚ → ℝ) ∪ {2 * π}) ∩ Icc 0 (2 * π)

theorem legal_iff (b : CircleWord) : b.legal ↔ b.ordered ∧ ∀ x ∈ Tst, -2 < (∑ i : b.Idx, if b.gap i ≤ x then b.ρ i else 0) ∧ -2 < (∑ i : b.Idx, if x ≤ b.gap i then b.ρ i else 0) := by
  refine and_congr_right fun _ => ⟨fun h x hx => h x hx.2, fun h x hx => ?_⟩
  have hx' : x ∈ Icc 0 (2 * π) := hx
  constructor
  · rcases hx'.2.eq_or_lt with h1 | h1
    · exact (h x ⟨Or.inr h1, hx'⟩).1
    have h2 : ∀ᶠ x' in 𝓝[>] x, ∀ i : b.Idx, (b.gap i ≤ x' ↔ b.gap i ≤ x) := by
      refine eventually_all.2 fun i => ?_
      by_cases h3 : b.gap i ≤ x
      · filter_upwards [self_mem_nhdsWithin] with x' hx'
        exact ⟨fun _ => h3, fun _ => h3.trans (le_of_lt hx')⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 h3))] with x' hx'
        exact ⟨fun h4 => absurd h4 (not_le.2 hx'), fun h4 => absurd h4 h3⟩
    obtain ⟨u, hu, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h1).1 h2
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (lt_min hu h1)
    have h4 := (h q ⟨Or.inl ⟨q, rfl⟩, hx'.1.trans q1.le, (q2.trans_le (min_le_right _ _)).le⟩).1
    have h5 := hs ⟨q1, q2.trans_le (min_le_left _ _)⟩
    simp only [mem_ofPred_eq] at h5
    simpa only [h5] using h4
  · rcases hx'.1.eq_or_lt with h1 | h1
    · exact (h x ⟨Or.inl ⟨0, by rw [← h1]; simp⟩, hx'⟩).2
    have h2 : ∀ᶠ x' in 𝓝[<] x, ∀ i : b.Idx, (x' ≤ b.gap i ↔ x ≤ b.gap i) := by
      refine eventually_all.2 fun i => ?_
      by_cases h3 : x ≤ b.gap i
      · filter_upwards [self_mem_nhdsWithin] with x' hx'
        exact ⟨fun _ => h3, fun _ => (le_of_lt hx').trans h3⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (not_le.1 h3))] with x' hx'
        exact ⟨fun h4 => absurd h4 (not_le.2 hx'), fun h4 => absurd h4 h3⟩
    obtain ⟨u, hu, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h1).1 h2
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (max_lt hu h1)
    have h4 := (h q ⟨Or.inl ⟨q, rfl⟩, ((le_max_right _ _).trans_lt q1).le, q2.le.trans hx'.2⟩).2
    have h5 := hs ⟨(le_max_left _ _).trans_lt q1, q2⟩
    simp only [mem_ofPred_eq] at h5
    simpa only [h5] using h4

theorem legal_meas : MeasurableSet {b : CircleWord | b.legal} := by
  have hT : Tst.Countable := ((countable_range _).union (countable_singleton _)).mono inter_subset_left
  have e : {b : CircleWord | b.legal} = {b : CircleWord | b.ordered} ∩ ⋂ x ∈ Tst, ({b : CircleWord | -2 < ∑ i : b.Idx, (fun w d => if gpc w d ≤ x then d.2.1 else 0) b.w (b.data.get i)} ∩
      {b : CircleWord | -2 < ∑ i : b.Idx, (fun w d => if x ≤ gpc w d then d.2.1 else 0) b.w (b.data.get i)}) := by
    ext b
    refine (legal_iff b).trans (and_congr_right fun _ => ?_)
    simp only [mem_iInter]
    rfl
  rw [e]
  have h1 : Measurable fun q : ℝ × (ℝ × ℝ × ℤ) => q.2.2.1 := measurable_snd.snd.fst
  refine measurableSet_ordered.inter (MeasurableSet.biInter hT fun x _ => MeasurableSet.inter (measurableSet_lt measurable_const (sum_meas (f := fun w d => if gpc w d ≤ x then d.2.1 else 0) ?_))
    (measurableSet_lt measurable_const (sum_meas (f := fun w d => if x ≤ gpc w d then d.2.1 else 0) ?_)))
  · exact Measurable.ite (measurableSet_le gpc_meas measurable_const) h1 measurable_const
  · exact Measurable.ite (measurableSet_le measurable_const gpc_meas) h1 measurable_const

/-- **The words with `Far` are a Borel set.** -/
theorem far_meas (p : ConeProfile) (y ρ e : ℝ) : MeasurableSet {b : CircleWord | Far p y ρ e b} := by
  have mw : Measurable fun b : CircleWord => b.w := RMk.measurable_cw
  have h1 : Measurable fun q : ℝ × (ℝ × ℝ × ℤ) => q.2.1 := measurable_snd.fst
  have a1 := sum_meas (f := fun _ d => d.2.1) measurable_snd.snd.fst
  have a2 := all_meas (P := fun _ d => d.2.2 = 0) (measurable_snd.snd.snd (measurableSet_singleton 0))
  have a3 := all_meas (P := fun w d => w < d.1) (measurableSet_lt measurable_fst h1)
  have a4 := all_meas (P := fun _ d => d.1 < y - ρ) (measurableSet_lt h1 measurable_const)
  have e : {b : CircleWord | Far p y ρ e b} = ({b | b.legal} ∩ {b | ∑ i : b.Idx, (b.data.get i).2.1 = p.c} ∩ {b | ∀ i : b.Idx, (b.data.get i).2.2 = 0} ∩
      {b | ∀ i : b.Idx, b.w < (b.data.get i).1} ∩ {b | ∀ i : b.Idx, (b.data.get i).1 < y - ρ} ∩ {b | b.w < y - ρ} ∩ {b | y + ρ < b.w + 2 * π}) ∩
        {b | y + ρ < b.w + e} ∩ {_b | e < 2 * π} := by
    ext b
    exact ⟨fun h => ⟨⟨⟨⟨⟨⟨⟨⟨h.wd.legal, h.wd.tot⟩, h.wd.trn⟩, h.wd.lo⟩, h.wd.hi⟩, h.wd.gap⟩, h.wd.tip⟩, h.lo⟩, h.hi⟩,
      fun ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩ => ⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, k8, k9⟩⟩
  rw [e]
  exact ((((((((legal_meas.inter (measurableSet_eq_fun a1 measurable_const)).inter a2).inter a3).inter a4).inter (measurableSet_lt mw measurable_const)).inter
    (measurableSet_lt measurable_const (mw.add_const _))).inter (measurableSet_lt measurable_const (mw.add_const _))).inter (MeasurableSet.const _))

end IGBlueprint.Lib.N72_7Fin.Acn
