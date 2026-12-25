import IGBlueprint.S17CutData
import IGBlueprint.S76WeldingData
import MoT.ForBase

/-!
# 33.P3a, part B: passage times are jointly Borel in the path and the level

`x ω` is a family of paths, Borel at each fixed time, right continuous with left limits for `ω ∈ S`. Outside `S` everything is set to `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3A

variable {Ω : Type} [MeasurableSpace Ω]

/-- The first time of a property which holds on an interval to the right of each of its times. -/
theorem measurable_first {S : Set Ω} (hS : MeasurableSet S) {A : Ω → ℝ≥0 → Prop} (hA : ∀ t, MeasurableSet {ω | A ω t})
    (hr : ∀ ω ∈ S, ∀ t, A ω t → ∀ᶠ u in 𝓝[>] t, A ω u) : Measurable fun ω => if ω ∈ S then sInf {t | A ω t} else 0 := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  have key : ∀ ω ∈ S, ∀ t c, A ω t → t < c → ∃ n, d n < c ∧ A ω (d n) := fun ω hω t c ht hc => by
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hr ω hω t ht)
    obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between (lt_min (show t < b from hb) hc)
    exact ⟨n, h2.trans_le (min_le_right _ _), hb' ⟨h1, h2.trans_le (min_le_left _ _)⟩⟩
  refine measurable_of_Iio fun c => ?_
  have e : (fun ω => if ω ∈ S then sInf {t | A ω t} else 0) ⁻¹' Iio c =
      (S ∩ ⋃ n, ({_ω | d n < c} ∩ {ω | A ω (d n)})) ∪ (((⋃ n, {ω | A ω (d n)})ᶜ ∪ Sᶜ) ∩ {_ω | 0 < c}) := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_compl_iff]
    by_cases hω : ω ∈ S
    · simp only [hω, ite_true, true_and, not_true, or_false]
      by_cases hn : ∃ n, A ω (d n)
      · simp only [hn, not_true, false_and, or_false]
        constructor
        · intro h
          obtain ⟨t, ht, htc⟩ := exists_lt_of_csInf_lt (s := {t | A ω t}) (let ⟨n, h⟩ := hn; ⟨d n, h⟩) h
          exact key ω hω t c ht htc
        · rintro ⟨n, h1, h2⟩
          exact (csInf_le (OrderBot.bddBelow _) h2).trans_lt h1
      · have h0 : {t | A ω t} = ∅ := eq_empty_of_forall_notMem fun t ht =>
          let ⟨n, _, h⟩ := key ω hω t (t + 1) ht (lt_add_one t); hn ⟨n, h⟩
        have h1 : ¬ ∃ n, d n < c ∧ A ω (d n) := fun ⟨n, h⟩ => hn ⟨n, h.2⟩
        rw [h0, NNReal.sInf_empty]
        simp only [hn, h1, not_false_eq_true, true_and, false_or]
    · simp only [hω, ite_false, false_and, false_or, not_false_eq_true, or_true, true_and]
  rw [e]
  exact (hS.inter (MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (hA _))).union
    (((MeasurableSet.iUnion fun n => hA _).compl.union hS.compl).inter (MeasurableSet.const _))

variable {x : Ω → ℝ≥0 → ℝ} {S : Set Ω}

/-- A path read at a time with countably many values. -/
theorem measurable_grid (hx : ∀ t, Measurable fun ω => x ω t) (w : ℕ → ℝ≥0) {k : ℝ≥0 → ℕ} (hk : Measurable k) :
    Measurable fun q : Ω × ℝ≥0 => x q.1 (w (k q.2)) := by
  have h : Measurable fun q : Ω × ℕ => x q.1 (w q.2) := measurable_from_prod_countable_left fun n => hx (w n)
  exact h.comp (measurable_fst.prodMk (hk.comp measurable_snd))

theorem measurable_value (hx : ∀ t, Measurable fun ω => x ω t) (hS : MeasurableSet S) (hc : ∀ ω ∈ S, IsCadlag (x ω)) :
    Measurable fun q : Ω × ℝ≥0 => if q.1 ∈ S then x q.1 q.2 else 0 := by
  let u : ℕ → ℝ≥0 → ℝ≥0 := fun n v => ((⌊((n : ℝ≥0) + 1) * v⌋₊ : ℕ) + 1 : ℝ≥0) / ((n : ℝ≥0) + 1)
  refine measurable_of_tendsto_metrizable (f := fun n (q : Ω × ℝ≥0) => if q.1 ∈ S then x q.1 (u n q.2) else 0) (fun n => ?_)
    (tendsto_pi_nhds.2 fun q => ?_)
  · exact Measurable.ite (measurable_fst hS) (measurable_grid hx (fun k => ((k : ℝ≥0) + 1) / ((n : ℝ≥0) + 1))
      (k := fun v => ⌊((n : ℝ≥0) + 1) * v⌋₊) (Nat.measurable_floor.comp (measurable_const_mul _))) measurable_const
  · by_cases hq : q.1 ∈ S
    · simp only [hq, ite_true]
      have h1 : ∀ n, q.2 < u n q.2 := fun n => by
        rw [lt_div_iff₀ (by positivity), mul_comm]; exact Nat.lt_floor_add_one _
      have h2 : ∀ n, u n q.2 ≤ q.2 + 1 / ((n : ℝ≥0) + 1) := fun n => by
        have hn : (n : ℝ≥0) + 1 ≠ 0 := by positivity
        have e : (q.2 + 1 / ((n : ℝ≥0) + 1)) * ((n : ℝ≥0) + 1) = ((n : ℝ≥0) + 1) * q.2 + 1 := by field_simp
        rw [div_le_iff₀ (by positivity), e]
        exact add_le_add (Nat.floor_le zero_le) le_rfl
      have h3 : Tendsto (fun n => u n q.2) atTop (𝓝 q.2) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (h1 n).le) h2
        simpa using (tendsto_const_nhds (x := q.2)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      exact ((hc _ hq).isRightContinuous q.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall h1⟩)
    · simp only [hq, ite_false]; exact tendsto_const_nhds

theorem measurable_left (hx : ∀ t, Measurable fun ω => x ω t) (hS : MeasurableSet S) (hc : ∀ ω ∈ S, IsCadlag (x ω)) :
    Measurable fun q : Ω × ℝ≥0 => if q.1 ∈ S then Function.leftLim (x q.1) q.2 else 0 := by
  let u : ℕ → ℝ≥0 → ℝ≥0 := fun n v => ((⌈((n : ℝ≥0) + 1) * v⌉₊ - 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)
  refine measurable_of_tendsto_metrizable (f := fun n (q : Ω × ℝ≥0) => if q.1 ∈ S then x q.1 (u n q.2) else 0) (fun n => ?_)
    (tendsto_pi_nhds.2 fun q => ?_)
  · exact Measurable.ite (measurable_fst hS) (measurable_grid hx (fun k => (k : ℝ≥0) / ((n : ℝ≥0) + 1))
      (k := fun v => ⌈((n : ℝ≥0) + 1) * v⌉₊ - 1) ((measurable_of_countable fun k : ℕ => k - 1).comp (Nat.measurable_ceil.comp (measurable_const_mul _))))
      measurable_const
  · by_cases hq : q.1 ∈ S
    · simp only [hq, ite_true]
      rcases eq_or_ne q.2 0 with h0 | h0
      · have e1 : ∀ n, u n q.2 = 0 := fun n => by simp [u, h0]
        have hb : IsBot (0 : ℝ≥0) := fun _ => zero_le
        have e2 : Function.leftLim (x q.1) 0 = x q.1 0 := leftLim_eq_of_isBot (f := x q.1) (a := (0 : ℝ≥0)) hb
        simp only [e1]; rw [h0, e2]; exact tendsto_const_nhds
      have hpos : 0 < q.2 := pos_iff_ne_zero.2 h0
      have hk : ∀ n : ℕ, ((⌈((n : ℝ≥0) + 1) * q.2⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = (⌈((n : ℝ≥0) + 1) * q.2⌉₊ : ℝ≥0) := fun n => by
        have : 1 ≤ ⌈((n : ℝ≥0) + 1) * q.2⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
        exact_mod_cast Nat.sub_add_cancel this
      have h1 : ∀ n, u n q.2 < q.2 := fun n => by
        rw [div_lt_iff₀ (by positivity), mul_comm q.2]
        have := Nat.ceil_lt_add_one (zero_le (a := ((n : ℝ≥0) + 1) * q.2))
        rw [← hk n] at this
        exact lt_of_add_lt_add_right this
      have h2 : ∀ n, q.2 ≤ u n q.2 + 1 / ((n : ℝ≥0) + 1) := fun n => by
        have hn : (n : ℝ≥0) + 1 ≠ 0 := by positivity
        rw [← add_div, le_div_iff₀ (by positivity), hk n, mul_comm]
        exact Nat.le_ceil _
      have h3 : Tendsto (fun n => u n q.2) atTop (𝓝 q.2) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => q.2 - 1 / ((n : ℝ≥0) + 1)) ?_ tendsto_const_nhds
          (fun n => tsub_le_iff_right.2 (h2 n)) (fun n => (h1 n).le)
        simpa using (tendsto_const_nhds (x := q.2)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      exact ((hc _ hq).tendsto_nhdsLT_leftLim q.2).comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall h1⟩)
    · simp only [hq, ite_false]; exact tendsto_const_nhds

theorem right_lt {y : ℝ≥0 → ℝ} (hy : IsCadlag y) {t : ℝ≥0} {c : ℝ} (h : y t < c) : ∀ᶠ u in 𝓝[>] t, y u < c :=
  (hy.isRightContinuous t).tendsto.eventually_lt_const h

/-- The passage time of the line, jointly in the path and the level. -/
theorem measurable_lineTime (hx : ∀ t, Measurable fun ω => x ω t) (hS : MeasurableSet S) (hc : ∀ ω ∈ S, IsCadlag (x ω)) :
    Measurable fun q : Ω × ℝ => if q.1 ∈ S then Lev.lineTime (x q.1) q.2 else 0 :=
  measurable_first (Ω := Ω × ℝ) (S := {q | q.1 ∈ S}) (measurable_fst hS) (A := fun q t => x q.1 t < -q.2)
    (fun t => measurableSet_lt ((hx t).comp measurable_fst) measurable_snd.neg) fun _ hq _ ht => right_lt (hc _ hq) ht

/-- The end of the descent of a jump, jointly in the path and the time of the jump. -/
theorem measurable_circleTime (hx : ∀ t, Measurable fun ω => x ω t) (hS : MeasurableSet S) (hc : ∀ ω ∈ S, IsCadlag (x ω)) :
    Measurable fun q : Ω × ℝ≥0 => if q.1 ∈ S then Lev.circleTime (x q.1) q.2 0 else 0 := by
  have h := measurable_first (Ω := Ω × ℝ≥0) (S := {q | q.1 ∈ S}) (measurable_fst hS)
    (A := fun q t => q.2 ≤ t ∧ x q.1 t < (if q.1 ∈ S then Function.leftLim (x q.1) q.2 else 0) + 0)
    (fun t => (measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_lt ((hx t).comp measurable_fst) ((measurable_left hx hS hc).add_const 0)))
    fun q hq t ht => by
      filter_upwards [right_lt (hc _ hq) ht.2, self_mem_nhdsWithin] with u h1 h2
      exact ⟨ht.1.trans (le_of_lt h2), h1⟩
  convert h using 2 with q
  by_cases hq : q.1 ∈ S
  · simp only [hq, ite_true, mem_ofPred_eq]; rfl
  · simp only [hq, ite_false, mem_ofPred_eq]

theorem measurable_jump (hx : ∀ t, Measurable fun ω => x ω t) (hS : MeasurableSet S) (hc : ∀ ω ∈ S, IsCadlag (x ω)) :
    Measurable fun q : Ω × ℝ≥0 => if q.1 ∈ S then Lev.jump (x q.1) q.2 else 0 := by
  convert (measurable_value hx hS hc).sub (measurable_left hx hS hc) using 2 with q
  by_cases hq : q.1 ∈ S <;> simp [hq, Lev.jump]

/-- The jumps of a forest have the sizes of their disks, read by the function `R`. -/
def Fit {γ : ℝ} {e : IGBlueprint.Side} (R : For.RDisk γ → ℝ≥0∞) (F : For.Forest γ e) : Prop :=
  IsCadlag F.path ∧ ∀ v ∈ Lev.jumps F.path, Lev.jump F.path v = (R (F.disk v)).toReal

end MoT.S33P3A
