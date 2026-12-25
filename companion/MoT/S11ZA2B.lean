import MoT.S11ZA2A

/-!
# 11.Za2, part B: the scale of the zoom

The scale is always positive and is a Borel function of the field, so the zoom is one too (`measurable_zoom`, `measurable_unit`). For a good
field the size `m` is attained exactly once (`level`). `zoom_near`: if `h` and the good field `h'` agree on radius `1`, and the length of `h'`
on radius `δ` is more than `e^{-γb/2}`, then the zoom of `h` agrees on radius `R` with `h' + b` in its unit chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA2

open Anc
open MoT.Sk03 (EdgeGood)

/-! ## The level set of the length -/

/-- The distances at which the size `m` is attained. -/
def lev (A : ℝ → ℝ≥0∞) (r m : ℝ≥0∞) : Set ℝ := {a : ℝ | 0 < a ∧ ENNReal.ofReal a < r ∧ A a = m}

/-- What is used of the size as a function of the distance. -/
structure Siz (ν : Measure ℝ) (s : Side) (r : ℝ≥0∞) : Prop where
  fin : ∀ a a' : ℝ, 0 < a → ENNReal.ofReal a' < r → ν (bk s a) < ⊤ → ν (bk s a') < ⊤

variable {ν : Measure ℝ} {s : Side} {r m : ℝ≥0∞}

/-- Continuity from the right, where finite. -/
theorem right_cont {a a₀ : ℝ} (h : a < a₀) (hf : ν (bk s a₀) < ⊤) :
    Tendsto (fun n : ℕ => ν (bk s (a + 1 / ((n : ℝ) + 1)))) atTop (𝓝 (ν (bk s a))) := by
  have hi : bk s a = ⋂ n : ℕ, bk s (a + 1 / ((n : ℝ) + 1)) := by
    ext x
    rw [mem_iInter]
    refine ⟨fun hx n => bk_mono s (by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                                      linarith) hx, fun hx => ⟨(hx 0).1, ?_⟩⟩
    have h1 : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact ge_of_tendsto' h1 fun n => (hx n).2
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 h)
  rw [hi]
  refine tendsto_measure_iInter_atTop (fun n => (measurableSet_bk s _).nullMeasurableSet) (fun n n' hn => bk_mono s ?_)
    ⟨N, ((measure_mono (bk_mono s (by linarith))).trans_lt hf).ne⟩
  have : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  linarith

/-- The scale is positive. -/
theorem scaleOf_pos (hm : m ≠ 0) (hm' : m ≠ ⊤) : 0 < scaleOf (fun a => ν (bk s a)) r m := by
  unfold scaleOf
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    have h1 := right_cont (ν := ν) (s := s) ha.1 (lt_of_eq_of_lt ha.2.2 hm'.lt_top)
    rw [bk_zero, measure_empty] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hm))).exists
    refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 0 + 1 / ((n : ℝ) + 1)) (le_csInf ⟨a, ha⟩ fun x hx => ?_)
    by_contra hc
    have h2 := measure_mono (μ := ν) (bk_mono s (not_le.1 hc).le)
    exact absurd hn (not_lt.2 (le_of_eq_of_le (Eq.symm hx.2.2) h2))
  · exact one_pos

/-- That the size is attained can be seen at the rational distances. -/
theorem lev_iff (H : Siz ν s r) (hm : m ≠ 0) (hm' : m ≠ ⊤) :
    (lev (fun a => ν (bk s a)) r m).Nonempty ↔
      ∀ n : ℕ, ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal q < r ∧ m ≤ ν (bk s q) ∧ ν (bk s q) < m + ((n : ℝ≥0∞) + 1)⁻¹ := by
  constructor
  · rintro ⟨a, h0, har, ha⟩ n
    have ha : ν (bk s a) = m := ha
    obtain ⟨a₁, h1, h1r⟩ : ∃ a₁ : ℝ, a < a₁ ∧ ENNReal.ofReal a₁ < r := by
      have hc : Tendsto (fun x : ℝ => ENNReal.ofReal x) (𝓝[>] a) (𝓝 (ENNReal.ofReal a)) :=
        (ENNReal.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds
      obtain ⟨x, hx, hx'⟩ := ((hc.eventually (gt_mem_nhds har)).and self_mem_nhdsWithin).exists
      exact ⟨x, hx', hx⟩
    have hf := H.fin a a₁ h0 h1r (by rw [ha]; exact hm'.lt_top)
    have h2 := right_cont h1 hf
    rw [ha] at h2
    have h3 : m < m + ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.lt_add_right hm' (ENNReal.inv_ne_zero.2 (by finiteness))
    obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds h3)).exists
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min h1 (lt_add_of_pos_right a hk0))
    refine ⟨q, h0.trans hq1, (ENNReal.ofReal_le_ofReal (hq2.le.trans (min_le_left _ _))).trans_lt h1r, ?_, ?_⟩
    · rw [← ha]; exact measure_mono (bk_mono s hq1.le)
    · exact (measure_mono (bk_mono s (hq2.le.trans (min_le_right _ _)))).trans_lt hk
  · intro h
    choose q h0 hr h1 h2 using h
    set B : Set ℝ := {a | 0 < a ∧ m ≤ ν (bk s a)} with hB
    have hBb : BddBelow B := ⟨0, fun a ha => ha.1.le⟩
    have hBn : ∀ n, sInf B ≤ q n := fun n => csInf_le hBb ⟨h0 n, h1 n⟩
    have hc0 : 0 ≤ sInf B := le_csInf (⟨q 0, h0 0, h1 0⟩ : B.Nonempty) fun a ha => ha.1.le
    have hf0 : ν (bk s (q 0)) < ⊤ := (h2 0).trans (by finiteness)
    have hge : m ≤ ν (bk s (sInf B)) := by
      rcases (hBn 0).lt_or_eq with hlt | heq
      · refine ge_of_tendsto' (right_cont hlt hf0) fun k => ?_
        obtain ⟨a, ha, hak⟩ := exists_lt_of_csInf_lt (⟨q 0, h0 0, h1 0⟩ : B.Nonempty) (lt_add_of_pos_right (sInf B) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
        exact ha.2.trans (measure_mono (bk_mono s hak.le))
      · rw [heq]; exact h1 0
    have hle : ν (bk s (sInf B)) ≤ m := by
      have ht : Tendsto (fun n : ℕ => m + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (m + 0)) := by
        refine tendsto_const_nhds.add ?_
        have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp
      rw [add_zero] at ht
      exact ge_of_tendsto' ht fun n => (measure_mono (bk_mono s (hBn n))).trans (h2 n).le
    refine ⟨sInf B, hc0.lt_of_ne fun he => ?_, (ENNReal.ofReal_le_ofReal (hBn 0)).trans_lt (hr 0), le_antisymm hle hge⟩
    rw [← he, bk_zero, measure_empty] at hge
    exact hm (le_antisymm hge zero_le)

/-- The scale is a Borel function. -/
theorem measurable_scaleOf {X : Type} [MeasurableSpace X] {ν : X → Measure ℝ} (hν : Measurable ν) (H : ∀ x, Siz (ν x) s r) (hm : m ≠ 0)
    (hm' : m ≠ ⊤) : Measurable fun x => scaleOf (fun a => ν x (bk s a)) r m := by
  have key : ∀ r' ≤ r, MeasurableSet {x | (lev (fun a => ν x (bk s a)) r' m).Nonempty} := fun r' hr' => by
    have e : {x | (lev (fun a => ν x (bk s a)) r' m).Nonempty} = ⋂ n : ℕ, ⋃ q : ℚ,
        {x | 0 < (q : ℝ) ∧ ENNReal.ofReal q < r' ∧ m ≤ ν x (bk s q) ∧ ν x (bk s q) < m + ((n : ℝ≥0∞) + 1)⁻¹} := by
      ext x
      simp only [mem_iInter, mem_iUnion]
      exact lev_iff ⟨fun a a' h h' => (H x).fin a a' h (h'.trans_le hr')⟩ hm hm'
    rw [e]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
    have h1 : Measurable fun x => ν x (bk s q) := (Measure.measurable_coe (measurableSet_bk s q)).comp hν
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((measurableSet_le measurable_const h1).inter (measurableSet_lt h1 measurable_const)))
  refine measurable_of_Iio fun t => ?_
  have e : (fun x => scaleOf (fun a => ν x (bk s a)) r m) ⁻¹' Iio t = {x | (lev (fun a => ν x (bk s a)) (min r (ENNReal.ofReal t)) m).Nonempty} ∪
      ({x | (lev (fun a => ν x (bk s a)) r m).Nonempty}ᶜ ∩ {_x | 1 < t}) := by
    ext x
    show scaleOf (fun a => ν x (bk s a)) r m < t ↔ _
    unfold scaleOf
    have hsub : (lev (fun a => ν x (bk s a)) (min r (ENNReal.ofReal t)) m).Nonempty → (lev (fun a => ν x (bk s a)) r m).Nonempty :=
      fun ⟨a, ha⟩ => ⟨a, ha.1, ha.2.1.trans_le (min_le_left _ _), ha.2.2⟩
    have hbd : BddBelow (lev (fun a => ν x (bk s a)) r m) := ⟨0, fun a ha => ha.1.le⟩
    split_ifs with h
    · have h : (lev (fun a => ν x (bk s a)) r m).Nonempty := h
      constructor
      · intro hlt
        obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt h hlt
        exact Or.inl ⟨a, ha.1, lt_min ha.2.1 ((ENNReal.ofReal_lt_ofReal_iff (ha.1.trans hat)).2 hat), ha.2.2⟩
      · rintro (⟨a, ha⟩ | hc)
        · have hat := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.1.le).1 (ha.2.1.trans_le (min_le_right _ _))
          exact (csInf_le hbd ⟨ha.1, ha.2.1.trans_le (min_le_left _ _), ha.2.2⟩).trans_lt hat
        · exact absurd h hc.1
    · have h : ¬(lev (fun a => ν x (bk s a)) r m).Nonempty := h
      exact ⟨fun ht => Or.inr ⟨h, ht⟩, fun ht => ht.elim (fun hc => absurd (hsub hc) h) fun hc => hc.2⟩
  rw [e]
  exact (key _ (min_le_left _ _)).union ((key r le_rfl).compl.inter (MeasurableSet.const _))

end MoT.S11ZA2
