import IGBlueprint.Lib.N37_4FinGrpDet
import IGBlueprint.Lib.N37_4FinPos
import IGBlueprint.Lib.N30_4FinCodRay
import IGBlueprint.Lib.N29_8PlaneMeas

/-!
# Node 37.4, `MeasStep` and `LocalStep`: the part in a face is measurable

`HM S`: the event that a random set of times `S x` meets a random compact interval is measurable. Then its infimum and its supremum are
measurable. `aem_resp`: the part of a random ray in a fixed face is measurable, and so is the event of a visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)

variable {X : Type} [MeasurableSpace X]

/-! ### Random sets of times -/

/-- The event that the set meets a random interval is measurable. -/
def HM (S : X → Set ℝ) : Prop := ∀ a b : X → ℝ, Measurable a → Measurable b → MeasurableSet {x | ∃ t ∈ S x, a x ≤ t ∧ t ≤ b x}

namespace HM

theorem iUnion {S : ℕ → X → Set ℝ} (h : ∀ n, HM (S n)) : HM fun x => ⋃ n, S n x := fun a b ha hb => by
  have : {x | ∃ t ∈ ⋃ n, S n x, a x ≤ t ∧ t ≤ b x} = ⋃ n, {x | ∃ t ∈ S n x, a x ≤ t ∧ t ≤ b x} := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨t, ⟨n, h⟩, h'⟩ => ⟨n, t, h, h'⟩, fun ⟨n, t, h, h'⟩ => ⟨t, ⟨n, h⟩, h'⟩⟩
  rw [this]; exact MeasurableSet.iUnion fun n => h n a b ha hb

variable {S : X → Set ℝ} (h : HM S)
include h

theorem upto {T : X → ℝ} (hT : Measurable T) : HM fun x => {t | t ≤ T x ∧ t ∈ S x} := fun a b ha hb => by
  refine (congrArg MeasurableSet ?_).mpr (h a (fun x => min (b x) (T x)) ha (hb.min hT))
  ext x
  exact ⟨fun ⟨t, h1, h2, h3⟩ => ⟨t, h1.2, h2, le_min h3 h1.1⟩, fun ⟨t, h1, h2, h3⟩ => ⟨t, ⟨h3.trans (min_le_right _ _), h1⟩, h2, h3.trans (min_le_left _ _)⟩⟩

theorem from' {T : X → ℝ} (hT : Measurable T) : HM fun x => {t | T x ≤ t ∧ t ∈ S x} := fun a b ha hb => by
  refine (congrArg MeasurableSet ?_).mpr (h (fun x => max (a x) (T x)) b (ha.max hT) hb)
  ext x
  exact ⟨fun ⟨t, h1, h2, h3⟩ => ⟨t, h1.2, max_le h2 h1.1, h3⟩, fun ⟨t, h1, h2, h3⟩ => ⟨t, ⟨(le_max_right _ _).trans h2, h1⟩, (le_max_left _ _).trans h2, h3⟩⟩

theorem lt {r : X → ℝ} (hr : Measurable r) : MeasurableSet {x | ∃ t ∈ S x, t < r x} := by
  have : {x | ∃ t ∈ S x, t < r x} = ⋃ n : ℕ, ⋃ m : ℕ, {x | ∃ t ∈ S x, -(n : ℝ) ≤ t ∧ t ≤ r x - 1 / ((m : ℝ) + 1)} := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨t, h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (-t)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
      exact ⟨n, m, t, h1, by linarith, by linarith⟩
    · rintro ⟨n, m, t, h1, h2, h3⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨t, h1, by linarith⟩
  rw [this]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => h _ _ measurable_const (hr.sub_const _)

theorem gt {r : X → ℝ} (hr : Measurable r) : MeasurableSet {x | ∃ t ∈ S x, r x < t} := by
  have : {x | ∃ t ∈ S x, r x < t} = ⋃ n : ℕ, ⋃ m : ℕ, {x | ∃ t ∈ S x, r x + 1 / ((m : ℝ) + 1) ≤ t ∧ t ≤ n} := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨t, h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
      exact ⟨n, m, t, h1, by linarith, hn⟩
    · rintro ⟨n, m, t, h1, h2, h3⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨t, h1, by linarith⟩
  rw [this]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => h _ _ (hr.add_const _) measurable_const

theorem nonempty : MeasurableSet {x | (S x).Nonempty} := by
  have : {x | (S x).Nonempty} = ⋃ n : ℕ, {x | ∃ t ∈ S x, t < (n : ℝ)} := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨t, ht⟩ => (exists_nat_gt t).imp fun n hn => ⟨t, ht, hn⟩, fun ⟨_, t, ht, _⟩ => ⟨t, ht⟩⟩
  rw [this]; exact MeasurableSet.iUnion fun n => h.lt measurable_const

theorem bddBelow : MeasurableSet {x | BddBelow (S x)} := by
  have : {x | BddBelow (S x)} = ⋃ n : ℕ, {x | ∃ t ∈ S x, t < -(n : ℝ)}ᶜ := by
    ext x; simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt]
    exact ⟨fun ⟨b, hb⟩ => (exists_nat_ge (-b)).imp fun n hn t ht => by linarith [hb ht], fun ⟨n, hn⟩ => ⟨_, fun t ht => hn t ht⟩⟩
  rw [this]; exact MeasurableSet.iUnion fun n => (h.lt measurable_const).compl

theorem bddAbove : MeasurableSet {x | BddAbove (S x)} := by
  have : {x | BddAbove (S x)} = ⋃ n : ℕ, {x | ∃ t ∈ S x, (n : ℝ) < t}ᶜ := by
    ext x; simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt]
    exact ⟨fun ⟨b, hb⟩ => (exists_nat_ge b).imp fun n hn t ht => (hb ht).trans hn, fun ⟨n, hn⟩ => ⟨_, fun t ht => hn t ht⟩⟩
  rw [this]; exact MeasurableSet.iUnion fun n => (h.gt measurable_const).compl

theorem inf : Measurable fun x => sInf (S x) := by
  refine measurable_of_Iio fun r => ?_
  have : (fun x => sInf (S x)) ⁻¹' Iio r = ({x | (S x).Nonempty} ∩ {x | BddBelow (S x)} ∩ {x | ∃ t ∈ S x, t < r}) ∪
      (({x | (S x).Nonempty} ∩ {x | BddBelow (S x)})ᶜ ∩ {_x | (0 : ℝ) < r}) := by
    ext x
    by_cases h1 : (S x).Nonempty ∧ BddBelow (S x)
    · have h2 : x ∈ {x | (S x).Nonempty} ∩ {x | BddBelow (S x)} := h1
      simp only [mem_union, mem_inter_iff, h2, true_and, mem_compl_iff, not_true, false_and, or_false, mem_preimage, mem_Iio, mem_ofPred_eq]
      rw [csInf_lt_iff h1.2 h1.1]
    · have h2 : x ∉ {x | (S x).Nonempty} ∩ {x | BddBelow (S x)} := h1
      simp only [mem_union, mem_inter_iff, h2, false_and, mem_compl_iff, not_false_eq_true, true_and, false_or, mem_preimage, mem_Iio, mem_ofPred_eq]
      have h3 : sInf (S x) = 0 := by
        by_cases h4 : (S x).Nonempty
        · exact Real.sInf_of_not_bddBelow fun h5 => h1 ⟨h4, h5⟩
        · rw [not_nonempty_iff_eq_empty.1 h4, Real.sInf_empty]
      rw [h3]
  rw [this]
  exact ((h.nonempty.inter h.bddBelow).inter (h.lt measurable_const)).union ((h.nonempty.inter h.bddBelow).compl.inter (MeasurableSet.const _))

theorem sup : Measurable fun x => sSup (S x) := by
  refine measurable_of_Ioi fun r => ?_
  have : (fun x => sSup (S x)) ⁻¹' Ioi r = ({x | (S x).Nonempty} ∩ {x | BddAbove (S x)} ∩ {x | ∃ t ∈ S x, r < t}) ∪
      (({x | (S x).Nonempty} ∩ {x | BddAbove (S x)})ᶜ ∩ {_x | r < (0 : ℝ)}) := by
    ext x
    by_cases h1 : (S x).Nonempty ∧ BddAbove (S x)
    · have h2 : x ∈ {x | (S x).Nonempty} ∩ {x | BddAbove (S x)} := h1
      simp only [mem_union, mem_inter_iff, h2, true_and, mem_compl_iff, not_true, false_and, or_false, mem_preimage, mem_Ioi, mem_ofPred_eq]
      rw [lt_csSup_iff h1.2 h1.1]
    · have h2 : x ∉ {x | (S x).Nonempty} ∩ {x | BddAbove (S x)} := h1
      simp only [mem_union, mem_inter_iff, h2, false_and, mem_compl_iff, not_false_eq_true, true_and, false_or, mem_preimage, mem_Ioi, mem_ofPred_eq]
      have h3 : sSup (S x) = 0 := by
        by_cases h4 : (S x).Nonempty
        · exact Real.sSup_of_not_bddAbove fun h5 => h1 ⟨h4, h5⟩
        · rw [not_nonempty_iff_eq_empty.1 h4, Real.sSup_empty]
      rw [h3]
  rw [this]
  exact ((h.nonempty.inter h.bddAbove).inter (h.gt measurable_const)).union ((h.nonempty.inter h.bddAbove).compl.inter (MeasurableSet.const _))

end HM

/-- **The visits of a closed set.** -/
theorem hm_closed {F : Set ℂ} (hF : IsClosed F) {w : X → C(ℝ, ℂ)} (hw : Measurable w) : HM fun x => {t | w x t ∈ F} := fun a b ha hb => by
  let g : (ℝ × ℝ × C(ℝ, ℂ)) × unitInterval → ℂ := fun z => z.1.2.2 (z.1.1 + (z.1.2.1 - z.1.1) * z.2)
  have hg : Continuous g := by fun_prop
  have h1 : IsClosed (Prod.fst '' (g ⁻¹' F)) := isClosedMap_fst_of_compactSpace _ (hF.preimage hg)
  have h2 : Measurable fun x => (a x, b x, w x) := ha.prodMk (hb.prodMk hw)
  refine (congrArg MeasurableSet ?_).mpr ((measurableSet_le ha hb).inter (h2 h1.measurableSet))
  ext x
  constructor
  · rintro ⟨t, h3, h4, h5⟩
    refine ⟨h4.trans h5, ?_⟩
    rcases (h4.trans h5).eq_or_lt with h6 | h6
    · refine ⟨((a x, b x, w x), 0), ?_, rfl⟩
      show w x (a x + (b x - a x) * ((0 : unitInterval) : ℝ)) ∈ F
      have : a x + (b x - a x) * ((0 : unitInterval) : ℝ) = t := by simp; linarith
      rw [this]; exact h3
    · have h7 : 0 < b x - a x := sub_pos.2 h6
      refine ⟨((a x, b x, w x), ⟨(t - a x) / (b x - a x), div_nonneg (sub_nonneg.2 h4) h7.le, (div_le_one h7).2 (by linarith)⟩), ?_, rfl⟩
      show w x (a x + (b x - a x) * ((t - a x) / (b x - a x))) ∈ F
      rw [mul_div_cancel₀ _ h7.ne', add_sub_cancel]; exact h3
  · rintro ⟨h3, ⟨⟨⟨a', b', w'⟩, u⟩, h4, h5⟩⟩
    obtain ⟨rfl, h6⟩ := Prod.mk.inj h5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
    have h7 : a x ≤ b x := h3
    exact ⟨_, h4, by nlinarith [u.2.1], by nlinarith [u.2.2]⟩

theorem hm_open {O : Set ℂ} (hO : IsOpen O) {w : X → C(ℝ, ℂ)} (hw : Measurable w) : HM fun x => {t | w x t ∈ O} := by
  obtain ⟨F, h1, -, h2, -⟩ := hO.exists_iUnion_isClosed
  have : (fun x => {t | w x t ∈ O}) = fun x => ⋃ n, {t | w x t ∈ F n} := by
    funext x; ext t
    simp only [← h2, mem_iUnion, mem_ofPred_eq]
  rw [this]
  exact HM.iUnion fun n => hm_closed (h1 n) hw

end IGBlueprint.Lib.N37_4Fin
