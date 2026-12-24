import IGBlueprint.Lib.N77_1FinMixAna
import IGBlueprint.Lib.N78_TrlFinSlv

/-! Node 78.1, the true marks, abstract part: functions of countably many bits. A bit `i` stands for a rational interval with a value. `hG` is the
value just to the right of `x` (`Datum.heightFrom` reads it), as a Borel function of the bits and `x`; `endL`, `endR` are the ends of the certified
interval around a point (`Datum.receiverEnds` reads them). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Dec

section Cover
variable {I : Type} [Countable I] (lo hi : I → ℚ)

/-- The union of the intervals whose bit is set. -/
def Un (β : I → Prop) : Set ℝ := {x | ∃ i, β i ∧ (lo i : ℝ) < x ∧ x < hi i}

omit [Countable I] in
theorem isOpen_Un (β : I → Prop) : IsOpen (Un lo hi β) := by
  have : Un lo hi β = ⋃ i, ⋃ _ : β i, Ioo (lo i : ℝ) (hi i) := by
    ext x; simp only [Un, mem_ofPred_eq, mem_iUnion, mem_Ioo, exists_prop]
  rw [this]
  exact isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_Ioo

omit [Countable I] in
theorem cover_iff (β : I → Prop) (a b : ℝ) : Icc a b ⊆ Un lo hi β ↔ ∃ t : Finset I, (∀ i ∈ t, β i) ∧ Icc a b ⊆ ⋃ i ∈ t, Ioo (lo i : ℝ) (hi i) := by
  constructor
  · intro h
    have h1 : Icc a b ⊆ ⋃ i : {i // β i}, Ioo (lo i : ℝ) (hi i) := fun x hx => by
      obtain ⟨i, hi, hx⟩ := h hx
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover _ (fun i : {i // β i} => (isOpen_Ioo : IsOpen (Ioo (lo i : ℝ) (hi i)))) h1
    refine ⟨t.image Subtype.val, ?_, fun x hx => ?_⟩
    · intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
      exact j.2
    · obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion₂.2 ⟨i, Finset.mem_image_of_mem _ hi, hx'⟩
  · rintro ⟨t, ht, hs⟩ x hx
    obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 (hs hx)
    exact ⟨i, ht i hi, hx'⟩

omit [Countable I] in
theorem meas_bit (i : I) : Measurable fun β : I → Prop => β i := measurable_pi_apply i

theorem meas_all (t : Finset I) : Measurable fun β : I → Prop => ∀ i ∈ t, β i := by
  have : (fun β : I → Prop => ∀ i ∈ t, β i) = fun β => ∀ i : t, β i := by
    funext β; simp
  rw [this]
  exact .forall fun i => meas_bit _

/-- Covering of a compact interval with one moving end. -/
theorem meas_cover_right (a : ℝ) : MeasurableSet {w : (I → Prop) × ℝ | Icc a w.2 ⊆ Un lo hi w.1} := by
  have h : {w : (I → Prop) × ℝ | Icc a w.2 ⊆ Un lo hi w.1} =
      ⋃ t : Finset I, {w | (∀ i ∈ t, w.1 i)} ∩ {w | w.2 ∈ {θ : ℝ | Icc a θ ⊆ ⋃ i ∈ t, Ioo (lo i : ℝ) (hi i)}} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact cover_iff lo hi w.1 a w.2
  rw [h]
  refine MeasurableSet.iUnion fun t => ((measurableSet_setOfPred.2 (meas_all t)).preimage measurable_fst).inter (MeasurableSet.preimage ?_ measurable_snd)
  exact OrdConnected.measurableSet ⟨fun x hx y hy z hz => (Icc_subset_Icc_right hz.2).trans hy⟩

theorem meas_cover_left (b : ℝ) : MeasurableSet {w : (I → Prop) × ℝ | Icc w.2 b ⊆ Un lo hi w.1} := by
  have h : {w : (I → Prop) × ℝ | Icc w.2 b ⊆ Un lo hi w.1} =
      ⋃ t : Finset I, {w | (∀ i ∈ t, w.1 i)} ∩ {w | w.2 ∈ {θ : ℝ | Icc θ b ⊆ ⋃ i ∈ t, Ioo (lo i : ℝ) (hi i)}} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact cover_iff lo hi w.1 w.2 b
  rw [h]
  refine MeasurableSet.iUnion fun t => ((measurableSet_setOfPred.2 (meas_all t)).preimage measurable_fst).inter (MeasurableSet.preimage ?_ measurable_snd)
  exact OrdConnected.measurableSet ⟨fun x hx y hy z hz => (Icc_subset_Icc_left hz.1).trans hx⟩

theorem meas_cover (a b : ℝ) : Measurable fun β : I → Prop => Icc a b ⊆ Un lo hi β := by
  have h : (fun β : I → Prop => Icc a b ⊆ Un lo hi β) = fun β => ∃ t : Finset I, (∀ i ∈ t, β i) ∧ Icc a b ⊆ ⋃ i ∈ t, Ioo (lo i : ℝ) (hi i) :=
    funext fun β => propext (cover_iff lo hi β a b)
  rw [h]
  exact .exists fun t => (meas_all t).and measurable_const

/-! ### The ends -/

def endL (w : (I → Prop) × ℝ) : ℝ := sInf {y | y ≤ w.2 ∧ Icc y w.2 ⊆ Un lo hi w.1}
def endR (w : (I → Prop) × ℝ) : ℝ := sSup {y | w.2 ≤ y ∧ Icc w.2 y ⊆ Un lo hi w.1}

theorem meas_in : MeasurableSet {w : (I → Prop) × ℝ | w.2 ∈ Un lo hi w.1} := by
  have h : {w : (I → Prop) × ℝ | w.2 ∈ Un lo hi w.1} = ⋃ i, {w | w.1 i} ∩ {w | w.2 ∈ Ioo (lo i : ℝ) (hi i)} := by
    ext w; simp [Un]
  rw [h]
  exact MeasurableSet.iUnion fun i => ((measurableSet_setOfPred.2 (meas_bit i)).preimage measurable_fst).inter (measurableSet_Ioo.preimage measurable_snd)

theorem measurable_endL : Measurable (endL lo hi) := by
  refine measurable_of_Iio fun r => ?_
  -- the cases: the point is not covered; the interval is unbounded; the interval is bounded
  set A : Set ((I → Prop) × ℝ) := {w | w.2 ∈ Un lo hi w.1} with hA
  set B : Set ((I → Prop) × ℝ) := ⋂ n : ℕ, {w | Icc (-(n : ℝ)) w.2 ⊆ Un lo hi w.1} with hB
  set C : Set ((I → Prop) × ℝ) := ⋃ a : ℚ, {w | (a : ℝ) < r ∧ (a : ℝ) ≤ w.2 ∧ Icc (a : ℝ) w.2 ⊆ Un lo hi w.1} with hC
  have hAm : MeasurableSet A := meas_in lo hi
  have hBm : MeasurableSet B := MeasurableSet.iInter fun n => meas_cover_right lo hi _
  have hCm : MeasurableSet C := MeasurableSet.iUnion fun a =>
    (MeasurableSet.const _).inter ((measurableSet_le measurable_const measurable_snd).inter (meas_cover_right lo hi _))
  have key : endL lo hi ⁻¹' Iio r = ((Aᶜ ∪ B) ∩ {_w | 0 < r}) ∪ ((A \ B) ∩ C) := by
    ext w
    set S := {y | y ≤ w.2 ∧ Icc y w.2 ⊆ Un lo hi w.1} with hS
    show sInf S < r ↔ _
    by_cases h1 : w ∈ A
    · have hSn : w.2 ∈ S := ⟨le_rfl, by rw [Icc_self]; exact singleton_subset_iff.2 h1⟩
      have hdown : ∀ y ∈ S, ∀ z, y ≤ z → z ≤ w.2 → z ∈ S := fun y hy z h2 h3 => ⟨h3, (Icc_subset_Icc_left h2).trans hy.2⟩
      by_cases h2 : w ∈ B
      · have h3 : ¬ BddBelow S := by
          rintro ⟨b, hb⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (max (-b) (-w.2))
          have h4 : -(n : ℝ) ∈ S := ⟨by linarith [le_max_right (-b) (-w.2)], mem_iInter.1 h2 n⟩
          linarith [hb h4, le_max_left (-b) (-w.2)]
        rw [Real.sInf_of_not_bddBelow h3]
        simp [h1, h2]
      · have h3 : BddBelow S := by
          obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ Icc (-(n : ℝ)) w.2 ⊆ Un lo hi w.1 := by
            by_contra hcon
            push Not at hcon
            exact h2 (mem_iInter.2 hcon)
          refine ⟨-(n : ℝ), fun y hy => ?_⟩
          by_contra hcon
          push Not at hcon
          exact hn ((Icc_subset_Icc_left hcon.le).trans hy.2)
        have h4 : sInf S < r ↔ w ∈ C := by
          rw [csInf_lt_iff h3 ⟨_, hSn⟩]
          constructor
          · rintro ⟨y, hy, hyr⟩
            obtain ⟨a, ha1, ha2, ha3⟩ : ∃ a : ℚ, (a : ℝ) < r ∧ (a : ℝ) ≤ w.2 ∧ (a : ℝ) ∈ S := by
              rcases hy.1.lt_or_eq with h5 | h5
              · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (lt_min hyr h5)
                exact ⟨a, ha2.trans_le (min_le_left _ _), (ha2.trans_le (min_le_right _ _)).le,
                  hdown y hy a ha1.le (ha2.trans_le (min_le_right _ _)).le⟩
              · obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (isOpen_Un lo hi w.1) w.2 h1
                obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show w.2 - δ < w.2 by linarith)
                refine ⟨a, ha2.trans (h5 ▸ hyr), ha2.le, ha2.le, fun z hz => hδs ?_⟩
                rw [Real.ball_eq_Ioo]
                exact ⟨ha1.trans_le hz.1, by linarith [hz.2]⟩
            exact mem_iUnion.2 ⟨a, ha1, ha2, ha3.2⟩
          · intro h5
            obtain ⟨a, ha1, ha2, ha3⟩ := mem_iUnion.1 h5
            exact ⟨a, ⟨ha2, ha3⟩, ha1⟩
        rw [h4]
        simp [h1, h2]
    · have h2 : S = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => h1 (hy.2 ⟨hy.1, le_rfl⟩)
      rw [h2, Real.sInf_empty]
      simp [h1]
  rw [key]
  exact ((hAm.compl.union hBm).inter (MeasurableSet.const _)).union ((hAm.diff hBm).inter hCm)

omit [Countable I] in
/-- Reflection of the intervals. -/
theorem endR_eq (w : (I → Prop) × ℝ) : endR lo hi w = -endL (fun i => -hi i) (fun i => -lo i) (w.1, -w.2) := by
  unfold endR endL
  rw [← Real.sSup_neg]
  congr 1
  have hU : ∀ x, x ∈ Un (fun i => -hi i) (fun i => -lo i) w.1 ↔ -x ∈ Un lo hi w.1 := by
    intro x
    simp only [Un, mem_ofPred_eq, Rat.cast_neg]
    exact exists_congr fun i => and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  ext y
  simp only [mem_ofPred_eq, Set.mem_neg]
  refine and_congr (by constructor <;> intro h <;> linarith) ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · exact (hU x).2 (h ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  · have := (hU (-x)).1 (h ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    rwa [neg_neg] at this

theorem measurable_endR : Measurable (endR lo hi) := by
  have h : endR lo hi = fun w => -endL (fun i => -hi i) (fun i => -lo i) (w.1, -w.2) := funext (endR_eq lo hi)
  rw [h]
  exact ((measurable_endL _ _).comp (measurable_fst.prodMk measurable_snd.neg)).neg

/-! ### The height -/

variable (val : I → ℝ)

/-- The value `v` is certified on a right neighbourhood of `x`. -/
def Germ (β : I → Prop) (x v : ℝ) : Prop := ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), ∃ i, β i ∧ (lo i : ℝ) < y ∧ y < hi i ∧ v = val i

/-- The chosen value to the right of `x`. -/
def hF (β : I → Prop) (x : ℝ) : ℝ := Classical.epsilon (Germ lo hi val β x)

def hG (β : I → Prop) (x : ℝ) : ℝ := if {v | Germ lo hi val β x v}.Finite then hF lo hi val β x else 0

omit [Countable I] in
theorem germ_iff (β : I → Prop) (x v : ℝ) : Germ lo hi val β x v ↔
    ∃ d : ℚ, x < d ∧ ∀ a b : ℚ, x < a → a < b → b < d → Icc (a : ℝ) b ⊆ Un lo hi fun i => β i ∧ v = val i := by
  constructor
  · rintro ⟨ε, hε, h⟩
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    refine ⟨d, hd1, fun a b ha _ hb y hy => ?_⟩
    have hb' : (b : ℝ) < d := by exact_mod_cast hb
    obtain ⟨i, h1, h2, h3, h4⟩ := h y ⟨ha.trans_le hy.1, (hy.2.trans_lt hb').trans hd2⟩
    exact ⟨i, ⟨h1, h4⟩, h2, h3⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨d - x, by linarith, fun y hy => ?_⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hy.1
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y < d by linarith [hy.2])
    obtain ⟨i, ⟨h1, h4⟩, h2, h3⟩ := h a b ha1 (by exact_mod_cast ha2.trans hb1) (by exact_mod_cast hb2) ⟨ha2.le, hb1.le⟩
    exact ⟨i, h1, h2, h3, h4⟩

theorem meas_germ (v : ℝ) : MeasurableSet {w : (I → Prop) × ℝ | Germ lo hi val w.1 w.2 v} := by
  have hc : ∀ a b : ℚ, MeasurableSet {w : (I → Prop) × ℝ | Icc (a : ℝ) b ⊆ Un lo hi fun i => w.1 i ∧ v = val i} := by
    intro a b
    have h1 : Measurable fun w : (I → Prop) × ℝ => fun i => w.1 i ∧ v = val i :=
      measurable_pi_iff.2 fun i => ((meas_bit i).comp measurable_fst).and measurable_const
    exact measurableSet_setOfPred.2 ((meas_cover lo hi a b).comp h1)
  have h : {w : (I → Prop) × ℝ | Germ lo hi val w.1 w.2 v} = ⋃ d : ℚ, {w | w.2 < (d : ℝ)} ∩
      ⋂ a : ℚ, ⋂ b : ℚ, ({w | w.2 < (a : ℝ)} ∩ {_w | a < b ∧ b < d})ᶜ ∪ {w | Icc (a : ℝ) b ⊆ Un lo hi fun i => w.1 i ∧ v = val i} := by
    ext w
    simp only [mem_ofPred_eq, germ_iff, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, not_and, not_lt]
    refine exists_congr fun d => and_congr_right fun _ => forall_congr' fun a => forall_congr' fun b => ?_
    constructor
    · intro h
      by_cases h1 : w.2 < a ∧ a < b ∧ b < d
      · exact Or.inr (h h1.1 h1.2.1 h1.2.2)
      · left; intro h2 h3
        by_contra h4
        exact h1 ⟨h2, h3, not_le.1 h4⟩
    · rintro (h | h) h1 h2 h3
      · exact absurd h3 (not_lt.2 (h h1 h2))
      · exact h
  rw [h]
  refine MeasurableSet.iUnion fun d => (measurableSet_lt measurable_snd measurable_const).inter (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_)
  exact (((measurableSet_lt measurable_snd measurable_const).inter (MeasurableSet.const _)).compl).union (hc a b)

omit [Countable I] in
theorem germ_range {β : I → Prop} {x v : ℝ} (h : Germ lo hi val β x v) : v ∈ range val := by
  obtain ⟨ε, hε, h1⟩ := h
  obtain ⟨y, hy⟩ := exists_between (show x < x + ε by linarith)
  obtain ⟨i, -, -, -, h2⟩ := h1 y hy
  exact ⟨i, h2.symm⟩

/-- **The height is a Borel function of the bits and the angle.** -/
theorem measurable_hG : Measurable fun w : (I → Prop) × ℝ => hG lo hi val w.1 w.2 := by
  have hcount : Countable (range val) := (countable_range val).to_subtype
  -- the set of the possible values is a given finite one
  set E : Finset (range val) → Set ((I → Prop) × ℝ) := fun F => {w | ∀ v : range val, Germ lo hi val w.1 w.2 v ↔ v ∈ F} with hE
  have hEm : ∀ F, MeasurableSet (E F) := fun F => measurableSet_setOfPred.2 (.forall fun v =>
    (measurableSet_setOfPred.1 (meas_germ lo hi val v)).iff measurable_const)
  have hgE : ∀ F w, w ∈ E F → {v | Germ lo hi val w.1 w.2 v} = Subtype.val '' (F : Set (range val)) := by
    intro F w hw
    ext v
    constructor
    · intro hv
      exact ⟨⟨v, germ_range lo hi val hv⟩, (hw ⟨v, _⟩).1 hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact (hw v).2 hv
  have hfin : ∀ w : (I → Prop) × ℝ, {v | Germ lo hi val w.1 w.2 v}.Finite → ∃ F, w ∈ E F := by
    intro w hw
    have h1 : {v : range val | Germ lo hi val w.1 w.2 v}.Finite :=
      Set.Finite.preimage (f := (Subtype.val : range val → ℝ)) (s := {v | Germ lo hi val w.1 w.2 v}) Subtype.val_injective.injOn hw
    exact ⟨h1.toFinset, fun v => by simp⟩
  intro A hA
  have key : (fun w : (I → Prop) × ℝ => hG lo hi val w.1 w.2) ⁻¹' A =
      (⋃ F, E F ∩ {_w | Classical.epsilon (fun v => v ∈ Subtype.val '' (F : Set (range val))) ∈ A}) ∪ ((⋃ F, E F)ᶜ ∩ {_w | (0 : ℝ) ∈ A}) := by
    ext w
    show hG lo hi val w.1 w.2 ∈ A ↔ _
    by_cases hw : {v | Germ lo hi val w.1 w.2 v}.Finite
    · obtain ⟨F₀, hF₀⟩ := hfin w hw
      have h1 : hG lo hi val w.1 w.2 = hF lo hi val w.1 w.2 := ite_eq_left hw
      have h2 : ∀ F, w ∈ E F → hF lo hi val w.1 w.2 = Classical.epsilon (fun v => v ∈ Subtype.val '' (F : Set (range val))) := by
        intro F hF'
        unfold hF
        congr 1
        funext v
        exact congrArg (fun S : Set ℝ => v ∈ S) (hgE F w hF')
      rw [h1]
      constructor
      · intro h
        exact Or.inl (mem_iUnion.2 ⟨F₀, hF₀, by rw [mem_ofPred_eq, ← h2 F₀ hF₀]; exact h⟩)
      · rintro (h | h)
        · obtain ⟨F, hF1, hF2⟩ := mem_iUnion.1 h
          rw [h2 F hF1]; exact hF2
        · exact absurd (mem_iUnion.2 ⟨F₀, hF₀⟩) h.1
    · have h1 : hG lo hi val w.1 w.2 = 0 := ite_eq_right hw
      have h2 : w ∉ ⋃ F, E F := fun h => by
        obtain ⟨F, hF'⟩ := mem_iUnion.1 h
        exact hw (by rw [hgE F w hF']; exact F.finite_toSet.image _)
      rw [h1]
      constructor
      · exact fun h => Or.inr ⟨h2, h⟩
      · rintro (h | h)
        · obtain ⟨F, hF1, -⟩ := mem_iUnion.1 h
          exact absurd (mem_iUnion.2 ⟨F, hF1⟩) h2
        · exact h.2
  rw [key]
  exact (MeasurableSet.iUnion fun F => (hEm F).inter (MeasurableSet.const _)).union
    ((MeasurableSet.iUnion fun F => hEm F).compl.inter (MeasurableSet.const _))

end Cover

end IGBlueprint.Lib.N78_Dec
