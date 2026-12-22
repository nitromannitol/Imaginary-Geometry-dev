import IGBlueprint.Lib.N10_10FinPath

/-!
# Node 10.10: the cut is a measurable function of the mask, and its symmetries

`measurable_cut`, `cut_shift`, `cut_reflect`, `visible_reverse`: the first three clauses of the node. `aem_mask`: a random mask whose
bad events are null measurable is almost everywhere equal to a measurable one.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N10_10Fin

open IGBlueprint

/-! ### Measurability -/

theorem measurableSet_ok : ∀ (w : List (Fin 4)) (y : Site), MeasurableSet {b : BadMask | Ok b y w}
  | [], y => by
    by_cases h : y.2 = 0
    · rw [show {b : BadMask | Ok b y []} = univ from eq_univ_of_forall fun _ => h]
      exact .univ
    · rw [show {b : BadMask | Ok b y []} = ∅ from eq_empty_of_forall_notMem fun _ h' => h h']
      exact .empty
  | a :: w, y => by
    have h0 : Measurable fun b : BadMask => b (back 0 y) := measurable_pi_apply _
    have h1 : MeasurableSet {b : BadMask | b (back 0 y) = true} := h0 (measurableSet_singleton true)
    have h2 : MeasurableSet {b : BadMask | a = 0 → 1 ≤ y.2 ∧ b (back 0 y) = true} := by
      by_cases ha : a = 0
      · by_cases hy : 1 ≤ y.2
        · rw [show {b : BadMask | a = 0 → 1 ≤ y.2 ∧ b (back 0 y) = true} = {b : BadMask | b (back 0 y) = true} from
            ext fun b => ⟨fun h => (h ha).2, fun h _ => ⟨hy, h⟩⟩]
          exact h1
        · rw [show {b : BadMask | a = 0 → 1 ≤ y.2 ∧ b (back 0 y) = true} = ∅ from
            eq_empty_of_forall_notMem fun b h => hy (h ha).1]
          exact .empty
      · rw [show {b : BadMask | a = 0 → 1 ≤ y.2 ∧ b (back 0 y) = true} = univ from
          eq_univ_of_forall fun b h => absurd h ha]
        exact .univ
    exact h2.inter (measurableSet_ok w (back a y))

theorem measurableSet_reach (y : Site) : MeasurableSet {b : BadMask | b.reachable y} := by
  rw [show {b : BadMask | b.reachable y} = ⋃ w, {b | Ok b y w} from ext fun b => by
    rw [mem_iUnion]; exact reachable_iff]
  exact .iUnion fun w => measurableSet_ok w y

theorem cut_eq_iff {b : BadMask} {j : ℤ} {n : ℕ} : b.cut j = n ↔
    (b.reachable (j, n) ∧ ∀ i, b.reachable (j, i) → i ≤ n) ∨ (n = 0 ∧ ∀ m : ℕ, ∃ i, b.reachable (j, i) ∧ m < i) := by
  by_cases h : Fin' b j
  · constructor
    · rintro rfl
      exact Or.inl ⟨cut_reach h, fun i hi => le_cut h hi⟩
    · rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
      · exact le_antisymm (h2 _ (cut_reach h)) (le_cut h h1)
      · obtain ⟨M, hM⟩ := h
        obtain ⟨i, hi, hl⟩ := h2 M
        exact absurd (hM hi) (not_le.2 hl)
  · have h0 : b.cut j = 0 := Nat.sSup_of_not_bddAbove h
    rw [h0]
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, fun m => by
        by_contra hn
        push Not at hn
        exact h ⟨m, fun i hi => hn i hi⟩⟩
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · exact absurd ⟨n, fun i hi => h2 i hi⟩ h
      · exact h1.symm

/-- **First clause.** -/
theorem measurable_cut : Measurable BadMask.cut := by
  refine measurable_pi_iff.2 fun j => measurable_to_countable' fun n => ?_
  have hr := fun i : ℕ => measurableSet_reach (j, i)
  rw [show (fun b : BadMask => b.cut j) ⁻¹' {n} = ({b | b.reachable (j, n)} ∩ ⋂ i, ({b | b.reachable (j, i)}ᶜ ∪ {_b | i ≤ n})) ∪
      ({_b | n = 0} ∩ ⋂ m : ℕ, ⋃ i, {b | b.reachable (j, i)} ∩ {_b | m < i}) from ext fun b => by
    simp only [mem_preimage, mem_singleton_iff, cut_eq_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      mem_iUnion, mem_compl_iff, imp_iff_not_or]]
  exact ((hr n).inter (.iInter fun i => (hr i).compl.union (.const _))).union
    ((MeasurableSet.const _).inter (.iInter fun m => .iUnion fun i => (hr i).inter (.const _)))

/-! ### Symmetries -/

theorem reach_map {b b' : BadMask} {f : Site → Site} (hf : ∀ x y, b.move x y → b'.move (f x) (f y))
    (h0 : ∀ i, (f (i, 0)).2 = 0) {y : Site} (h : b.reachable y) : b'.reachable (f y) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨(f (i, 0)).1, by
    rw [show (((f (i, 0)).1, 0) : Site) = f (i, 0) from Prod.ext rfl (h0 i).symm]
    exact hi.lift f hf⟩

theorem reach_shift {b : BadMask} {i j : ℤ} {h : ℕ} (H : (b.shift i).reachable (j, h)) : b.reachable (j + i, h) := by
  refine reach_map (f := fun x => (x.1 + i, x.2)) (fun x y hm => ?_) (fun _ => rfl) H
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by rw [h2]⟩
  · exact Or.inr ⟨h1, by simpa using h2⟩

theorem reach_reflect {b : BadMask} {j : ℤ} {h : ℕ} (H : b.reflect.reachable (j, h)) : b.reachable (-j, h) := by
  refine reach_map (f := fun x => (-x.1, x.2)) (fun x y hm => ?_) (fun _ => rfl) H
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by rw [h2]⟩
  · refine Or.inr ⟨h1, ?_⟩
    show |-x.1 - -y.1| ≤ 1
    rw [show -x.1 - -y.1 = -(x.1 - y.1) by ring, abs_neg]
    exact h2

theorem cut_shift (b : BadMask) (i j : ℤ) : (b.shift i).cut j = b.cut (j + i) := by
  unfold BadMask.cut
  congr 1
  ext h
  refine ⟨reach_shift, fun H => ?_⟩
  have e : (b.shift i).shift (-i) = b := funext fun z => by
    show b (z.1 + -i + i, z.2) = b z
    rw [neg_add_cancel_right]
  have h1 := reach_shift (b := b.shift i) (i := -i) (j := j + i) (h := h) (by rw [e]; exact H)
  rwa [add_neg_cancel_right] at h1

theorem cut_reflect (b : BadMask) (j : ℤ) : b.reflect.cut j = b.cut (-j) := by
  unfold BadMask.cut
  congr 1
  ext h
  refine ⟨reach_reflect, fun H => ?_⟩
  have e : b.reflect.reflect = b := funext fun z => by
    show b (- -z.1, z.2) = b z
    rw [neg_neg]
  have h1 := reach_reflect (b := b.reflect) (j := -j) (h := h) (by rw [e]; exact H)
  rwa [neg_neg] at h1

/-- **Third clause.** Reversal of the time order. -/
theorem visible_reverse {T : BandTests} (hs : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) (e : End) (L D : ℝ) (v : ℤ → Visible) :
    T.visibleMask e L D (BandTests.reverse v) = (T.visibleMask e L D v).reflect := by
  funext z
  have h1 : ∀ (m : ℤ) (h : ℝ), (BandTests.reverse v m).localView h T.view ∉ T.accept ↔
      (v (-m - 1)).localView h T.view ∉ T.accept := fun m h => not_congr (hs _)
  show decide _ = decide _
  refine decide_eq_decide.2 ⟨?_, ?_⟩
  · rintro ⟨m, hm, H⟩
    refine ⟨-m - 1, ?_, (h1 m _).1 H⟩
    rcases hm with rfl | rfl
    · right; show -(z.1 - 1) - 1 = -z.1; ring
    · left; rfl
  · rintro ⟨m, hm, H⟩
    refine ⟨-m - 1, ?_, (h1 _ _).2 (by rwa [show -(-m - 1) - 1 = m by ring])⟩
    rcases hm with rfl | rfl
    · right; show -(-z.1 - 1) - 1 = z.1; ring
    · left; show - -z.1 - 1 = z.1 - 1; ring

/-! ### Random masks -/

theorem aem_decide {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Prop} (hA : NullMeasurableSet {ω | A ω} P) :
    AEMeasurable (fun ω => decide (A ω)) P := by
  obtain ⟨t, -, ht, hts⟩ := hA.exists_measurable_superset_ae_eq
  refine ⟨fun ω => decide (ω ∈ t), measurable_to_bool ?_, ?_⟩
  · rw [show (fun ω => decide (ω ∈ t)) ⁻¹' {true} = t from ext fun ω => by simp]
    exact ht
  · filter_upwards [hts] with ω hω
    exact decide_eq_decide.2 (Eq.to_iff hω.symm)

theorem aem_mask {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → BadMask}
    (h : ∀ z, NullMeasurableSet {ω | B ω z = true} P) : AEMeasurable B P :=
  aemeasurable_pi_iff.2 fun z => (aem_decide (h z)).congr (.of_forall fun ω => by simp)

end IGBlueprint.Lib.N10_10Fin
