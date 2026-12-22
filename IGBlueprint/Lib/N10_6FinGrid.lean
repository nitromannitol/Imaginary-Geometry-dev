import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 10.6, part B: the first good level of a clock grid

`gridStop δ D` cuts a curve at the first level `(j + 1) δ` of its clock at which the prefix lies in
the set `D j`. For measurable sets `D j` this is a valid prefix stop (`gridStop_valid`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.StrongMarkov

local notation "I" => unitInterval

/-- The level `(j + 1) δ`. -/
def lv (δ : ℝ) (j : ℕ) : ℝ := (j + 1) * δ

theorem lv_pos {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : 0 < lv δ j := by unfold lv; positivity

theorem lv_mono {δ : ℝ} (hδ : 0 < δ) {i j : ℕ} (h : i ≤ j) : lv δ i ≤ lv δ j := by
  unfold lv
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr

/-- The prefix at clock level `ℓ`. -/
def pre (ℓ : ℝ) (c : Curve) : Curve := c.part 0 (ℓ / Lc c)

theorem measurable_pre (ℓ : ℝ) : Measurable (pre ℓ) :=
  measurable_part_of (measurable_const.div measurable_Lc)

/-- The curves whose prefix at level `j` is good. -/
def lvHit (δ : ℝ) (D : ℕ → Set Curve) (j : ℕ) : Set Curve :=
  {c | lv δ j ≤ Lc c ∧ pre (lv δ j) c ∈ D j}

/-- The curves whose first good level is `j`. -/
def lvFirst (δ : ℝ) (D : ℕ → Set Curve) (j : ℕ) : Set Curve :=
  {c | c ∈ lvHit δ D j ∧ ∀ i < j, c ∉ lvHit δ D i}

/-- The cut at the first good level. -/
def gridStop (δ : ℝ) (D : ℕ → Set Curve) : PrefixStop where
  hits := {c | ∃ j, c ∈ lvHit δ D j}
  cut c := if h : ∃ j, c ∈ lvHit δ D j then pre (lv δ (Nat.find h)) c else c

variable {δ : ℝ} {D : ℕ → Set Curve}

theorem exists_first {c : Curve} (h : c ∈ (gridStop δ D).hits) : ∃ j, c ∈ lvFirst δ D j := by
  have h' : ∃ j, c ∈ lvHit δ D j := h
  exact ⟨Nat.find h', Nat.find_spec h', fun i hi => Nat.find_min h' hi⟩

theorem cut_first {c : Curve} {j : ℕ} (h : c ∈ lvFirst δ D j) :
    (gridStop δ D).cut c = pre (lv δ j) c := by
  have h' : ∃ j, c ∈ lvHit δ D j := ⟨j, h.1⟩
  show (if h : ∃ j, c ∈ lvHit δ D j then pre (lv δ (Nat.find h)) c else c) = _
  rw [dite_eq_left h']
  have : Nat.find h' = j := (Nat.find_eq_iff h').2 ⟨h.1, h.2⟩
  rw [this]

theorem measurableSet_lvHit (hD : ∀ j, MeasurableSet (D j)) (j : ℕ) :
    MeasurableSet (lvHit δ D j) :=
  (measurableSet_le measurable_const measurable_Lc).inter (measurable_pre _ (hD j))

theorem measurableSet_lvFirst (hD : ∀ j, MeasurableSet (D j)) (j : ℕ) :
    MeasurableSet (lvFirst δ D j) := by
  have e : lvFirst δ D j = lvHit δ D j ∩ ⋂ i, ⋂ _ : i < j, (lvHit δ D i)ᶜ := by
    ext c; simp [lvFirst]
  rw [e]
  exact (measurableSet_lvHit hD j).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurableSet_lvHit hD i).compl)

/-- Two curves with a common prefix at level `j` have the same prefixes below it. -/
theorem pre_ext (hδ : 0 < δ) {c d : Curve} {j : ℕ} (hc : lv δ j ≤ Lc c)
    (hd : (pre (lv δ j) c).Prefix d) :
    lv δ j ≤ Lc d ∧ ∀ i ≤ j, pre (lv δ i) d = pre (lv δ i) c := by
  have hval : ∀ i, (clockStop (lv δ i)).Valid := fun i => clockStop_valid (lv_pos hδ i)
  have key : ∀ i ≤ j, d ∈ (clockStop (lv δ i)).hits ∧
      (clockStop (lv δ i)).cut d = (clockStop (lv δ i)).cut c := by
    intro i hi
    have hci : lv δ i ≤ Lc c := (lv_mono hδ hi).trans hc
    have hLc : 0 < Lc c := (lv_pos hδ i).trans_le hci
    refine ((hval i).2.2 c hci).2 d ?_
    rw [clockStop_cut hci]
    refine prefix_trans (prefix_part ?_ ?_ ?_) hd
    · exact ⟨(div_pos (lv_pos hδ i) hLc).le, (div_le_one hLc).2 hci⟩
    · exact ⟨(div_pos (lv_pos hδ j) hLc).le, (div_le_one hLc).2 hc⟩
    · exact div_le_div_of_nonneg_right (lv_mono hδ hi) hLc.le
  refine ⟨(key j le_rfl).1, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := key i hi
  rw [clockStop_cut h1, clockStop_cut ((lv_mono hδ hi).trans hc)] at h2
  exact h2

/-- **The grid stop is valid.** -/
theorem gridStop_valid (hδ : 0 < δ) (hD : ∀ j, MeasurableSet (D j)) : (gridStop δ D).Valid := by
  have hhits : (gridStop δ D).hits = ⋃ j, lvHit δ D j := by
    ext c; simp only [mem_iUnion]; rfl
  have hhm : MeasurableSet (gridStop δ D).hits := by
    rw [hhits]; exact MeasurableSet.iUnion fun j => measurableSet_lvHit hD j
  refine ⟨hhm, ?_, fun c hc => ?_⟩
  · intro A hA
    have e : (gridStop δ D).cut ⁻¹' A =
        (⋃ j, lvFirst δ D j ∩ pre (lv δ j) ⁻¹' A) ∪ ((gridStop δ D).hitsᶜ ∩ A) := by
      ext c
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      constructor
      · intro h
        by_cases hc : c ∈ (gridStop δ D).hits
        · obtain ⟨j, hj⟩ := exists_first hc
          exact Or.inl ⟨j, hj, by rwa [← cut_first hj]⟩
        · refine Or.inr ⟨hc, ?_⟩
          have : (gridStop δ D).cut c = c := dite_eq_right hc
          rwa [this] at h
      · rintro (⟨j, hj, h⟩ | ⟨hc, h⟩)
        · rwa [cut_first hj]
        · have : (gridStop δ D).cut c = c := dite_eq_right hc
          rwa [this]
    rw [e]
    exact (MeasurableSet.iUnion fun j => (measurableSet_lvFirst hD j).inter
      (measurable_pre _ hA)).union (hhm.compl.inter hA)
  · obtain ⟨j, hj⟩ := exists_first hc
    rw [cut_first hj]
    have hLj := hj.1.1
    have hLc : 0 < Lc c := (lv_pos hδ j).trans_le hLj
    refine ⟨prefix_self_part ⟨(div_pos (lv_pos hδ j) hLc).le, (div_le_one hLc).2 hLj⟩,
      fun d hd => ?_⟩
    obtain ⟨h1, h2⟩ := pre_ext hδ hLj hd
    have hdj : d ∈ lvFirst δ D j := by
      refine ⟨⟨h1, by rw [h2 j le_rfl]; exact hj.1.2⟩, fun i hi hdi => ?_⟩
      exact hj.2 i hi ⟨(lv_mono hδ hi.le).trans hLj, by rw [← h2 i hi.le]; exact hdi.2⟩
    exact ⟨⟨j, hdj.1⟩, by rw [cut_first hdj, h2 j le_rfl]⟩

end IGBlueprint.Lib.N10_6Fin
