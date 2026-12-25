import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib
import MoT.AncLen

/-!
# 13.M, part B: positions on a bank of a labelled chain

`bankPos γ e s m x` is strictly increasing in the order "first the entry, then the point", and continuous in the point, if the lengths of the bank are
diffuse with full support and the positions are finite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc

variable {γ : ℝ} {e : RawChain HField} {s : Side} {m m' : ℕ} {x x' : ℝ}

/-- Every field of the chain has a length on the bank `s`, without atoms and with full support. -/
def Full (γ : ℝ) (e : RawChain HField) (s : Side) : Prop := ∀ m l g, e m = some (l, g) → diffuseSupport (Ioi 0) (bankLen γ g s)

/-- All positions on the bank `s` are finite. -/
def FinPos (γ : ℝ) (e : RawChain HField) (s : Side) : Prop := ∀ m x, (e m).isSome → 0 < x → bankPos γ e s m x < ⊤

theorem Full.at (h : Full γ e s) (hm : (e m).isSome) : diffuseSupport (Ioi 0) (bankLen γ (fieldAt e m) s) := by
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  have : fieldAt e m = g := by simp [fieldAt, hg]
  rw [this]; exact h m l g hg

theorem pos_eq (γ : ℝ) (e : RawChain HField) (s : Side) (m : ℕ) (x : ℝ) :
    bankPos γ e s m x = prefixLen γ e s m + bankLen γ (fieldAt e m) s (Ioc 0 x) := rfl

theorem pos_mono (h : x ≤ x') : bankPos γ e s m x ≤ bankPos γ e s m x' :=
  add_le_add le_rfl (measure_mono (Ioc_subset_Ioc_right h))

/-- Strictly increasing inside one entry. -/
theorem pos_lt_same (hF : Full γ e s) (hf : FinPos γ e s) (hm : (e m).isSome) (hx : 0 < x) (h : x < x') :
    bankPos γ e s m x < bankPos γ e s m x' := by
  have h1 := hf m x hm hx
  have h2 : 0 < bankLen γ (fieldAt e m) s (Ioo x x') :=
    (hF.at hm).2 _ (fun y hy => hx.trans hy.1) isOpen_Ioo (nonempty_Ioo.2 h)
  rw [pos_eq] at h1 ⊢
  rw [pos_eq]
  have h3 : bankLen γ (fieldAt e m) s (Ioc 0 x) + bankLen γ (fieldAt e m) s (Ioo x x') ≤ bankLen γ (fieldAt e m) s (Ioc 0 x') := by
    rw [← measure_union (disjoint_left.2 fun y hy hy' => not_lt.2 hy.2 hy'.1) measurableSet_Ioo]
    exact measure_mono (union_subset (Ioc_subset_Ioc_right h.le) fun y hy => ⟨hx.trans hy.1, hy.2.le⟩)
  calc _ < prefixLen γ e s m + bankLen γ (fieldAt e m) s (Ioc 0 x) + bankLen γ (fieldAt e m) s (Ioo x x') :=
        ENNReal.lt_add_right h1.ne h2.ne'
    _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl h3

/-- The entries before `m`, and `m` itself, come before `m'`. -/
theorem prefix_add_le (hm : (e m).isSome) (h : lab e m < lab e m') :
    prefixLen γ e s m + bankTotal γ (fieldAt e m) s ≤ prefixLen γ e s m' := by
  unfold prefixLen
  rw [← tsum_ite_eq m fun _ => bankTotal γ (fieldAt e m) s, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : j = m
  · subst hj
    simp [hm, h]
  · by_cases h1 : (e j).isSome ∧ lab e j < lab e m
    · have h2 : (e j).isSome ∧ lab e j < lab e m' := ⟨h1.1, h1.2.trans h⟩
      simp [hj, h1, h2]
    · simp [hj, h1]

/-- Strictly increasing from entry to entry. -/
theorem pos_lt_of_lab (hF : Full γ e s) (hf : FinPos γ e s) (hm : (e m).isSome) (hm' : (e m').isSome) (hx : 0 < x) (hx' : 0 < x')
    (h : lab e m < lab e m') : bankPos γ e s m x < bankPos γ e s m' x' := by
  have h2 : 0 < bankLen γ (fieldAt e m') s (Ioc 0 x') :=
    ((hF.at hm').2 _ (fun y hy => hy.1) isOpen_Ioo (nonempty_Ioo.2 hx')).trans_le (measure_mono Ioo_subset_Ioc_self)
  calc _ < bankPos γ e s m x + bankLen γ (fieldAt e m') s (Ioc 0 x') := ENNReal.lt_add_right (hf m x hm hx).ne h2.ne'
    _ ≤ _ := by
      rw [pos_eq γ e s m']
      refine add_le_add ((add_le_add le_rfl (measure_mono (subset_univ _))).trans (prefix_add_le hm h)) le_rfl

/-- Continuous from the right. -/
theorem pos_right (hf : FinPos γ e s) (hm : (e m).isSome) (hx : 0 < x) {w : ℝ≥0∞} (h : bankPos γ e s m x < w) :
    ∃ x' > x, bankPos γ e s m x' < w := by
  let μ := bankLen γ (fieldAt e m) s
  have h1 : Tendsto (fun n : ℕ => μ (Ioc 0 (x + 1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ (⋂ n : ℕ, Ioc 0 (x + 1 / ((n : ℝ) + 1))))) := by
    refine tendsto_measure_iInter_atTop (fun _ => measurableSet_Ioc.nullMeasurableSet) (fun n k hnk => ?_) ⟨0, ?_⟩
    · exact Ioc_subset_Ioc_right (by have := Nat.one_div_le_one_div (α := ℝ) hnk; linarith)
    · have := hf m (x + 1 / (((0 : ℕ) : ℝ) + 1)) hm (by positivity)
      exact (lt_of_le_of_lt le_add_self this).ne
  have h2 : (⋂ n : ℕ, Ioc 0 (x + 1 / ((n : ℝ) + 1))) = Ioc 0 x := by
    ext y
    simp only [mem_iInter, mem_Ioc]
    refine ⟨fun hy => ⟨(hy 0).1, le_of_forall_pos_lt_add fun ε hε => ?_⟩, fun hy n => ⟨hy.1, hy.2.trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (hy n).2.trans_lt (by linarith)
  rw [h2] at h1
  have h3 := (h1.const_add (prefixLen γ e s m)).eventually (gt_mem_nhds h)
  obtain ⟨n, hn⟩ := h3.exists
  exact ⟨_, lt_add_of_pos_right x (Nat.one_div_pos_of_nat (α := ℝ) (n := n)), hn⟩

/-- Continuous from the left. -/
theorem pos_left (hF : Full γ e s) (hm : (e m).isSome) (hx : 0 < x) {w : ℝ≥0∞} (h : w < bankPos γ e s m x) :
    ∃ x', 0 < x' ∧ x' < x ∧ w < bankPos γ e s m x' := by
  let μ := bankLen γ (fieldAt e m) s
  let a : ℕ → ℝ := fun n => x - x / ((n : ℝ) + 2)
  have ha : ∀ n, 0 < a n ∧ a n < x := fun n => by
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : x / ((n : ℝ) + 2) < x := div_lt_self hx (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    exact ⟨by show 0 < x - _; linarith, by show x - _ < x; linarith [div_pos hx h1]⟩
  have h1 : Tendsto (fun n : ℕ => μ (Ioc 0 (a n))) atTop (𝓝 (μ (⋃ n : ℕ, Ioc 0 (a n)))) := by
    refine tendsto_measure_iUnion_atTop fun n k hnk => Ioc_subset_Ioc_right ?_
    have h3 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    have : x / ((k : ℝ) + 2) ≤ x / ((n : ℝ) + 2) := div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
    show x - _ ≤ x - _
    linarith
  have hl : Tendsto a atTop (𝓝 x) := by
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := x)).div_atTop h3)
  have h2 : (⋃ n : ℕ, Ioc 0 (a n)) = Ioo 0 x := by
    ext y
    simp only [mem_iUnion, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨n, hy, hy'⟩; exact ⟨hy, hy'.trans_lt (ha n).2⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨n, hn⟩ := (hl.eventually (lt_mem_nhds hy')).exists
      exact ⟨n, hy, hn.le⟩
  have h4 : μ (Ioo 0 x) = μ (Ioc 0 x) := by
    refine le_antisymm (measure_mono Ioo_subset_Ioc_self) ?_
    rw [← Ioo_insert_right hx, insert_eq]
    refine (measure_union_le _ _).trans ?_
    rw [show μ {x} = 0 from (hF.at hm).1 x, zero_add]
  rw [h2, h4] at h1
  obtain ⟨n, hn⟩ := ((h1.const_add (prefixLen γ e s m)).eventually (lt_mem_nhds h)).exists
  exact ⟨a n, (ha n).1, (ha n).2, hn⟩

end MoT.S13M
