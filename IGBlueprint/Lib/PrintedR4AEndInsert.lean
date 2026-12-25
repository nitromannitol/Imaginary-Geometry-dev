import InteractingSLE.Spec.Sec2.Assembly2Life

/-!
# Inserting one force point into a word
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndInsert

variable {n nL nR : ℕ}

/-- The number of right points at or before `y`. -/
def cntR (r : Fin n → ℝ) (y : ℝ) : ℕ := ∑ i, if r i ≤ y then 1 else 0

/-- The number of left points at or before `y`. -/
def cntL (r : Fin n → ℝ) (y : ℝ) : ℕ := ∑ i, if y ≤ r i then 1 else 0

theorem lt_card_filter_iff (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i k, k ≤ i → p i → p k) (i : Fin n) :
    (i : ℕ) < (Finset.univ.filter p).card ↔ p i := by
  constructor
  · intro h
    by_contra hi
    have hsub : Finset.univ.filter p ⊆ Finset.Iio i := fun k hk => by
      rw [Finset.mem_Iio]
      exact lt_of_not_ge fun h' => hi (hp k i h' (Finset.mem_filter.1 hk).2)
    have h' := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h'
    omega
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter p := fun k hk =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hp i k (Finset.mem_Iic.1 hk) hi⟩
    have h' := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h'
    omega

theorem lt_cntR_iff {r : Fin n → ℝ} (hr : Monotone r) (y : ℝ) (i : Fin n) :
    (i : ℕ) < cntR r y ↔ r i ≤ y := by
  unfold cntR
  rw [← Finset.card_filter]
  exact lt_card_filter_iff (fun i => r i ≤ y) (fun _ _ h h' => (hr h).trans h') i

theorem lt_cntL_iff {r : Fin n → ℝ} (hr : Antitone r) (y : ℝ) (i : Fin n) :
    (i : ℕ) < cntL r y ↔ y ≤ r i := by
  unfold cntL
  rw [← Finset.card_filter]
  exact lt_card_filter_iff (fun i => y ≤ r i) (fun _ _ h h' => h'.trans (hr h)) i

theorem cntR_lt (r : Fin n → ℝ) (y : ℝ) : cntR r y < n + 1 := by
  unfold cntR
  rw [← Finset.card_filter]
  exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))

theorem cntL_lt (r : Fin n → ℝ) (y : ℝ) : cntL r y < n + 1 := by
  unfold cntL
  rw [← Finset.card_filter]
  exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))

theorem mono_insertNth {α : Type*} [Preorder α] (j : Fin (n + 1)) (y : α) (r : Fin n → α)
    (hr : Monotone r) (h1 : ∀ i : Fin n, (i : ℕ) < j → r i ≤ y)
    (h2 : ∀ i : Fin n, (j : ℕ) ≤ i → y ≤ r i) :
    Monotone (Fin.insertNth (α := fun _ => α) j y r) := by
  have hlo : ∀ i : Fin n, j.succAbove i ≤ j → (i : ℕ) < j := fun i h => by
    by_contra hc
    have hc' : j ≤ i.castSucc := Fin.le_def.2 (by simpa using not_lt.1 hc)
    rw [Fin.succAbove_of_le_castSucc _ _ hc', Fin.le_def, Fin.val_succ] at h
    omega
  have hhi : ∀ i : Fin n, j ≤ j.succAbove i → (j : ℕ) ≤ i := fun i h => by
    by_contra hc
    have hc' : i.castSucc < j := Fin.lt_def.2 (by simpa using not_le.1 hc)
    rw [Fin.succAbove_of_castSucc_lt _ _ hc', Fin.le_def, Fin.val_castSucc] at h
    omega
  intro a b
  refine Fin.succAboveCases j ?_ (fun i => ?_) a <;> refine Fin.succAboveCases j ?_ (fun k => ?_) b
    <;> intro hab
  · exact le_rfl
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact h2 k (hhi k hab)
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact h1 i (hlo i hab)
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    exact hr (Fin.succAbove_le_succAbove_iff.1 hab)

/-- A point away from `w` does not change the weight sitting at `w`. -/
theorem sum_filter_insertNth (j : Fin (n + 1)) (y w ρ0 : ℝ) (v ρ : Fin n → ℝ) (hy : y ≠ w) :
    ∑ i ∈ Finset.univ.filter (fun i => Fin.insertNth (α := fun _ => ℝ) j y v i = w),
        Fin.insertNth (α := fun _ => ℝ) j ρ0 ρ i
      = ∑ i ∈ Finset.univ.filter (fun i => v i = w), ρ i := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, if_neg hy, zero_add]

/-- A word which is always good. -/
def dflt : MWord nL nR := (fun _ => -1, fun _ => 1)

theorem good_dflt (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : GoodWord ρL ρR (dflt (nL := nL)) := by
  refine ⟨fun _ _ => by norm_num [dflt], ⟨fun _ _ _ => le_rfl, fun _ => by norm_num [dflt],
    fun _ _ _ => le_rfl, fun _ => by norm_num [dflt]⟩, ?_⟩
  unfold ForceWord.ThresholdCondition dflt
  norm_num

theorem good_insR {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {rL : Fin nL → ℝ} {rR : Fin nR → ℝ}
    (h : GoodWord ρL ρR (rL, rR)) {y ρ0 : ℝ} (hy : 0 < y) (j : Fin (nR + 1))
    (hj : (j : ℕ) = cntR rR y) :
    GoodWord ρL (Fin.insertNth (α := fun _ => ℝ) j ρ0 ρR)
      (rL, Fin.insertNth (α := fun _ => ℝ) j y rR) := by
  obtain ⟨hs, ⟨hL, hL0, hR, hR0⟩, hthr⟩ := h
  have hmono : Monotone (Fin.insertNth (α := fun _ => ℝ) j y rR) := by
    refine mono_insertNth j y rR hR (fun i hi => ?_) fun i hi => ?_
    · exact (lt_cntR_iff hR y i).1 (hj ▸ hi)
    · refine le_of_lt (lt_of_not_ge fun hc => ?_)
      exact absurd ((lt_cntR_iff hR y i).2 hc) (not_lt.2 (hj ▸ hi))
  have hpos : ∀ k, 0 ≤ Fin.insertNth (α := fun _ => ℝ) j y rR k := by
    refine Fin.succAboveCases j ?_ fun i => ?_
    · rw [Fin.insertNth_apply_same]; exact hy.le
    · rw [Fin.insertNth_apply_succAbove]; exact hR0 i
  refine ⟨fun i => ?_, ⟨hL, hL0, hmono, hpos⟩, ?_⟩
  · refine Fin.succAboveCases j ?_ fun k => ?_
    · change rL i < Fin.insertNth (α := fun _ => ℝ) j y rR j
      rw [Fin.insertNth_apply_same]; exact lt_of_le_of_lt (hL0 i) hy
    · change rL i < Fin.insertNth (α := fun _ => ℝ) j y rR (j.succAbove k)
      rw [Fin.insertNth_apply_succAbove]; exact hs i k
  · unfold ForceWord.ThresholdCondition at hthr ⊢
    dsimp only at hthr ⊢
    rwa [sum_filter_insertNth j y 0 ρ0 rR ρR hy.ne']

theorem good_insL {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {rL : Fin nL → ℝ} {rR : Fin nR → ℝ}
    (h : GoodWord ρL ρR (rL, rR)) {y ρ0 : ℝ} (hy : y < 0) (j : Fin (nL + 1))
    (hj : (j : ℕ) = cntL rL y) :
    GoodWord (Fin.insertNth (α := fun _ => ℝ) j ρ0 ρL) ρR
      (Fin.insertNth (α := fun _ => ℝ) j y rL, rR) := by
  obtain ⟨hs, ⟨hL, hL0, hR, hR0⟩, hthr⟩ := h
  have hanti : Antitone (Fin.insertNth (α := fun _ => ℝ) j y rL) := by
    refine mono_insertNth (α := ℝᵒᵈ) j y rL hL (fun i hi => ?_) fun i hi => ?_
    · exact (lt_cntL_iff hL y i).1 (hj ▸ hi)
    · change rL i ≤ y
      refine le_of_lt (lt_of_not_ge fun hc => ?_)
      exact absurd ((lt_cntL_iff hL y i).2 hc) (not_lt.2 (hj ▸ hi))
  have hneg : ∀ k, Fin.insertNth (α := fun _ => ℝ) j y rL k ≤ 0 := by
    refine Fin.succAboveCases j ?_ fun i => ?_
    · rw [Fin.insertNth_apply_same]; exact hy.le
    · rw [Fin.insertNth_apply_succAbove]; exact hL0 i
  refine ⟨fun l k => ?_, ⟨hanti, hneg, hR, hR0⟩, ?_⟩
  · revert l
    refine Fin.succAboveCases j ?_ fun i => ?_
    · change Fin.insertNth (α := fun _ => ℝ) j y rL j < rR k
      rw [Fin.insertNth_apply_same]; exact lt_of_lt_of_le hy (hR0 k)
    · change Fin.insertNth (α := fun _ => ℝ) j y rL (j.succAbove i) < rR k
      rw [Fin.insertNth_apply_succAbove]; exact hs i k
  · unfold ForceWord.ThresholdCondition at hthr ⊢
    dsimp only at hthr ⊢
    rwa [sum_filter_insertNth j y 0 ρ0 rL ρL hy.ne]

variable {Ω : Type*} {m : MeasurableSpace Ω}

theorem measurable_insertNth (j : Fin (n + 1)) {y : Ω → ℝ} {r : Ω → Fin n → ℝ}
    (hy : Measurable y) (hr : Measurable r) :
    Measurable fun ω => (Fin.insertNth (α := fun _ => ℝ) j (y ω) (r ω) : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.2 (Fin.succAboveCases j ?_ fun i => ?_)
  · simp only [Fin.insertNth_apply_same]; exact hy
  · simp only [Fin.insertNth_apply_succAbove]; exact (measurable_pi_apply i).comp hr

theorem measurable_cntR {r : Ω → Fin n → ℝ} {y : Ω → ℝ} (hr : Measurable r) (hy : Measurable y) :
    Measurable fun ω => cntR (r ω) (y ω) :=
  Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_le ((measurable_pi_apply i).comp hr) hy) measurable_const measurable_const

theorem measurable_cntL {r : Ω → Fin n → ℝ} {y : Ω → ℝ} (hr : Measurable r) (hy : Measurable y) :
    Measurable fun ω => cntL (r ω) (y ω) :=
  Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_le hy ((measurable_pi_apply i).comp hr)) measurable_const measurable_const

/-- The candidate word where it is wanted and good, the default word elsewhere. -/
def pick (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (s : Set Ω) (f : Ω → MWord nL nR) (ω : Ω) :
    MWord nL nR :=
  if ω ∈ s ∧ GoodWord ρL ρR (f ω) then f ω else dflt

theorem good_pick (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (s : Set Ω) (f : Ω → MWord nL nR) (ω : Ω) :
    GoodWord ρL ρR (pick ρL ρR s f ω) := by
  unfold pick
  split_ifs with h
  exacts [h.2, good_dflt ρL ρR]

theorem pick_eq {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {s : Set Ω} {f : Ω → MWord nL nR} {ω : Ω}
    (hs : ω ∈ s) (hg : GoodWord ρL ρR (f ω)) : pick ρL ρR s f ω = f ω :=
  if_pos ⟨hs, hg⟩

theorem measurable_pick (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {s : Set Ω} {f : Ω → MWord nL nR}
    (hs : MeasurableSet s) (hf : Measurable f) : Measurable (pick ρL ρR s f) :=
  Measurable.ite (hs.inter (measurableSet_goodWord.preimage hf)) hf measurable_const

end IGBlueprint.PrintedIV.EndInsert
