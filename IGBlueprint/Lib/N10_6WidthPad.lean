import IGBlueprint.Lib.N10_5Close
import IGBlueprint.Lib.N4_3Probe

/-!
# Node 10.6: outer marks of weight zero

Every integrated evolution whose right marks lie in `[0, b]` extends, after passing to a set of full
measure, to an evolution with the same driver in which `b` is the last right mark, the new marks
having weight zero (`pad_right`). The same holds on the left (`pad_left`), and on both sides
(`pad_both`). The record `Pad` keeps what does not change: the parameter, the driver, the lifetime,
the sums of the weights and of their absolute values, and the weight sitting at the origin.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_6

open N2_6

/-- `S` is an integrated evolution under `P`. -/
def Evo {Ω : Type} {mΩ : MeasurableSpace Ω} {nL nR : ℕ} (S : Proc Ω nL nR) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) : Prop :=
  InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR P F S.W S.VL S.VR S.B S.ζ

/-- The reflected process. -/
def refl {Ω : Type} {nL nR : ℕ} (S : Proc Ω nL nR) : Proc Ω nR nL where
  q := S.q
  xL := -S.xR
  xR := -S.xL
  ρL := S.ρR
  ρR := S.ρL
  W := -S.W
  VL i := -S.VR i
  VR i := -S.VL i
  B := -S.B
  ζ := S.ζ

/-- `S'` is an evolution with ordered marks and the same driver as `S`, on a space over `Ω`. -/
structure Pad {Ω Ω' : Type} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {nL nR nL' nR' : ℕ}
    (S : Proc Ω nL nR) (P : Measure Ω) (S' : Proc Ω' nL' nR') (P' : Measure Ω')
    (F' : Filtration ℝ≥0 mΩ') (φ : Ω' → Ω) : Prop where
  prob : IsProbabilityMeasure P'
  le : ∀ E : Set Ω, P E ≤ P' (φ ⁻¹' E)
  evo : Evo S' P' F'
  ord : InteractingSLE.IsOrderedForceWord S'.xL S'.xR
  q : S'.q = S.q
  W : ∀ t y, S'.W t y = S.W t (φ y)
  ζ : ∀ y, S'.ζ y = S.ζ (φ y)
  sumL : ∑ j, S'.ρL j = ∑ j, S.ρL j
  sumR : ∑ i, S'.ρR i = ∑ i, S.ρR i
  absL : ∑ j, |S'.ρL j| = ∑ j, |S.ρL j|
  absR : ∑ i, |S'.ρR i| = ∑ i, |S.ρR i|
  zeroL : (∑ j, if S'.xL j = 0 then S'.ρL j else 0) = ∑ j, if S.xL j = 0 then S.ρL j else 0
  zeroR : (∑ i, if S'.xR i = 0 then S'.ρR i else 0) = ∑ i, if S.xR i = 0 then S.ρR i else 0

section Basic

variable {Ω Ω₁ Ω₂ : Type} {mΩ : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω₁}
  {m₂ : MeasurableSpace Ω₂} {nL nR nL₁ nR₁ nL₂ nR₂ : ℕ} {S : Proc Ω nL nR} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {S₁ : Proc Ω₁ nL₁ nR₁} {P₁ : Measure Ω₁} {F₁ : Filtration ℝ≥0 m₁}
  {S₂ : Proc Ω₂ nL₂ nR₂} {P₂ : Measure Ω₂} {F₂ : Filtration ℝ≥0 m₂} {φ₁ : Ω₁ → Ω} {φ₂ : Ω₂ → Ω₁}

theorem Pad.rfl' [hP : IsProbabilityMeasure P] (hE : Evo S P F)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR) : Pad S P S P F id :=
  ⟨hP, fun _ => le_rfl, hE, hord, rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Pad.trans (h₁ : Pad S P S₁ P₁ F₁ φ₁) (h₂ : Pad S₁ P₁ S₂ P₂ F₂ φ₂) :
    Pad S P S₂ P₂ F₂ (φ₁ ∘ φ₂) where
  prob := h₂.prob
  le E := (h₁.le E).trans (h₂.le _)
  evo := h₂.evo
  ord := h₂.ord
  q := h₂.q.trans h₁.q
  W t y := (h₂.W t y).trans (h₁.W t _)
  ζ y := (h₂.ζ y).trans (h₁.ζ _)
  sumL := h₂.sumL.trans h₁.sumL
  sumR := h₂.sumR.trans h₁.sumR
  absL := h₂.absL.trans h₁.absL
  absR := h₂.absR.trans h₁.absR
  zeroL := h₂.zeroL.trans h₁.zeroL
  zeroR := h₂.zeroR.trans h₁.zeroR

theorem Evo.refl (hE : Evo S P F) : Evo (refl S) P F :=
  InteractingSLE.IsIntegratedSLEEvolution.reflect hE

theorem ord_refl (h : InteractingSLE.IsOrderedForceWord S.xL S.xR) :
    InteractingSLE.IsOrderedForceWord (refl S).xL (refl S).xR :=
  InteractingSLE.Supp7.G12.isOrderedForceWord_reflect h

theorem Pad.reflect (h : Pad (refl S) P S₁ P₁ F₁ φ₁) : Pad S P (refl S₁) P₁ F₁ φ₁ where
  prob := h.prob
  le := h.le
  evo := h.evo.refl
  ord := ord_refl h.ord
  q := h.q
  W t y := by
    have h1 : S₁.W t y = -S.W t (φ₁ y) := h.W t y
    change -S₁.W t y = _
    rw [h1, neg_neg]
  ζ := h.ζ
  sumL := h.sumR
  sumR := h.sumL
  absL := h.absR
  absR := h.absL
  zeroL := by
    have h1 := h.zeroR
    change (∑ i, if S₁.xR i = 0 then S₁.ρR i else 0) = ∑ j, if -S.xL j = 0 then S.ρL j else 0 at h1
    change (∑ i, if -S₁.xR i = 0 then S₁.ρR i else 0) = _
    simp only [neg_eq_zero] at h1 ⊢
    exact h1
  zeroR := by
    have h1 := h.zeroL
    change (∑ i, if S₁.xL i = 0 then S₁.ρL i else 0) = ∑ j, if -S.xR j = 0 then S.ρR j else 0 at h1
    change (∑ i, if -S₁.xL i = 0 then S₁.ρL i else 0) = _
    simp only [neg_eq_zero] at h1 ⊢
    exact h1

/-- The weight at the origin decides the threshold at the start. -/
theorem threshold_iff (S : Proc Ω nL nR) :
    InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR ↔
      (∑ j, if S.xL j = 0 then S.ρL j else 0) ≤ -2 ∨
        (∑ i, if S.xR i = 0 then S.ρR i else 0) ≤ -2 := by
  unfold InteractingSLE.ForceWord.ThresholdCondition
  rw [Finset.sum_filter, Finset.sum_filter]

theorem Pad.threshold (h : Pad S P S₁ P₁ F₁ φ₁)
    (hS : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR) :
    ¬ InteractingSLE.ForceWord.ThresholdCondition S₁.ρL S₁.ρR 0 S₁.xL S₁.xR := by
  rw [threshold_iff] at hS ⊢
  rw [h.zeroL, h.zeroR]
  exact hS

end Basic

section Right

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- A mark of weight zero at the origin, on a set of full measure. -/
theorem pad_seed {nL nR : ℕ} {S : Proc Ω nL nR} (hE : Evo S P F)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR) (hq : 0 < S.q) (hpos : ∀ i, 0 < S.xR i) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (F' : Filtration ℝ≥0 mΩ')
      (φ : Ω' → Ω) (S' : Proc Ω' nL (nR + 1)), Pad S P S' P' F' φ ∧ S'.xL = S.xL ∧
        S'.xR = (Fin.cons (0 : ℝ) S.xR : Fin (nR + 1) → ℝ) := by
  obtain ⟨G, hG, hPG, hGp⟩ := OnGood.exists_good hE.2.2.2.2
  have hprob := OnGood.isProbabilityMeasure_onG hG hPG
  have hEG := OnGood.evolution_onG hG hPG hE
  obtain ⟨V, hE'⟩ := N2_5.seedRightEvery N2_5.seedNoDefect S.q hq S.xL S.xR S.ρL S.ρR hord hpos
    (OnGood.onG P G) (OnGood.filt F G) _ _ _ _ _ hEG (fun y => hGp y.1 y.2)
  let S' : Proc G nL (nR + 1) :=
    { q := S.q
      xL := S.xL
      xR := (Fin.cons (0 : ℝ) S.xR : Fin (nR + 1) → ℝ)
      ρL := S.ρL
      ρR := (Fin.cons (0 : ℝ) S.ρR : Fin (nR + 1) → ℝ)
      W := fun t y => S.W t y.1
      VL := fun j t y => S.VL j t y.1
      VR := (Fin.cons V (fun i t (y : G) => S.VR i t y.1) : Fin (nR + 1) → ℝ≥0 → G → ℝ)
      B := fun t y => S.B t y.1
      ζ := fun y => S.ζ y.1 }
  have hordS : InteractingSLE.IsOrderedForceWord S.xL
      (Fin.cons (0 : ℝ) S.xR : Fin (nR + 1) → ℝ) := by
    refine ⟨hord.1, hord.2.1, fun a c hac => ?_, fun i => ?_⟩
    · induction a using Fin.cases with
      | zero =>
        induction c using Fin.cases with
        | zero => exact le_rfl
        | succ j => simpa using (hpos j).le
      | succ i =>
        induction c using Fin.cases with
        | zero => exact absurd (le_antisymm hac (Fin.zero_le _)) (Fin.succ_ne_zero i)
        | succ j => simpa using hord.2.2.1 (Fin.succ_le_succ_iff.1 hac)
    · induction i using Fin.cases with
      | zero => simp
      | succ j => simpa using (hpos j).le
  refine ⟨G, inferInstance, OnGood.onG P G, OnGood.filt F G, Subtype.val, S', ?_, rfl, rfl⟩
  refine ⟨hprob, fun E => ?_, hE', hordS, rfl, fun _ _ => rfl, fun _ => rfl, rfl, ?_, rfl, ?_,
    rfl, ?_⟩
  · have hdiff : P (E \ G) = 0 := measure_mono_null (fun ω hω => hω.2) (ae_iff.1 hPG)
    have hinter : P (E ∩ G) = OnGood.onG P G (Subtype.val ⁻¹' E) := by
      rw [OnGood.onG, (MeasurableEmbedding.subtype_coe hG).comap_apply,
        Subtype.image_preimage_coe, inter_comm]
    calc P E ≤ P (E ∩ G) + P (E \ G) := measure_le_inter_add_sdiff _ _ _
      _ = OnGood.onG P G (Subtype.val ⁻¹' E) := by rw [hdiff, add_zero, hinter]
  · change ∑ i, (Fin.cons (0 : ℝ) S.ρR : Fin (nR + 1) → ℝ) i = _
    rw [Fin.sum_univ_succ]
    simp
  · change ∑ i, |(Fin.cons (0 : ℝ) S.ρR : Fin (nR + 1) → ℝ) i| = _
    rw [Fin.sum_univ_succ]
    simp
  · change (∑ i, if (Fin.cons (0 : ℝ) S.xR : Fin (nR + 1) → ℝ) i = 0 then
      (Fin.cons (0 : ℝ) S.ρR : Fin (nR + 1) → ℝ) i else 0) = _
    rw [Fin.sum_univ_succ]
    simp

/-- The outer mark `b` when there is a right mark already. -/
theorem pad_last {nL m : ℕ} {S : Proc Ω nL (m + 1)} (hE : Evo S P F)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR) {b : ℝ} (hb : 0 < b)
    (hxb : ∀ i, S.xR i ≤ b) :
    ∃ (n : ℕ) (S' : Proc Ω nL n) (i : Fin n), Pad S P S' P F id ∧ S'.xL = S.xL ∧
      (∀ j, j ≤ i) ∧ S'.xR i = b := by
  rcases (hxb (Fin.last m)).eq_or_lt with h | h
  · exact ⟨m + 1, S, Fin.last m, Pad.rfl' hE hord, rfl, Fin.le_last, h⟩
  have hky : ∀ j, S.xR j < b → j ≤ Fin.last m := fun j _ => Fin.le_last j
  have hE' := InteractingSLE.Supp7.G12.isIntegratedSLEEvolution_insertPassive hE hord hb h hky
  have hord' := N4_3.ordered_probe hord hb h hky
  let S' : Proc Ω nL (m + 1 + 1) :=
    { q := S.q
      xL := S.xL
      xR := Fin.insertNth (α := fun _ => ℝ) (Fin.last m).succ b S.xR
      ρL := S.ρL
      ρR := Fin.insertNth (α := fun _ => ℝ) (Fin.last m).succ 0 S.ρR
      W := S.W
      VL := S.VL
      VR := Fin.insertNth (α := fun _ => ℝ≥0 → Ω → ℝ) (Fin.last m).succ
        (InteractingSLE.Supp7.G12.passMark b S.ζ S.W (S.VR (Fin.last m))) S.VR
      B := S.B
      ζ := S.ζ }
  refine ⟨m + 1 + 1, S', (Fin.last m).succ, ?_, rfl, fun j => ?_, ?_⟩
  · refine ⟨inferInstance, fun _ => le_rfl, hE', hord', rfl, fun _ _ => rfl, fun _ => rfl, rfl, ?_,
      rfl, ?_, rfl, ?_⟩
    · change ∑ i, Fin.insertNth (α := fun _ => ℝ) (Fin.last m).succ 0 S.ρR i = _
      rw [Fin.sum_univ_succAbove _ (Fin.last m).succ]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add]
    · change ∑ i, |Fin.insertNth (α := fun _ => ℝ) (Fin.last m).succ 0 S.ρR i| = _
      rw [Fin.sum_univ_succAbove _ (Fin.last m).succ]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add, abs_zero]
    · change (∑ i, if Fin.insertNth (α := fun _ => ℝ) (Fin.last m).succ b S.xR i = 0 then
        Fin.insertNth (α := fun _ => ℝ) (Fin.last m).succ 0 S.ρR i else 0) = _
      rw [Fin.sum_univ_succAbove _ (Fin.last m).succ]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ite_self, zero_add]
  · rw [Fin.succ_last]
    exact Fin.le_last j
  · exact Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last m).succ b S.xR

theorem pad_right {nL nR : ℕ} {S : Proc Ω nL nR} (hE : Evo S P F)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR) (hq : 0 < S.q) {b : ℝ} (hb : 0 < b)
    (hxb : ∀ i, S.xR i ≤ b) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (F' : Filtration ℝ≥0 mΩ')
      (φ : Ω' → Ω) (n : ℕ) (S' : Proc Ω' nL n) (i : Fin n), Pad S P S' P' F' φ ∧ S'.xL = S.xL ∧
        (∀ j, j ≤ i) ∧ S'.xR i = b := by
  rcases nR with _ | m
  · obtain ⟨Ω', mΩ', P', F', φ, S₁, h1, h2, h3⟩ := pad_seed hE hord hq fun i => i.elim0
    haveI := h1.prob
    have hxb' : ∀ i, S₁.xR i ≤ b := fun i => by
      rw [h3]
      induction i using Fin.cases with
      | zero => simpa using hb.le
      | succ j => exact j.elim0
    obtain ⟨n, S', i, h4, h5, h6, h7⟩ := pad_last h1.evo h1.ord hb hxb'
    exact ⟨Ω', mΩ', P', F', φ ∘ id, n, S', i, h1.trans h4, h5.trans h2, h6, h7⟩
  · obtain ⟨n, S', i, h4, h5, h6, h7⟩ := pad_last hE hord hb hxb
    exact ⟨Ω, mΩ, P, F, id, n, S', i, h4, h5, h6, h7⟩

theorem pad_left {nL nR : ℕ} {S : Proc Ω nL nR} (hE : Evo S P F)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR) (hq : 0 < S.q) {b : ℝ} (hb : 0 < b)
    (hxb : ∀ j, -b ≤ S.xL j) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (F' : Filtration ℝ≥0 mΩ')
      (φ : Ω' → Ω) (n : ℕ) (S' : Proc Ω' n nR) (j : Fin n), Pad S P S' P' F' φ ∧ S'.xR = S.xR ∧
        (∀ i, i ≤ j) ∧ S'.xL j = -b := by
  obtain ⟨Ω', mΩ', P', F', φ, n, S', i, h1, h2, h3, h4⟩ :=
    pad_right (S := refl S) hE.refl (ord_refl hord) hq hb fun j => by
      change -S.xL j ≤ b
      linarith [hxb j]
  refine ⟨Ω', mΩ', P', F', φ, n, refl S', i, h1.reflect, ?_, h3, ?_⟩
  · change -S'.xL = S.xR
    rw [h2]
    exact neg_neg S.xR
  · change -S'.xR i = -b
    rw [h4]

/-- **Outer marks.** The evolution extends to one with outermost marks `-b` and `b`. -/
theorem pad_both {nL nR : ℕ} {S : Proc Ω nL nR} (hE : Evo S P F)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR) (hq : 0 < S.q) {b : ℝ} (hb : 0 < b)
    (hxL : ∀ j, -b ≤ S.xL j) (hxR : ∀ i, S.xR i ≤ b) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (F' : Filtration ℝ≥0 mΩ')
      (φ : Ω' → Ω) (nL' nR' : ℕ) (S' : Proc Ω' nL' nR') (j : Fin nL') (i : Fin nR'),
      Pad S P S' P' F' φ ∧ (∀ j', j' ≤ j) ∧ (∀ i', i' ≤ i) ∧ S'.xL j = -b ∧ S'.xR i = b := by
  obtain ⟨Ω₁, m₁, P₁, F₁, φ₁, n₁, S₁, i, h1, h2, h3, h4⟩ := pad_right hE hord hq hb hxR
  haveI := h1.prob
  obtain ⟨Ω₂, m₂, P₂, F₂, φ₂, n₂, S₂, j, h5, h6, h7, h8⟩ :=
    pad_left h1.evo h1.ord (by rw [h1.q]; exact hq) hb fun j => by
      rw [h2]
      exact hxL j
  refine ⟨Ω₂, m₂, P₂, F₂, φ₁ ∘ φ₂, n₂, n₁, S₂, j, i, h1.trans h5, h7, h3, h8, ?_⟩
  rw [h6]
  exact h4

end Right

end IGBlueprint.Lib.N10_6
