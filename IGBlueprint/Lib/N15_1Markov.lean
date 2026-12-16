import IGBlueprint.Lib.StageMarkovM2
import IGBlueprint.Lib.StageLaw

/-!
# Node 15.1: the stage Markov property at rational times

The probabilistic step of the clause "no simple piece" (IG.tex 7092-7100): at rational times the
future of a stage, read in its restart chart, is a chord of the restarted word.

* `ready_reword_of_path`: before the lifetime the restarted word `a.reword w t` is ready (ordered,
  and not at the threshold), read from the frozen path conditions at `t`.
* `measurableSet_ready_reword`, `ae_ready_reword`: this holds almost surely under the stage law.
* `ae_rpath_of`: an almost sure property of the chords of every ready word holds almost surely for
  the restarted path at a fixed time before the lifetime (`stage_markov_restart`).
* `ae_rpath_rat_of`: simultaneously at all positive rational times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1M

open IGBlueprint IGBlueprint.Lib.StageMarkov

/-! ### The restarted word -/

section Reword

variable {w : Word} {a : Stage} {t : ℝ≥0}

theorem length_left_rw : (a.reword w t).left.length = w.left.length := List.length_ofFn

theorem length_right_rw : (a.reword w t).right.length = w.right.length := List.length_ofFn

theorem xL_rw (i : Fin (a.reword w t).left.length) :
    (a.reword w t).xL i = a.toDrive.left w (Fin.cast length_left_rw i) t - a.W t :=
  congrArg Prod.fst (List.get_ofFn (fun i => (a.toDrive.left w i t - a.W t, w.ρL i)) i)

theorem xR_rw (j : Fin (a.reword w t).right.length) :
    (a.reword w t).xR j = a.toDrive.right w (Fin.cast length_right_rw j) t - a.W t :=
  congrArg Prod.fst (List.get_ofFn (fun j => (a.toDrive.right w j t - a.W t, w.ρR j)) j)

theorem ρL_rw (i : Fin (a.reword w t).left.length) :
    (a.reword w t).ρL i = w.ρL (Fin.cast length_left_rw i) := by
  have h := congrArg Prod.snd (List.get_ofFn (fun i => (a.toDrive.left w i t - a.W t, w.ρL i)) i)
  exact h

theorem ρR_rw (j : Fin (a.reword w t).right.length) :
    (a.reword w t).ρR j = w.ρR (Fin.cast length_right_rw j) := by
  have h := congrArg Prod.snd (List.get_ofFn (fun j => (a.toDrive.right w j t - a.W t, w.ρR j)) j)
  exact h

/-- Readiness only depends on the reindexed data. -/
theorem ready_cast_iff {n n' m m' : ℕ} (h : n' = n) (h' : m' = m)
    (xL ρL : Fin n → ℝ) (xR ρR : Fin m → ℝ) :
    (InteractingSLE.IsOrderedForceWord (fun i : Fin n' => xL (Fin.cast h i))
        (fun j : Fin m' => xR (Fin.cast h' j)) ∧
      ¬ InteractingSLE.ForceWord.ThresholdCondition (fun i : Fin n' => ρL (Fin.cast h i))
        (fun j : Fin m' => ρR (Fin.cast h' j)) 0 (fun i : Fin n' => xL (Fin.cast h i))
        (fun j : Fin m' => xR (Fin.cast h' j))) ↔
    (InteractingSLE.IsOrderedForceWord xL xR ∧
      ¬ InteractingSLE.ForceWord.ThresholdCondition ρL ρR 0 xL xR) := by
  subst h h'
  rfl

/-- The threshold at a shifted state. -/
theorem threshold_sub_iff {n m : ℕ} (ρL : Fin n → ℝ) (ρR : Fin m → ℝ) (w0 : ℝ)
    (vL : Fin n → ℝ) (vR : Fin m → ℝ) :
    InteractingSLE.ForceWord.ThresholdCondition ρL ρR 0 (fun j => vL j - w0)
        (fun j => vR j - w0) ↔
      InteractingSLE.ForceWord.ThresholdCondition ρL ρR w0 vL vR := by
  have e1 : (Finset.univ.filter fun i => vL i - w0 = 0) = Finset.univ.filter fun i => vL i = w0 :=
    Finset.filter_congr fun i _ => sub_eq_zero
  have e2 : (Finset.univ.filter fun i => vR i - w0 = 0) = Finset.univ.filter fun i => vR i = w0 :=
    Finset.filter_congr fun i _ => sub_eq_zero
  unfold InteractingSLE.ForceWord.ThresholdCondition
  rw [e1, e2]

/-- **Readiness of the restarted word** in terms of the positions relative to the tip. -/
theorem ready_reword_iff :
    (a.reword w t).ready ↔
      (InteractingSLE.IsOrderedForceWord (fun i => a.toDrive.left w i t - a.W t)
          (fun j => a.toDrive.right w j t - a.W t) ∧
        ¬ InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0
          (fun i => a.toDrive.left w i t - a.W t) (fun j => a.toDrive.right w j t - a.W t)) := by
  have hxL : (a.reword w t).xL =
      fun i => (fun k => a.toDrive.left w k t - a.W t) (Fin.cast length_left_rw i) :=
    funext xL_rw
  have hxR : (a.reword w t).xR =
      fun j => (fun k => a.toDrive.right w k t - a.W t) (Fin.cast length_right_rw j) :=
    funext xR_rw
  have hρL : (a.reword w t).ρL = fun i => w.ρL (Fin.cast length_left_rw i) := funext ρL_rw
  have hρR : (a.reword w t).ρR = fun j => w.ρR (Fin.cast length_right_rw j) := funext ρR_rw
  unfold Word.ready Word.ordered
  rw [hxL, hxR, hρL, hρR]
  exact ready_cast_iff length_left_rw length_right_rw (fun k => a.toDrive.left w k t - a.W t)
    w.ρL (fun k => a.toDrive.right w k t - a.W t) w.ρR

/-- **Before the lifetime the restarted word is ready.** -/
theorem ready_reword_of_path {q : ℝ} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun s => a.W s)
      (fun i s => a.toDrive.left w i s) (fun i s => a.toDrive.right w i s) b a.life)
    (ht : (t : ℝ≥0∞) < a.life) : (a.reword w t).ready := by
  obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmono, -, -, -, -, -, -, -, hnt, -⟩ := hp
  rw [ready_reword_iff]
  refine ⟨⟨fun i j hij => sub_le_sub_right (hanti t ht hij) _,
    fun i => sub_nonpos.2 (hLw t ht i), fun i j hij => sub_le_sub_right (hmono t ht hij) _,
    fun i => sub_nonneg.2 (hwR t ht i)⟩, ?_⟩
  rw [threshold_sub_iff]
  exact hnt t ht

end Reword

/-! ### Measurability -/

section Meas

theorem measurableSet_imp {β : Type*} [MeasurableSpace β] (P : Prop) {s : Set β}
    (hs : MeasurableSet s) : MeasurableSet {x | P → x ∈ s} := by
  by_cases hP : P
  · convert hs using 1
    ext x
    simp only [hP, true_implies, mem_setOf_eq]
  · simp only [hP, false_implies, setOf_true, MeasurableSet.univ]

variable {n m : ℕ}

theorem measurableSet_ordered :
    MeasurableSet {p : (Fin n → ℝ) × (Fin m → ℝ) |
      InteractingSLE.IsOrderedForceWord p.1 p.2} := by
  have hL : ∀ i : Fin n, Measurable fun p : (Fin n → ℝ) × (Fin m → ℝ) => p.1 i :=
    fun i => (measurable_pi_apply i).comp measurable_fst
  have hR : ∀ j : Fin m, Measurable fun p : (Fin n → ℝ) × (Fin m → ℝ) => p.2 j :=
    fun j => (measurable_pi_apply j).comp measurable_snd
  have h1 : MeasurableSet {p : (Fin n → ℝ) × (Fin m → ℝ) | Antitone p.1} := by
    have e : {p : (Fin n → ℝ) × (Fin m → ℝ) | Antitone p.1} =
        ⋂ i, ⋂ j, {p | i ≤ j → p ∈ {p : (Fin n → ℝ) × (Fin m → ℝ) | p.1 j ≤ p.1 i}} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter]
      rfl
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_imp _ (measurableSet_le (hL j) (hL i))
  have h3 : MeasurableSet {p : (Fin n → ℝ) × (Fin m → ℝ) | Monotone p.2} := by
    have e : {p : (Fin n → ℝ) × (Fin m → ℝ) | Monotone p.2} =
        ⋂ i, ⋂ j, {p | i ≤ j → p ∈ {p : (Fin n → ℝ) × (Fin m → ℝ) | p.2 i ≤ p.2 j}} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter]
      rfl
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_imp _ (measurableSet_le (hR i) (hR j))
  have h2 : MeasurableSet {p : (Fin n → ℝ) × (Fin m → ℝ) | ∀ i, p.1 i ≤ 0} := by
    have e : {p : (Fin n → ℝ) × (Fin m → ℝ) | ∀ i, p.1 i ≤ 0} =
        ⋂ i, {p : (Fin n → ℝ) × (Fin m → ℝ) | p.1 i ≤ 0} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter]
    rw [e]
    exact MeasurableSet.iInter fun i => measurableSet_le (hL i) measurable_const
  have h4 : MeasurableSet {p : (Fin n → ℝ) × (Fin m → ℝ) | ∀ j, 0 ≤ p.2 j} := by
    have e : {p : (Fin n → ℝ) × (Fin m → ℝ) | ∀ j, 0 ≤ p.2 j} =
        ⋂ j, {p : (Fin n → ℝ) × (Fin m → ℝ) | 0 ≤ p.2 j} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter]
    rw [e]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (hR j)
  exact h1.inter (h2.inter (h3.inter h4))

theorem measurableSet_threshold (ρL : Fin n → ℝ) (ρR : Fin m → ℝ) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin m → ℝ) |
      InteractingSLE.ForceWord.ThresholdCondition ρL ρR 0 p.1 p.2} := by
  have hL : Measurable fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
      ∑ i, (if p.1 i = 0 then ρL i else 0) :=
    Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const)
      measurable_const measurable_const
  have hR : Measurable fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
      ∑ j, (if p.2 j = 0 then ρR j else 0) :=
    Finset.measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) measurable_const)
      measurable_const measurable_const
  have e : {p : (Fin n → ℝ) × (Fin m → ℝ) |
      InteractingSLE.ForceWord.ThresholdCondition ρL ρR 0 p.1 p.2} =
      {p | (∑ i, (if p.1 i = 0 then ρL i else 0)) ≤ -2} ∪
        {p | (∑ j, (if p.2 j = 0 then ρR j else 0)) ≤ -2} := by
    ext p
    simp only [InteractingSLE.ForceWord.ThresholdCondition, Finset.sum_filter, mem_setOf_eq,
      mem_union]
  rw [e]
  exact (measurableSet_le hL measurable_const).union (measurableSet_le hR measurable_const)

theorem measurableSet_ready_reword (w : Word) (t : ℝ≥0) :
    MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life → (a.reword w t).ready} := by
  set U : Stage → (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) := fun a =>
    (fun i => a.toDrive.left w i t - a.W t, fun j => a.toDrive.right w j t - a.W t) with hU
  have hUm : Measurable U :=
    (measurable_pi_iff.2 fun (i : Fin w.left.length) => (stV .left i.val t).sub (stW t)).prodMk
      (measurable_pi_iff.2 fun (j : Fin w.right.length) => (stV .right j.val t).sub (stW t))
  have hS : MeasurableSet {p : (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) |
      InteractingSLE.IsOrderedForceWord p.1 p.2 ∧
        ¬ InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 p.1 p.2} :=
    measurableSet_ordered.inter (measurableSet_threshold w.ρL w.ρR).compl
  have e : {a : Stage | (t : ℝ≥0∞) < a.life → (a.reword w t).ready} =
      {a : Stage | (t : ℝ≥0∞) < a.life}ᶜ ∪ U ⁻¹' {p | InteractingSLE.IsOrderedForceWord p.1 p.2 ∧
        ¬ InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 p.1 p.2} := by
    ext a
    simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, hU, ready_reword_iff]
    tauto
  rw [e]
  exact (measurableSet_lt measurable_const PathMeasurable.measurable_life).compl.union (hUm hS)

end Meas

/-! ### The Markov transfer -/

variable {w : Word}

/-- **The restarted words are ready almost surely.** -/
theorem ae_ready_reword {K : ℝ} (hK : 0 < K) (hw : w.ordered) (t : ℝ≥0) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life → (a.reword w t).ready := by
  obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have e1 : stageLaw K w = e.law.map X := hmap.symm
  rw [e1]
  refine (ae_map_iff hX (p := fun a : Stage => (t : ℝ≥0∞) < a.life → (a.reword w t).ready)
    (measurableSet_ready_reword w t)).2 ?_
  obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
  filter_upwards [hEv.2.2.2.2.2] with ω hp ht
  exact ready_reword_of_path hp ht

/-- **Markov transfer at a fixed time**: an almost sure property of the chords of every ready word
holds almost surely for the restarted path before the lifetime. -/
theorem ae_rpath_of {K : ℝ} (hK : 0 < K) (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t)
    {P : Set Curve} (hP : MeasurableSet P)
    (hall : ∀ w' : Word, w'.ready → ∀ᵐ c ∂chordal K w', c ∈ P) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life → rpath w t a ∈ P := by
  have hB : PastMeasurable w t univ := MeasurableSet.univ
  have h := stage_markov_restart hK hw ht hB hP.compl
  have hS : MeasurableSet {a : Stage | a ∈ (univ : Set Stage) ∧ (t : ℝ≥0∞) < a.life} :=
    MeasurableSet.univ.inter (measurableSet_lt measurable_const PathMeasurable.measurable_life)
  have hae : (fun a : Stage => chordal K (a.reword w t) Pᶜ) =ᵐ[(stageLaw K w).restrict
      {a : Stage | a ∈ (univ : Set Stage) ∧ (t : ℝ≥0∞) < a.life}] 0 := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [ae_ready_reword hK hw t] with a ha hmem
    exact ae_iff.1 (hall _ (ha hmem.2))
  have hzero : ∫⁻ a in {a : Stage | a ∈ (univ : Set Stage) ∧ (t : ℝ≥0∞) < a.life},
      chordal K (a.reword w t) Pᶜ ∂stageLaw K w = 0 :=
    (lintegral_congr_ae hae).trans lintegral_zero
  rw [hzero] at h
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) h
  simp only [mem_setOf_eq, not_imp] at ha
  exact ⟨mem_univ a, ha.1, ha.2⟩

/-- **Markov transfer at all positive rational times.** -/
theorem ae_rpath_rat_of {K : ℝ} (hK : 0 < K) (hw : w.ordered) {P : Set Curve}
    (hP : MeasurableSet P) (hall : ∀ w' : Word, w'.ready → ∀ᵐ c ∂chordal K w', c ∈ P) :
    ∀ᵐ a ∂stageLaw K w, ∀ r : ℚ, 0 < r → (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life →
      rpath w (r : ℝ).toNNReal a ∈ P := by
  have h : ∀ r : ℚ, ∀ᵐ a ∂stageLaw K w, 0 < r →
      (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life → rpath w (r : ℝ).toNNReal a ∈ P := by
    intro r
    by_cases hr : 0 < r
    · have hr' : 0 < (r : ℝ).toNNReal := Real.toNNReal_pos.2 (by exact_mod_cast hr)
      filter_upwards [ae_rpath_of hK hw hr' hP hall] with a ha _ hl
      exact ha hl
    · exact Eventually.of_forall fun a h => absurd h hr
  exact ae_all_iff.2 h

end IGBlueprint.Lib.N15_1M
