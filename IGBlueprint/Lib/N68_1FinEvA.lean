import IGBlueprint.Lib.N68_1FinDefs
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N46_3FinRed

/-!
# Node 68.1: random paths and closed or open conditions

`hit_meas`: whether a continuous path meets the intersection of a closed and an open set can be read from its values at rational times by a Borel set.
`brk_meas`: the marks of a word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- Rational times suffice for open conditions. -/
theorem rat_near {h : ℝ → ℝ} (hc : ContinuousOn h I) {r : ℝ} (hr : r ∈ I) {ε : ℝ} (hε : h r < ε) : ∃ ρ : ℚ, (ρ : ℝ) ∈ I ∧ h ρ < ε := by
  have h1 : r ∈ closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
    have h2 := Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
    refine closure_minimal h2 isClosed_closure ?_
    rw [closure_Ioo zero_ne_one]; exact hr
  have h3 := mem_closure_iff_nhdsWithin_neBot.1 h1
  have h4 : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)] r, h x < ε :=
    ((hc r hr).mono fun x hx => ⟨hx.1.1.le, hx.1.2.le⟩).eventually (gt_mem_nhds hε)
  obtain ⟨_, h5, ⟨h6, ρ, rfl⟩⟩ := (h4.and self_mem_nhdsWithin).exists
  exact ⟨ρ, ⟨h6.1.le, h6.2.le⟩, h5⟩

section Hit

variable {Y M : Type} [MeasurableSpace Y] [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- A path meets a closed set. -/
theorem hit_closed {φ : ℚ → Y → M} (hφ : ∀ ρ, Measurable (φ ρ)) {C : Set M} (hC : IsClosed C) :
    ∃ S : Set Y, MeasurableSet S ∧ ∀ (y : Y) (ψ : ℝ → M), ContinuousOn ψ I → (∀ ρ : ℚ, (ρ : ℝ) ∈ I → ψ ρ = φ ρ y) → (y ∈ S ↔ ∃ r ∈ I, ψ r ∈ C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, .empty, fun y ψ _ _ => by simp⟩
  refine ⟨⋂ n : ℕ, ⋃ ρ : {ρ : ℚ // (ρ : ℝ) ∈ I}, {y | infDist (φ ρ y) C < 1 / ((n : ℝ) + 1)}, .iInter fun n => .iUnion fun ρ =>
    measurableSet_lt (measurable_infDist.comp (hφ ρ)) measurable_const, fun y ψ hψ he => ?_⟩
  have hh : ContinuousOn (fun r => infDist (ψ r) C) I := (continuous_infDist_pt C).comp_continuousOn hψ
  simp only [mem_iInter, mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · intro h
    obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ))) hh
    refine ⟨r, hr, (hC.mem_iff_infDist_zero hne).2 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) infDist_nonneg)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨ρ, h1, h2⟩ := h n
    rw [zero_add]
    have h3 : infDist (ψ r) C ≤ infDist (ψ ρ) C := hmin h1
    rw [he ρ h1] at h3
    exact h3.trans_lt (lt_trans h2 hn)
  · rintro ⟨r, hr, h⟩ n
    obtain ⟨ρ, h1, h2⟩ := rat_near hh hr (ε := 1 / ((n : ℝ) + 1)) (by
      show infDist (ψ r) C < _
      rw [infDist_zero_of_mem h]; positivity)
    exact ⟨ρ, h1, by show infDist (φ ρ y) C < _; rw [← he ρ h1]; exact h2⟩

/-- **A path meets the intersection of a closed and an open set.** -/
theorem hit_meas {φ : ℚ → Y → M} (hφ : ∀ ρ, Measurable (φ ρ)) {C U : Set M} (hC : IsClosed C) (hU : IsOpen U) :
    ∃ S : Set Y, MeasurableSet S ∧ ∀ (y : Y) (ψ : ℝ → M), ContinuousOn ψ I → (∀ ρ : ℚ, (ρ : ℝ) ∈ I → ψ ρ = φ ρ y) → (y ∈ S ↔ ∃ r ∈ I, ψ r ∈ C ∩ U) := by
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  choose S hS h using fun n => hit_closed hφ (hC.inter (hF n))
  refine ⟨⋃ n, S n, .iUnion hS, fun y ψ h1 h2 => ?_⟩
  rw [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨r, hr, h3⟩ := (h n y ψ h1 h2).1 hn
    exact ⟨r, hr, h3.1, hFU ▸ mem_iUnion.2 ⟨n, h3.2⟩⟩
  · rintro ⟨r, hr, h3, h4⟩
    rw [← hFU] at h4
    obtain ⟨n, hn⟩ := mem_iUnion.1 h4
    exact ⟨n, (h n y ψ h1 h2).2 ⟨r, hr, h3, hn⟩⟩

end Hit

/-- **The marks of a word.** -/
theorem brk_meas : MeasurableSet {p : Word × ℝ | p.2 ∈ p.1.breaks} := by
  have h1 : {p : Word × ℝ | p.2 ∈ p.1.breaks} = {p | p.2 = 0} ∪ ⋃ s : Side, ⋃ i : ℕ,
      {p | i < (p.1.atSide s).length ∧ (N30_2Rec.entry (p.1.atSide s) i).1 = p.2} := by
    ext ⟨w, v⟩
    have key : ∀ l : Marks, (∃ b, (v, b) ∈ l) ↔ ∃ i : ℕ, i < l.length ∧ (N30_2Rec.entry l i).1 = v := fun l => by
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem hb
        refine ⟨i, hi, ?_⟩
        simp [N30_2Rec.entry, hi, e]
      · rintro ⟨i, hi, e⟩
        refine ⟨(l[i]).2, ?_⟩
        have : N30_2Rec.entry l i = l[i] := by simp [N30_2Rec.entry, hi]
        rw [this] at e
        rw [← e]; exact List.getElem_mem hi
    have h2 : v ∈ w.breaks ↔ v = 0 ∨ (∃ b, (v, b) ∈ w.left) ∨ ∃ b, (v, b) ∈ w.right := by
      simp [Word.breaks, or_and_right, exists_or]
    simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    rw [h2, key, key]
    constructor
    · rintro (h | h | h)
      · exact .inl h
      · exact .inr ⟨.left, h⟩
      · exact .inr ⟨.right, h⟩
    · rintro (h | ⟨s, h⟩)
      · exact .inl h
      · cases s
        · exact .inr (.inl h)
        · exact .inr (.inr h)
  rw [h1]
  refine (measurableSet_eq_fun measurable_snd measurable_const).union (.iUnion fun s => .iUnion fun i => ?_)
  have h3 : Measurable fun p : Word × ℝ => p.1.atSide s := N42_1Fin.measurable_atSide measurable_fst s
  refine MeasurableSet.inter (measurableSet_lt measurable_const (N42_1Fin.measurable_length.comp h3)) ?_
  exact measurableSet_eq_fun (N42_1Fin.measurable_getD h3 i).fst measurable_snd

end IGBlueprint.Lib.N68_1Fin
