import MoT.S13T2A

/-!
# 13.V1, part B: the code on the quotient (ordered chains)

`chain_code`: a Borel map `K` from ordered chains to sequences of numbers and a Borel map `D` back, with `D (K C) = C` on a measurable set of chains which
contains all good chains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13T2

variable {X : Type} {w φ : X → ℝ≥0∞} {S : Set X} {c c' : RawChain X}

theorem Good.same (h : Good w S c) (hs : SameChain c c') : Good w S c' := by
  obtain ⟨e, h1, h2⟩ := hs.symm
  have a1 : ∀ (f : X → ℝ≥0∞) n, at0 f c' n.1 = at0 f c (e n).1 := fun f n => by rw [at0_get f c' n.2, at0_get f c (e n).2, h1 n]
  have a2 : ∀ n m, lab c' n.1 < lab c' m.1 ↔ lab c (e n).1 < lab c (e m).1 := fun n m => by
    rw [lab_get c' n.2, lab_get c' m.2, lab_get c (e n).2, lab_get c (e m).2]; exact h2 n m
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_, fun i hi => ?_, fun i p hp => ?_⟩
  · have b1 := a2 ⟨i, hi⟩ ⟨j, hj⟩
    have b2 := a2 ⟨j, hj⟩ ⟨i, hi⟩
    simp only [hij, lt_irrefl, false_iff, not_lt] at b1 b2
    have := e.injective (Subtype.ext (h.labels _ _ (e ⟨i, hi⟩).2 (e ⟨j, hj⟩).2 (le_antisymm b2 b1)))
    exact congrArg Subtype.val this
  · rw [a1 w ⟨i, hi⟩]; exact h.pos _ (e ⟨i, hi⟩).2
  · rw [start_same (w := w) e a1 a2 ⟨i, hi⟩]; exact h.fin _ (e ⟨i, hi⟩).2
  · have hi : (c' i).isSome := by rw [hp]; rfl
    have h3 := h1 ⟨i, hi⟩
    have h4 := h.mem _ _ (Option.some_get (e ⟨i, hi⟩).2).symm
    rw [← h3] at h4
    simpa [hp] using h4

section Meas
variable [MeasurableSpace X]

theorem measurableSet_good (hw : Measurable w) (hS : MeasurableSet S) : MeasurableSet {c | Good w S c} := by
  have hf : Measurable (Sᶜ.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hS.compl
  have e : {c | Good w S c} = (⋂ i, ⋂ j, ({c : RawChain X | (c i).isSome}ᶜ ∪ ({c | (c j).isSome}ᶜ ∪ ({c | lab c i = lab c j}ᶜ ∪ {_c | i = j})))) ∩
      ((⋂ i, ({c : RawChain X | (c i).isSome}ᶜ ∪ {c | 0 < at0 w c i})) ∩ ((⋂ i, ({c : RawChain X | (c i).isSome}ᶜ ∪ {c | start w c i < ⊤})) ∩
        ⋂ i, {c | at0 (Sᶜ.indicator fun _ => (1 : ℝ≥0∞)) c i = 0})) := by
    ext c
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · refine fun h => ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · by_contra hn; push Not at hn; exact hn.2.2.2 (h.labels i j hn.1 hn.2.1 hn.2.2.1)
      · by_contra hn; push Not at hn; exact hn.2.not_gt (h.pos i hn.1)
      · by_contra hn; push Not at hn; exact hn.2.not_gt (h.fin i hn.1)
      · unfold at0
        cases hc : c i with
        | none => rfl
        | some p => simp [h.mem i p hc]
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun i j hi hj hij => ?_, fun i hi => (h2 i).resolve_left (not_not.2 hi), fun i hi => (h3 i).resolve_left (not_not.2 hi), fun i p hp => ?_⟩
      · exact (((h1 i j).resolve_left (not_not.2 hi)).resolve_left (not_not.2 hj)).resolve_left (not_not.2 hij)
      · by_contra hn
        have := h4 i
        simp [at0, hp, hn] at this
  rw [e]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter ((MeasurableSet.iInter fun i => ?_).inter
    ((MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i => ?_)))
  · exact (measurableSet_isSome i).compl.union ((measurableSet_isSome j).compl.union
      ((measurableSet_eq_fun (measurable_lab i) (measurable_lab j)).compl.union (MeasurableSet.const _)))
  · exact (measurableSet_isSome i).compl.union (measurableSet_lt measurable_const (measurable_at0 hw i))
  · exact (measurableSet_isSome i).compl.union (measurableSet_lt (measurable_start hw i) measurable_const)
  · exact measurableSet_eq_fun (measurable_at0 hf i) measurable_const

/-- **The code of an ordered chain.** -/
theorem chain_code {dec : ℝ≥0∞ → X} (hw : Measurable w) (hφ : Measurable φ) (hd : Measurable dec) (hS : MeasurableSet S)
    (h : ∀ x ∈ S, φ x ≠ 0 ∧ dec (φ x) = x) :
    ∃ (K : Chain X → ℕ → ℝ≥0∞ × ℝ≥0∞) (D : (ℕ → ℝ≥0∞ × ℝ≥0∞) → Chain X) (G : Set (Chain X)), Measurable K ∧ Measurable D ∧ MeasurableSet G ∧
      (∀ C ∈ G, D (K C) = C) ∧ ∀ c, Good w S c → Chain.mk c ∈ G := by
  refine ⟨Quotient.lift (code w φ) fun a b hab => code_same hab, fun z => Chain.mk (decode dec z),
    {C | Quotient.lift (Good w S) (fun a b hab => propext ⟨fun h => h.same hab, fun h => h.same (SameChain.symm hab)⟩) C},
    measurable_from_quotient.2 (measurable_code hw hφ), Chain.measurable_mk.comp (measurable_decode hd), ?_, ?_, fun c hc => hc⟩
  · exact measurableSet_quotient.2 (measurableSet_good hw hS)
  · intro C
    induction C using Quotient.inductionOn with
    | h c => exact fun hc => (Quotient.sound (Good.decode hc h)).symm
end Meas

end MoT.S13T2
