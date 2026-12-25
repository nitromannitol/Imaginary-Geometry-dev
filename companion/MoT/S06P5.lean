import IGBlueprint.Lib.N25_6TerminalLocalField
import MoT.S06P5C
import MoT.S06P5F

/-!
# Both ends of every gap, and the entrance times (text Theorem 6.3, proof, `09-marks.tex` lines 151 to 215)

* 6.P7b `S06P5.n6_P7b`: **`S06P5.n6_P7b` is false as it stands** (`not_n6_P7b` in `S06P5E`): where the `k`-th entrance does not occur the mark is the field `H 0 ω`
  at the time `0`, about which an exploration says nothing. Repaired: the mark is measurable on the event that it exists. All users
  (`eq:sequential`, `fullMark`, `Realizes`) speak of marks only on that event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P5

open Anc6 Sk06 S06P2

/-- **6.P7a, the entrance times** (188 to 194: "the exact first-hit list"). -/
theorem n6_P7a : ∀ {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos),
    ∀ᵐ ω ∂P, ∀ r : ℝ, (∀ j, (entSet D S H r ω ∩ Iic (S j ω)).Finite) ∧
      (∀ t ∈ entSet D S H r ω, ∃ g : Gap D S ω, t ∈ Ioo g.1.1 g.1.2) ∧
      ∀ g : Gap D S ω, ((∃ x, r ≤ mode 0 (H g.mid ω) x) → ∃! t, t ∈ Ioo g.1.1 g.1.2 ∧ t ∈ entSet D S H r ω) ∧
        ((∃ t ∈ Ioo g.1.1 g.1.2, t ∈ entSet D S H r ω) → ∃ x, r ≤ mode 0 (H g.mid ω) x) := by
  intro γ w Ω mΩ P _ 𝒢 D S H pos hγ hw hw' E
  filter_upwards [ae_path E, n6_P5 hγ hw hw' E] with ω p h r
  refine ⟨fun j => ent_finite p (h.2 r j), fun t ht => p.exists_gap ht.1 ht.2.1, fun g => ⟨fun hx => ?_, fun ⟨t, ht, ht'⟩ => ⟨_, ent_reach p g ht ht'⟩⟩⟩
  obtain ⟨t, ht, ht'⟩ := ent_exists p g (h.1 g).2 hx
  exact ⟨t, ⟨ht, ht'⟩, fun s hs => ent_unique p g hs.1 ht hs.2 ht'⟩

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

/-- **6.P7b, times and marks of the list are measurable**, the mark on the event that the `k`-th entrance occurs (corrected). -/
theorem n6_P7b (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) (k : ℕ) :
    AEMeasurable (ent D S H r k) P ∧ AEMeasurable (mark D S H r k) (P.restrict {ω | ent D S H r k ω ≠ ⊤}) := by
  refine measurable_ent_mark E r k ?_
  filter_upwards [n6_P7a hγ hw hw' E] with ω h using (h r).1

/-- The mark, with the value zero where the `k`-th entrance does not occur, is measurable on the whole space. -/
theorem aemeasurable_markOr (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) (k : ℕ) :
    AEMeasurable (fun ω => if ent D S H r k ω ≠ ⊤ then mark D S H r k ω else 0) P := by
  obtain ⟨h1, h2⟩ := n6_P7b hγ hw hw' E r k
  have h3 : MeasurableSet {t : WithTop ℝ≥0 | t ≠ ⊤} := (measurableSet_singleton _).compl
  refine ⟨fun ω => if h1.mk _ ω ≠ ⊤ then h2.mk _ ω else 0, Measurable.ite (h1.measurable_mk h3) h2.measurable_mk measurable_const, ?_⟩
  have h4 := (ae_restrict_iff'₀ (h1.nullMeasurable h3)).1 h2.ae_eq_mk
  filter_upwards [h1.ae_eq_mk, h4] with ω h5 h6
  rw [← h5]
  by_cases h : ent D S H r k ω ≠ ⊤
  · rw [ite_eq_left h, ite_eq_left h]; exact h6 h
  · rw [ite_eq_right h, ite_eq_right h]

/-- All marks up to the `k`-th together, on the event that the `k`-th entrance occurs. -/
theorem aemeasurable_marks (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) (k : ℕ) :
    AEMeasurable (fun ω (i : Fin (k + 1)) => mark D S H r i ω) (P.restrict {ω | ent D S H r k ω ≠ ⊤}) := by
  refine aemeasurable_pi_iff.2 fun i => (n6_P7b hγ hw hw' E r i).2.mono_measure (Measure.restrict_mono_ae ?_)
  filter_upwards [ae_path E, n6_P7a hγ hw hw' E] with ω p h hk
  have hA : ∀ T : ℝ≥0, {a ∈ entSet D S H r ω | a < T}.Finite := fun T => by
    obtain ⟨j, hj⟩ := p.exhaust T
    exact ((h r).1 j).subset fun a ha => ⟨ha.1, ha.2.le.trans hj⟩
  exact ne_top_of_le_ne_top hk (nth_mono hA (Nat.lt_succ_iff.1 i.2))

end MoT.S06P5
