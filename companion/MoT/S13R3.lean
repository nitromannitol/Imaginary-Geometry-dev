import MoT.S13R3A
import MoT.S13R3M

/-!
# 13.R3 and 12.E3

* `same_beads` (13.R3, `17-splits.tex` 51 to 65): properties of the beads do not depend on labels and charts. Type of `S13R3.same_beads`.
* `inverse` (12.E3, `16-inverse.tex` 175 to 182, 227 to 240): a random normalized configuration is a Borel function of its two
  ordered chains. Type of `S13R3.inverse`, clause 3 of `anc_12_2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.Anc MoT.Sk13

/-- **13.R3**: `ThinChain` and infinite banks pass from a regular chain to every chain with the same ordered beads. -/
theorem same_beads {γ : ℝ} (_hγ : γ ∈ Ioo 0 2) {r r' : RawChain HField} (h : plainBeads γ r = plainBeads γ r') (hr : RegChain γ r') :
    (ThinChain γ r' → ThinChain γ r) ∧ (InfBanks γ r' → InfBanks γ r) := by
  obtain ⟨e, h1, h2, h3⟩ := same_data h hr
  refine ⟨fun ht => ?_, fun hi s => (total_eq e (fun g => bankTotal γ g s) fun m => h3 m s).trans (hi s)⟩
  refine ⟨?_, fun i j hi hj hij => ?_, fun i hi => ?_, fun i s hi => ?_, fun i hi => ?_, fun i s hi => ?_, fun s => ?_⟩
  · have : Infinite (Ent r') := ht.infinite.to_subtype
    exact infinite_coe_iff.1 (Infinite.of_injective e.symm e.symm.injective)
  · have h4 := h1 ⟨i, hi⟩ ⟨j, hj⟩
    have h5 := h1 ⟨j, hj⟩ ⟨i, hi⟩
    have h6 := ht.labels _ _ (e ⟨i, hi⟩).2 (e ⟨j, hj⟩).2
      (le_antisymm (not_lt.1 (mt h5.2 (by simp [hij]))) (not_lt.1 (mt h4.2 (by simp [hij]))))
    exact congrArg Subtype.val (e.injective (Subtype.ext h6))
  · rw [h2 ⟨i, hi⟩]; exact ht.area _ (e ⟨i, hi⟩).2
  · rw [h3 ⟨i, hi⟩ s]; exact ht.length _ s (e ⟨i, hi⟩).2
  · rw [prefix_eq e h1 (fun g => qArea γ g univ) h2 ⟨i, hi⟩]; exact ht.prefix_area _ (e ⟨i, hi⟩).2
  · rw [prefix_eq e h1 (fun g => bankTotal γ g s) (fun m => h3 m s) ⟨i, hi⟩]; exact ht.prefix_length _ s (e ⟨i, hi⟩).2
  · exact (total_eq e (fun g => bankTotal γ g s) fun m => h3 m s).trans (ht.total s)

/-- **12.E3, the measurable inverse** (text Lemma 12.2, "The normalized configuration is determined measurably on any law with these
properties"). The second configuration `Y` need not be removable. -/
theorem inverse {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (R : Measure ℂ → HField) (hR : Measurable R) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Weld) (h1 : AEMeasurable (fun ω => (X ω).data) P) (h2 : AEMeasurable (fun ω => (X ω).sides γ) P)
    (h3 : ∀ᵐ ω ∂P, Weldable γ R (X ω) ∧ (X ω).normalized ∧ LocRemHomeo H (X ω).c.finiteTrace) :
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → (HField × Curve) × Measure ℝ × Measure ℂ,
      Measurable f ∧ (∀ᵐ ω ∂P, f ((X ω).sides γ) = (X ω).data) ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → Weld),
        AEMeasurable (fun ω => (Y ω).data) P' →
        HasLawOn P' (fun ω => (Y ω).sides γ) (P.map fun ω => (X ω).sides γ) →
        (∀ᵐ ω ∂P', Weldable γ R (Y ω) ∧ (Y ω).normalized) →
        ∀ᵐ ω ∂P', f ((Y ω).sides γ) = (Y ω).data :=
  inverse_aux hγ hR P X h1 h2 h3

end MoT.S13R3
