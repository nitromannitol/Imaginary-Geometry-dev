import MoT.S06P7E
import MoT.S06P5

/-!
# P7: the sequential identity (text Theorem 6.3, proof, "The law at a selected level", `eq:sequential`, 09-marks 197 to 278)

The marks are measurable only where the entrance occurs (`S06P5.n6_P7b`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P7

open Anc6 Sk06 S06P2 S06P6

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

/-- **6.P7, the sequential identity.** Given the initial information, the existence of the `k`-th component whose radial part reaches `r`, and the
complete fields of the earlier ones in their first-hit charts, the field of the `k`-th one in its first-hit chart has the law `Q_r = hitLaw γ c r`. -/
theorem sequential (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) (k : ℕ) {A : Set Ω}
    (hA : MeasurableSet[(E.stop 0).measurableSpace] A) {B : Set (Fin k → Fld quantumStrip)} (hB : MeasurableSet B) {C : Set (Fld quantumStrip)}
    (hC : MeasurableSet C) :
    P (A ∩ {ω | ent D S H r k ω ≠ ⊤} ∩ {ω | (fun i : Fin k => mark D S H r i ω) ∈ B} ∩ {ω | mark D S H r k ω ∈ C}) =
      P (A ∩ {ω | ent D S H r k ω ≠ ⊤} ∩ {ω | (fun i : Fin k => mark D S H r i ω) ∈ B}) * hitLaw γ (-wedgeDrift γ w) r C := by
  have hq : ∀ᵐ ω ∂P, Entries D S H ω r := (S06P5.n6_P7a hγ hw hw' E).mono fun ω h => ⟨(h r).1, (h r).2.1, fun g => ((h r).2.2 g).1⟩
  have hent : NullMeasurableSet {ω | ent D S H r k ω ≠ ⊤} P :=
    (S06P5.n6_P7b hγ hw hw' E r k).1.nullMeasurable (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
  have hA' : MeasurableSet A := (E.stop 0).measurableSpace_le _ hA
  set R : Set Ω := A ∩ {ω | ent D S H r k ω ≠ ⊤} ∩ {ω | (fun i : Fin k => mark D S H r i ω) ∈ B} with hR
  have hB' : AEMeasurable (fun ω => fun i : Fin k => mark D S H r i ω) (P.restrict {ω | ent D S H r k ω ≠ ⊤}) :=
    (measurable_pi_iff.2 fun i : Fin k => measurable_pi_apply i.castSucc).comp_aemeasurable (S06P5.aemeasurable_marks hγ hw hw' E r k)
  have hRn : NullMeasurableSet R P := by
    have h := hA'.nullMeasurableSet.inter ((nullMeasurableSet_restrict hent).1 (hB'.nullMeasurable hB))
    convert h using 1
    ext ω; simp only [hR, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto
  have hm : AEMeasurable (mark D S H r k) (P.restrict R) :=
    (S06P5.n6_P7b hγ hw hw' E r k).2.mono_measure (Measure.restrict_mono (fun ω h => h.1.2) le_rfl)
  have hR' : R = {ω | (ω ∈ A ∧ (fun i : Fin k => mark D S H r i ω) ∈ B) ∧ ent D S H r k ω ≠ ⊤} := by
    ext ω; simp only [hR, mem_inter_iff, mem_ofPred_eq]; tauto
  have hlev := fun (l : ℕ) (C' : Set (Fld (farStrip l))) (hC' : MeasurableSet C') =>
    level hγ hw hw' E hq k (S06P5.aemeasurable_markOr hγ hw hw' E r k) hA hB (Nat.cast_nonneg l) hC' hRn hR'
  have hmap : ∀ {C : Set (Fld quantumStrip)}, MeasurableSet C → (P.restrict R).map (mark D S H r k) C = P (R ∩ {ω | mark D S H r k ω ∈ C}) :=
    fun hC => by
      rw [Measure.map_apply_of_aemeasurable hm hC, Measure.restrict_apply₀' hRn, inter_comm]; rfl
  have h1 : IsFiniteMeasure ((P.restrict R).map (mark D S H r k)) := Measure.isFiniteMeasure_map _ _
  have h2 : IsFiniteMeasure (P R • hitLaw γ (-wedgeDrift γ w) r) := ⟨by
    have := hlev 0 univ MeasurableSet.univ
    rw [preimage_univ] at this
    rw [Measure.smul_apply, smul_eq_mul, ← this]; exact measure_lt_top _ _⟩
  have key : (P.restrict R).map (mark D S H r k) = P R • hitLaw γ (-wedgeDrift γ w) r := by
    refine ext_far fun l => Measure.ext fun C' hC' => ?_
    have hr := Lib.N2_3R.measurable_restrictField (far_sub (l : ℝ))
    rw [Measure.map_apply hr hC', Measure.map_apply hr hC', hmap (hr hC'), Measure.smul_apply, smul_eq_mul]
    exact hlev l C' hC'
  rw [← hmap hC, key, Measure.smul_apply, smul_eq_mul]

theorem n6_P7 : ∀ {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) (k : ℕ) {A : Set Ω}
    (hA : MeasurableSet[(E.stop 0).measurableSpace] A) {B : Set (Fin k → Fld quantumStrip)} (hB : MeasurableSet B) {C : Set (Fld quantumStrip)}
    (hC : MeasurableSet C),
    P (A ∩ {ω | ent D S H r k ω ≠ ⊤} ∩ {ω | (fun i : Fin k => mark D S H r i ω) ∈ B} ∩ {ω | mark D S H r k ω ∈ C}) =
      P (A ∩ {ω | ent D S H r k ω ≠ ⊤} ∩ {ω | (fun i : Fin k => mark D S H r i ω) ∈ B}) * hitLaw γ (-wedgeDrift γ w) r C := @sequential

end MoT.S06P7
