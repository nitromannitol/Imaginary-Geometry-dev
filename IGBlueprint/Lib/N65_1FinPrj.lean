import IGBlueprint.Lib.N27_1FinRdC
import IGBlueprint.Lib.N6_3Leg
import IGBlueprint.Lib.N65_1FinPar

/-!
# Node 65.1: projections over any space, and the rest of a flat word

`factor`: a measurable set of a product is the preimage of a Borel set of sequences in the first coordinate. `proj_any`: so its projection along a
standard Borel space is null-measurable for every finite measure. `flat_reword`: the word of the rest of a line without marks on the side `σ` is legal and has
no marks on this side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin

theorem factor {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : Set (X × Y)} (hR : MeasurableSet R) :
    ∃ f : X → ℕ → Bool, Measurable f ∧ ∃ S : Set ((ℕ → Bool) × Y), MeasurableSet S ∧ ∀ x y, (x, y) ∈ R ↔ (f x, y) ∈ S := by
  rw [← generateFrom_prod] at hR
  induction R, hR using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ht
    refine ⟨fun x _ => decide (x ∈ A), measurable_pi_iff.2 fun _ => ?_, {p | p.1 0 = true ∧ p.2 ∈ B}, ?_, fun x y => ?_⟩
    · exact measurable_to_bool (by convert (show MeasurableSet A from hA) using 1; ext x; simp)
    · exact (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst) measurable_const).inter (measurable_snd hB)
    · simp
  | empty => exact ⟨fun _ _ => false, measurable_const, ∅, MeasurableSet.empty, fun _ _ => Iff.rfl⟩
  | compl t _ ih =>
    obtain ⟨f, hf, S, hS, h⟩ := ih
    exact ⟨f, hf, Sᶜ, hS.compl, fun x y => not_congr (h x y)⟩
  | iUnion t _ ih =>
    choose f hf S hS h using ih
    refine ⟨fun x m => f m.unpair.1 x m.unpair.2, measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp (hf _),
      ⋃ n, {p | (fun j => p.1 (Nat.pair n j), p.2) ∈ S n}, MeasurableSet.iUnion fun n => ?_, fun x y => ?_⟩
    · exact (show Measurable fun p : (ℕ → Bool) × Y => ((fun j => p.1 (Nat.pair n j), p.2) : (ℕ → Bool) × Y) from
        (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd) (hS n)
    · simp only [mem_iUnion, mem_ofPred_eq, Nat.unpair_pair]
      exact exists_congr fun n => h n x y

/-- **Projections along a standard Borel space.** -/
theorem proj_any {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {R : Set (X × Y)} (hR : MeasurableSet R) (μ : Measure X)
    [IsFiniteMeasure μ] : NullMeasurableSet {x | ∃ y, (x, y) ∈ R} μ := by
  obtain ⟨f, hf, S, hS, h⟩ := factor hR
  have h1 : NullMeasurableSet {c | ∃ y, (c, y) ∈ S} (μ.map f) := N27_1Fin.proj_null
    ⟨ℕ → Bool, inferInstance, inferInstance, id, id, measurable_id, measurable_id, Eventually.of_forall fun _ => rfl⟩ hS
  have h2 := h1.preimage (Measurable.quasiMeasurePreserving hf μ)
  convert h2 using 1
  ext x
  exact exists_congr fun y => h x y

/-- **The rest of a flat word is flat.** -/
theorem flat_reword {w : Word} {a : Stage} {σ : Side} (h : Reg w a) (hw : Flat σ w) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) : Flat σ (a.reword w t) := by
  have hW := h.fr.1
  have hcW : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  refine ⟨N6_3.legal_reword hw.1 ⟨fun i => ?_, fun i j hij => ?_, fun j => ?_, fun i j hij => ?_, fun i j hx => ?_, fun i j hx => ?_⟩, ?_⟩
  · rw [left_img hW h.tr ht i]
    have h1 : -a.toDrive.realDriver t ≤ MartChar.RealFlow.rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) t :=
      MartChar.RealFlow.le_rightImg hcW.neg (-w.xL i) t.coe_nonneg
    have h2 : a.toDrive.realDriver t = a.W t := by simp [Drive.realDriver]
    rw [← h2]; linarith
  · rw [left_img hW h.tr ht i, left_img hW h.tr ht j]
    exact neg_le_neg (Sec7.Aux37Side.rightImg_mono hcW.neg (neg_le_neg (hw.1.1.1 hij)) t.coe_nonneg)
  · rw [right_img hW h.zero h.tr ht j]
    have h1 := MartChar.RealFlow.le_rightImg hcW (w.xR j) t.coe_nonneg
    simpa [Drive.realDriver] using h1
  · rw [right_img hW h.zero h.tr ht i, right_img hW h.zero h.tr ht j]
    exact Sec7.Aux37Side.rightImg_mono hcW (hw.1.1.2.2.1 hij) t.coe_nonneg
  · rw [left_img hW h.tr ht i, left_img hW h.tr ht j, hx]
  · rw [right_img hW h.zero h.tr ht i, right_img hW h.zero h.tr ht j, hx]
  · refine List.length_eq_zero_iff.1 ?_
    have h1 : ((a.reword w t).atSide σ).length = (w.atSide σ).length := by cases σ <;> simp [Word.atSide, Side.select, Stage.reword]
    rw [h1, hw.2]; rfl

end IGBlueprint.Lib.N65_1Fin
