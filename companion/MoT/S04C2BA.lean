import MoT.SrfPoisson
import MoT.Sk04bDef

/-!
# Point measures of labelled collections

`pointMeasure r` for a collection `r`: integrals, counts, images, the operations `upTo`, `after`, `putAfter`; the intensity `ds ⊗ ν` on `(0,∞)` under
translation and dilation of the labels.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C2B

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-! ## Integrals and measurability -/

theorem pointMeasure_apply (r : ℕ → Option X) {A : Set X} (hA : MeasurableSet A) :
    pointMeasure r A = ∑' n, (r n).elim 0 (A.indicator 1) := by
  rw [pointMeasure, Measure.sum_apply _ hA]
  refine tsum_congr fun n => ?_
  cases r n with
  | none => simp
  | some x => simp [hA]

theorem lintegral_pointMeasure (r : ℕ → Option X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂pointMeasure r = ∑' n, (r n).elim 0 f := by
  rw [pointMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  cases r n with
  | none => simp
  | some x => simp [lintegral_dirac' _ hf]

theorem measurable_elim {f : X → ℝ≥0∞} (hf : Measurable f) : Measurable fun o : Option X => o.elim 0 f := by
  intro B hB
  have e : (fun o : Option X => o.elim 0 f) ⁻¹' B = (if (0 : ℝ≥0∞) ∈ B then {none} else ∅) ∪ some '' (f ⁻¹' B) := by
    ext o
    cases o with
    | none => split_ifs with h <;> simp [h]
    | some x => split_ifs with h <;> simp
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hB, rfl⟩))
  split_ifs
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · exact MeasurableSet.empty

theorem measurable_pointMeasure : Measurable (pointMeasure : (ℕ → Option X) → Measure X) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [pointMeasure_apply _ hA]
  exact Measurable.tsum fun n => (measurable_elim (measurable_one.indicator hA)).comp (measurable_pi_apply n)

/-! ## Operations -/

theorem pointMeasure_map (r : ℕ → Option X) {φ : X → Y} (hφ : Measurable φ) :
    pointMeasure (fun n => (r n).map φ) = (pointMeasure r).map φ := by
  ext A hA
  rw [Measure.map_apply hφ hA, pointMeasure_apply _ hA, pointMeasure_apply _ (hφ hA)]
  refine tsum_congr fun n => ?_
  cases r n with
  | none => rfl
  | some x => simp [Set.indicator]

theorem pointMeasure_filter (r : ℕ → Option X) {A : Set X} (hA : MeasurableSet A) :
    pointMeasure (fun n => (r n).bind fun x => if x ∈ A then some x else none) = (pointMeasure r).restrict A := by
  ext B hB
  rw [Measure.restrict_apply hB, pointMeasure_apply _ hB, pointMeasure_apply _ (hB.inter hA)]
  refine tsum_congr fun n => ?_
  cases r n with
  | none => rfl
  | some x => by_cases h : x ∈ A <;> simp [h, Set.indicator]

theorem measurableSet_le' (T : ℝ) : MeasurableSet {p : ℝ × X | p.1 ≤ T} := measurableSet_le measurable_fst measurable_const
theorem measurableSet_gt' (T : ℝ) : MeasurableSet {p : ℝ × X | T < p.1} := measurableSet_lt measurable_const measurable_fst

theorem measurable_move (T : ℝ) : Measurable fun p : ℝ × X => (p.1 + T, p.2) := (measurable_fst.add_const T).prodMk measurable_snd

theorem pointMeasure_upTo (T : ℝ) (r : RawChain X) : pointMeasure (Sk04.upTo T r) = (pointMeasure r).restrict {p | p.1 ≤ T} :=
  pointMeasure_filter r (measurableSet_le' T)

theorem pointMeasure_after (T : ℝ) (r : RawChain X) :
    pointMeasure (Sk04.after T r) = ((pointMeasure r).restrict {p | T < p.1}).map fun p => (p.1 + -T, p.2) := by
  rw [← pointMeasure_filter r (measurableSet_gt' T), ← pointMeasure_map _ (measurable_move (-T))]
  congr 1
  funext n
  unfold Sk04.after
  cases r n with
  | none => rfl
  | some p => by_cases h : T < p.1 <;> simp [h, sub_eq_add_neg]

theorem pointMeasure_putAfter (T : ℝ) (r s : RawChain X) :
    pointMeasure (Sk04.putAfter T r s) = pointMeasure (Sk04.upTo T r) + (pointMeasure s).map fun p => (p.1 + T, p.2) := by
  rw [← pointMeasure_map _ (measurable_move T)]
  ext A hA
  rw [Measure.add_apply, pointMeasure_apply _ hA, pointMeasure_apply _ hA, pointMeasure_apply _ hA,
    ← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  congr 1
  · refine tsum_congr fun n => ?_
    simp [Sk04.putAfter]
  · refine tsum_congr fun n => ?_
    have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [Sk04.putAfter, h2]

/-! ## The intensity -/

/-- Lebesgue measure on `(T,∞)`, moved by `u`. -/
theorem map_add_vol (T u : ℝ) : (volume.restrict (Ioi T)).map (fun x : ℝ => x + u) = volume.restrict (Ioi (T + u)) := by
  have h := (measurePreserving_add_right volume u).restrict_preimage (measurableSet_Ioi (a := T + u))
  have e : (fun x : ℝ => x + u) ⁻¹' Ioi (T + u) = Ioi T := by ext x; simp
  rw [e] at h
  exact h.map_eq

/-- The intensity after `T`, moved by `u`. -/
theorem map_move_intensity (ν : Measure X) [SFinite ν] (T u : ℝ) :
    ((volume.restrict (Ioi T)).prod ν).map (fun p => (p.1 + u, p.2)) = (volume.restrict (Ioi (T + u))).prod ν := by
  have h := Measure.map_prod_map (volume.restrict (Ioi T)) ν (measurable_add_const u) measurable_id
  rw [Measure.map_id, map_add_vol] at h
  exact h.symm

/-- Lebesgue measure on `(0,∞)`, dilated by `a > 0`. -/
theorem map_mul_vol {a : ℝ} (ha : 0 < a) :
    (volume.restrict (Ioi (0 : ℝ))).map (fun x : ℝ => a * x) = ENNReal.ofReal a⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
  have e : (fun x : ℝ => a * x) ⁻¹' Ioi 0 = Ioi 0 := by ext x; simp [ha]
  have h := Measure.restrict_map (μ := volume) (measurable_const_mul a) (measurableSet_Ioi (a := (0 : ℝ)))
  rw [e, Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.2 ha), Measure.restrict_smul] at h
  exact h.symm

theorem restrict_intensity (ν : Measure X) [SFinite ν] {A B : Set ℝ} (hB : MeasurableSet B) :
    ((volume.restrict A).prod ν).restrict {p | p.1 ∈ B} = (volume.restrict (A ∩ B)).prod ν := by
  have e : {p : ℝ × X | p.1 ∈ B} = B ×ˢ univ := by ext p; simp
  rw [e, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict hB, inter_comm]

end MoT.S04C2B
