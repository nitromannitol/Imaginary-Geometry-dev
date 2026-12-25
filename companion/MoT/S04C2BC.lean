import MoT.S04C2BD
import MoT.S04C0
import MoT.S04J0C

/-!
# 4.C2c: the labels are read off from the sizes

Text `06-levels.tex` 394-397. Main theorem: `labels` (4.C2c).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C2B

/-- A count of the point measure is the number of the entries. -/
theorem pointMeasure_encard {X : Type} [MeasurableSpace X] (r : ℕ → Option X) {A : Set X} (hA : MeasurableSet A) :
    pointMeasure r A = ({n | ∃ x ∈ A, r n = some x}.encard : ℝ≥0∞) := by
  rw [pointMeasure_apply _ hA, ← ENNReal.tsum_set_one, tsum_subtype {n | ∃ x ∈ A, r n = some x} (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun n => ?_
  cases h : r n with
  | none => simp [Set.indicator, h]
  | some x => simp [Set.indicator, h]

/-- The entries with label at most `s` and field in `A`. -/
def entries (r : RawChain HField) (s : ℝ) (A : Set HField) : Set ℕ := {i | (r i).isSome ∧ lab r i ≤ s ∧ fieldAt r i ∈ A}

theorem count_eq (r : RawChain HField) (s : ℝ≥0) {A : Set HField} (hA : MeasurableSet A) :
    ((pointMeasure r).map fun p => (p.1.toNNReal, p.2)) (Iic s ×ˢ A) = ((entries r s A).encard : ℝ≥0∞) := by
  have hm : Measurable fun p : ℝ × HField => (p.1.toNNReal, p.2) := (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hm (measurableSet_Iic.prod hA), pointMeasure_encard _ (hm (measurableSet_Iic.prod hA))]
  congr 2
  ext i
  cases h : r i with
  | none => simp [entries, h]
  | some x =>
    obtain ⟨a, b⟩ := x
    simp [entries, lab, fieldAt, h, Real.toNNReal_le_iff_le_coe]

theorem leb_eq : (volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal = Lev.leb := by
  unfold Lev.leb
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]

theorem poisson_nn {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) :
    Lev.IsPoisson (fun r => (pointMeasure r).map fun p => (p.1.toNNReal, p.2)) (Lev.leb.prod (beadMeasure γ (-wedgeDrift γ w))) (thinRaw γ w) := by
  have := sigmaFinite_bead hγ hw'
  have h := POIA.isPoisson_map (poisson hγ hw') ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have e := Measure.map_prod_map (volume.restrict (Ioi (0 : ℝ))) (beadMeasure γ (-wedgeDrift γ w)) measurable_real_toNNReal measurable_id
  rw [Measure.map_id, leb_eq] at e
  have e' : (inten γ w).map (fun p => (p.1.toNNReal, p.2)) = Lev.leb.prod (beadMeasure γ (-wedgeDrift γ w)) := e.symm
  rw [← e']
  exact h

/-- **4.C2c, the labels are read off from any size with a power tail.** -/
theorem labels : ∀ {γ : ℝ} {w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {D : HField → ℝ≥0∞} (hD : Measurable D) {K β : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hT : ∀ ε : ℝ, 0 < ε → beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal ε < D h} = ENNReal.ofReal (K * ε ^ (-β))),
    ∀ᵐ r ∂thinRaw γ w, (∀ ε : ℝ, 0 < ε → ∀ S : ℝ, {i | (r i).isSome ∧ lab r i ≤ S ∧ ENNReal.ofReal ε < D (fieldAt r i)}.Finite) ∧
      ∀ S : ℝ, TendstoUniformlyOn
        (fun ε v => ({i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < D (fieldAt r i)}.ncard : ℝ) / (K * ε ^ (-β)))
        (fun v => v) (𝓝[>] 0) (Icc 0 S) := by
  intro γ w hγ hw hw' D hD K β hK hβ hT
  have := sigmaFinite_bead hγ hw'
  have hA (ε : ℝ) : MeasurableSet {h | ENNReal.ofReal ε < D h} := measurableSet_lt measurable_const hD
  have h1 := S04C0.strongLaw_sets (poisson_nn hγ hw') hK hβ (A := fun δ => {h | ENNReal.ofReal δ < D h}) (fun δ _ => hA δ)
    (fun δ δ' _ h x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hx) hT
  filter_upwards [h1, MoT.S04J0.labels_sizes_sums hγ hw hw'] with r hr hl
  obtain ⟨hf, hu⟩ := hr
  simp only [count_eq _ _ (hA _)] at hf hu
  have hfin : ∀ ε : ℝ, 0 < ε → ∀ s : ℝ≥0, (entries r s {h | ENNReal.ofReal ε < D h}).Finite := fun ε hε s =>
    Set.encard_ne_top_iff.1 fun h => hf ε hε s (by rw [h]; rfl)
  refine ⟨fun ε hε S => (hfin ε hε S.toNNReal).subset fun i hi => ⟨hi.1, hi.2.1.trans (Real.le_coe_toNNReal S), hi.2.2⟩, fun S => ?_⟩
  have h2 := Metric.tendstoUniformlyOn_iff.1 (hu S.toNNReal)
  refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
  have h3 : Tendsto (fun ε : ℝ => K⁻¹ * ε ^ β) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul K⁻¹
    rwa [Real.zero_rpow hβ.ne', mul_zero] at this
  filter_upwards [h2 (δ / 2) (half_pos hδ), h3.eventually (gt_mem_nhds (half_pos hδ)), self_mem_nhdsWithin] with ε h4 h5 (hε : 0 < ε) v hv
  have h6 := h4 v.toNNReal (Real.toNNReal_le_toNNReal hv.2)
  have ev : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hv.1
  have hF := hfin ε hε v.toNNReal
  have e1 : (((entries r (v.toNNReal : ℝ) {h | ENNReal.ofReal ε < D h}).encard : ℝ≥0∞)).toReal =
      (entries r (v.toNNReal : ℝ) {h | ENNReal.ofReal ε < D h}).ncard := by
    rw [← hF.cast_ncard_eq]; simp
  rw [e1, ev] at h6
  rw [ev] at hF
  set B := entries r v {h | ENNReal.ofReal ε < D h} with hB
  set C := {i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < D (fieldAt r i)} with hC
  have hCB : C ⊆ B := fun i hi => ⟨hi.1, hi.2.1.le, hi.2.2⟩
  have c1 : C.ncard ≤ B.ncard := Set.ncard_le_ncard hCB hF
  have c2 : B.ncard ≤ C.ncard + 1 := by
    have hs : (B \ C).ncard ≤ 1 := by
      refine (Set.ncard_le_one (hF.subset sdiff_subset)).2 fun i hi j hj => ?_
      have g : ∀ i ∈ B \ C, lab r i = v := fun i hi => le_antisymm hi.1.2.1 (not_lt.1 fun h => hi.2 ⟨hi.1.1, h, hi.1.2.2⟩)
      exact hl.2.1 i j hi.1.1 hj.1.1 ((g i hi).trans (g j hj).symm)
    have := Set.ncard_sdiff_add_ncard_of_subset hCB hF
    omega
  have c1' : (C.ncard : ℝ) ≤ B.ncard := by exact_mod_cast c1
  have c2' : (B.ncard : ℝ) ≤ C.ncard + 1 := by exact_mod_cast c2
  have hp : 0 < ε ^ β := Real.rpow_pos_of_pos hε _
  have e2 : (C.ncard : ℝ) / (K * ε ^ (-β)) = K⁻¹ * ε ^ β * C.ncard := by
    rw [Real.rpow_neg hε.le]; field_simp
  have hk : 0 < K⁻¹ * ε ^ β := mul_pos (inv_pos.2 hK) hp
  have g1 := mul_le_mul_of_nonneg_left c1' hk.le
  have g2 := mul_le_mul_of_nonneg_left c2' hk.le
  show dist v ((C.ncard : ℝ) / (K * ε ^ (-β))) < δ
  rw [e2, Real.dist_eq, abs_lt]
  rw [Real.dist_eq, abs_lt] at h6
  constructor <;> linarith [h6.1, h6.2]

end MoT.S04C2B
