import IGBlueprint.S76WeldingData
import MoT.S04C2BA
import MoT.S04L4H
import MoT.S04J0
import MoT.POIA
import MoT.S04C1
import MoT.SRO3

/-!
# 4.C2d and 4.C2g: the change of labels, restriction and concatenation

Text `06-levels.tex` 377-383, 398-401. Main theorems: `poisaction` (4.C2d), `cut` (4.C2g). 4.J0 is `S04J0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C2B

/-- The intensity of the thin wedge. -/
def inten (γ w : ℝ) : Measure (ℝ × HField) := (volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ w))

variable {γ w : ℝ}

theorem drift_pos (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) : 0 < -wedgeDrift γ w := by
  have := hγ.1; unfold wedgeDrift; rw [← neg_div]; exact div_pos (by linarith) this

theorem sigmaFinite_bead (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) : SigmaFinite (beadMeasure γ (-wedgeDrift γ w)) :=
  SRO3.sigmaFinite_beadMeasure hγ (drift_pos hγ hw')

theorem sigmaFinite_inten (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) : SigmaFinite (inten γ w) := by
  have := sigmaFinite_bead hγ hw'
  unfold inten; infer_instance

/-- The labelled beads are a Poisson process. -/
theorem poisson (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) : Lev.IsPoisson pointMeasure (inten γ w) (thinRaw γ w) := by
  have := sigmaFinite_inten hγ hw'
  exact S04J0.isPoisson_poissonSeq (inten γ w)

instance : IsProbabilityMeasure (thinRaw γ w) := by unfold thinRaw; infer_instance

/-- Two point measures with the same intensity have the same law. -/
theorem hasLawOn_of_poisson (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × HField)} (hN : AEMeasurable N P) (h : Lev.IsPoisson N (inten γ w) P) :
    HasLawOn P N ((thinRaw γ w).map pointMeasure) := by
  have := sigmaFinite_inten hγ hw'
  exact ⟨hN, (POIA.identDistrib h (poisson hγ hw') hN measurable_pointMeasure.aemeasurable).map_eq⟩

/-- **4.C2d, the change of labels** `eq:poisaction`. -/
theorem poisaction : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (b : ℝ),
    HasLawOn (thinRaw γ w)
      (fun r => pointMeasure fun n => (r n).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b))
      ((thinRaw γ w).map pointMeasure) := by
  intro γ w hγ hw hw' b
  have := sigmaFinite_bead hγ hw'
  set a := Real.exp (-wedgeDrift γ w * b) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hs : Measurable fun h : HField => shift h b := S04L4.measurable_shift b
  have hf : Measurable fun p : ℝ × HField => (a * p.1, shift p.2 b) :=
    (measurable_fst.const_mul _).prodMk (hs.comp measurable_snd)
  have e : (fun r : RawChain HField => pointMeasure fun n => (r n).map fun p => (a * p.1, shift p.2 b)) =
      fun r => (pointMeasure r).map fun p => (a * p.1, shift p.2 b) := funext fun r => pointMeasure_map r hf
  rw [e]
  refine hasLawOn_of_poisson hγ hw' ((Measure.measurable_map _ hf).comp measurable_pointMeasure).aemeasurable ?_
  have h := POIA.isPoisson_map (poisson hγ hw') hf
  have e2 : (inten γ w).map (fun p => (a * p.1, shift p.2 b)) = inten γ w := by
    unfold inten
    have h1 := Measure.map_prod_map (volume.restrict (Ioi (0 : ℝ))) (beadMeasure γ (-wedgeDrift γ w)) (measurable_const_mul a) hs
    rw [map_mul_vol ha0, (MoT.S04C1.beadSymm hγ (drift_pos hγ hw')).2.2.1 b, ← ha] at h1
    refine Eq.trans h1.symm ?_
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 ha0).le,
      inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one, one_smul]
  rwa [e2] at h

/-- **4.C2g, restriction and concatenation.** -/
theorem cut : ∀ {γ : ℝ} {w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {T : ℝ} (hT : 0 ≤ T),
    IndepFun (fun r => pointMeasure (MoT.Sk04.upTo T r)) (fun r => pointMeasure (MoT.Sk04.after T r)) (thinRaw γ w) ∧
    HasLawOn (thinRaw γ w) (fun r => pointMeasure (MoT.Sk04.after T r)) ((thinRaw γ w).map pointMeasure) ∧
    HasLawOn ((thinRaw γ w).prod (thinRaw γ w)) (fun q => pointMeasure (MoT.Sk04.putAfter T q.1 q.2)) ((thinRaw γ w).map pointMeasure) := by
  intro γ w hγ hw hw' T hT
  have := sigmaFinite_bead hγ hw'
  have := sigmaFinite_inten hγ hw'
  have hm := measurable_pointMeasure (X := ℝ × HField)
  have hP := poisson hγ hw'
  have hgt := measurableSet_gt' (X := HField) T
  have hle := measurableSet_le' (X := HField) T
  have hmv (u : ℝ) := measurable_move (X := HField) u
  have e1 : (inten γ w).restrict {p | T < p.1} = (volume.restrict (Ioi T)).prod (beadMeasure γ (-wedgeDrift γ w)) := by
    refine (restrict_intensity _ (B := Ioi T) measurableSet_Ioi).trans ?_
    rw [inter_eq_right.2 (Ioi_subset_Ioi hT)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [pointMeasure_upTo, pointMeasure_after]
    have h := POIA.indepFun_restrict hP hm.aemeasurable hle hgt
      (Set.disjoint_left.2 fun p (h1 : p.1 ≤ T) (h2 : T < p.1) => absurd h1 (not_le.2 h2))
    exact h.comp measurable_id (Measure.measurable_map _ (hmv (-T)))
  · simp only [pointMeasure_after]
    refine hasLawOn_of_poisson hγ hw' ((Measure.measurable_map _ (hmv _)).comp
      ((POIA.measurable_restr hgt).comp hm)).aemeasurable ?_
    have h := POIA.isPoisson_map (POIA.isPoisson_restrict hP hgt) (hmv (-T))
    rw [e1, map_move_intensity, add_neg_cancel] at h
    exact h
  · simp only [pointMeasure_putAfter, pointMeasure_upTo]
    have m1 : Measurable fun q : RawChain HField × RawChain HField => (pointMeasure q.1).restrict {p | p.1 ≤ T} :=
      (POIA.measurable_restr hle).comp (hm.comp measurable_fst)
    have m2 : Measurable fun q : RawChain HField × RawChain HField => (pointMeasure q.2).map fun p => (p.1 + T, p.2) :=
      (Measure.measurable_map _ (hmv T)).comp (hm.comp measurable_snd)
    have p1 : Lev.IsPoisson (fun q : RawChain HField × RawChain HField => pointMeasure q.1) (inten γ w)
        ((thinRaw γ w).prod (thinRaw γ w)) :=
      POIA.isPoisson_of_identDistrib hP ⟨hm.aemeasurable, (hm.comp measurable_fst).aemeasurable, by
        have h := Measure.map_map (μ := (thinRaw γ w).prod (thinRaw γ w)) hm measurable_fst
        rw [Measure.map_fst_prod, measure_univ, one_smul] at h
        exact h⟩
    have p2 : Lev.IsPoisson (fun q : RawChain HField × RawChain HField => pointMeasure q.2) (inten γ w)
        ((thinRaw γ w).prod (thinRaw γ w)) :=
      POIA.isPoisson_of_identDistrib hP ⟨hm.aemeasurable, (hm.comp measurable_snd).aemeasurable, by
        have h := Measure.map_map (μ := (thinRaw γ w).prod (thinRaw γ w)) hm measurable_snd
        rw [Measure.map_snd_prod, measure_univ, one_smul] at h
        exact h⟩
    have hi : IndepFun (fun q : RawChain HField × RawChain HField => (pointMeasure q.1).restrict {p | p.1 ≤ T})
        (fun q => (pointMeasure q.2).map fun p => (p.1 + T, p.2)) ((thinRaw γ w).prod (thinRaw γ w)) :=
      indepFun_prod ((POIA.measurable_restr hle).comp hm) ((Measure.measurable_map _ (hmv T)).comp hm)
    have h2 := POIA.isPoisson_map p2 (hmv T)
    have e2 : (inten γ w).map (fun p => (p.1 + T, p.2)) = (inten γ w).restrict {p | T < p.1} := by
      rw [e1]; unfold inten; rw [map_move_intensity, zero_add]
    rw [e2] at h2
    have h := POIA.isPoisson_add (POIA.isPoisson_restrict p1 hle) h2 m1.aemeasurable m2.aemeasurable hi
    have e3 : (inten γ w).restrict {p | p.1 ≤ T} + (inten γ w).restrict {p | T < p.1} = inten γ w := by
      have : {p : ℝ × HField | T < p.1} = {p | p.1 ≤ T}ᶜ := by ext p; simp
      rw [this, Measure.restrict_add_restrict_compl hle]
    rw [e3] at h
    refine hasLawOn_of_poisson hγ hw' (Measure.measurable_of_measurable_coe _ fun A hA => ?_).aemeasurable h
    simp only [Measure.add_apply]
    exact ((Measure.measurable_coe hA).comp m1).add ((Measure.measurable_coe hA).comp m2)

end MoT.S04C2B
