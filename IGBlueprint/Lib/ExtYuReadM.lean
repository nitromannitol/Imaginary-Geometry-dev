import IGBlueprint.Lib.ExtYuRead

/-!
# Measurability of the random path in a pocket
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint

namespace Reading

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {c : Curve} {p : Pocket} {G : Set Ω}
  {L R : Ω → ℝ≥0 → ℂ} (Q : Reading c p G L R)
include Q

omit [StandardBorelSpace Ω] in
theorem measurable_joint : Measurable fun x : Ω × ℝ≥0 => if x.1 ∈ G then R x.1 x.2 else 0 := by
  have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) (ω : Ω) => if ω ∈ G then R ω t else 0) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun t =>
      Measurable.ite Q.hG (Q.hRm t) measurable_const
    by_cases h : ω ∈ G
    · simp only [h, ite_true]; exact (Q.pair ω h).hR.1
    · simp only [h, ite_false]; exact continuous_const
  exact h1.comp measurable_swap

theorem measurable_tE : Measurable (tE G p R) := by
  refine measurable_of_graph (Γ := {x : Ω × ℝ≥0 | (x.1 ∈ G ∧ (if x.1 ∈ G then R x.1 x.2 else 0) = value p.entry) ∨
    (x.1 ∉ G ∧ x.2 = 0)}) ?_ fun ω t => ?_
  · exact ((measurable_fst Q.hG).inter (measurableSet_eq_fun Q.measurable_joint measurable_const)).union
      ((measurable_fst Q.hG).compl.inter (measurableSet_eq_fun measurable_snd measurable_const))
  · by_cases h : ω ∈ G
    · have h1 : value p.entry = R ω (tE G p R ω) := by rw [(Q.times h).entry]; rfl
      simp only [mem_ofPred_eq, h, true_and, not_true_eq_false, false_and, or_false, ite_true, h1]
      exact (Q.pair ω h).hR.2.1.eq_iff
    · simp only [mem_ofPred_eq, h, false_and, not_false_eq_true, true_and, false_or]
      rw [tE, dite_eq_right (fun h' => h h'.1)]

theorem measurable_tL : Measurable (tL G p R) := by
  refine measurable_of_graph (Γ := {x : Ω × ℝ≥0∞ | (x.1 ∈ G ∧ ((x.2 = ⊤ ∧ p.exit = pole) ∨ (x.2 ≠ ⊤ ∧ p.exit ≠ pole ∧
    (if x.1 ∈ G then R x.1 x.2.toNNReal else 0) = value p.exit))) ∨ (x.1 ∉ G ∧ x.2 = 0)}) ?_ fun ω t => ?_
  · have h1 : Measurable fun x : Ω × ℝ≥0∞ => if x.1 ∈ G then R x.1 x.2.toNNReal else 0 :=
      Q.measurable_joint.comp (measurable_fst.prodMk (ENNReal.measurable_toNNReal.comp measurable_snd))
    have h2 : MeasurableSet {x : Ω × ℝ≥0∞ | x.2 = ⊤} := measurableSet_eq_fun measurable_snd measurable_const
    exact ((measurable_fst Q.hG).inter ((h2.inter (MeasurableSet.const _)).union (h2.compl.inter
      ((MeasurableSet.const _).inter (measurableSet_eq_fun h1 measurable_const))))).union
      ((measurable_fst Q.hG).compl.inter (measurableSet_eq_fun measurable_snd measurable_const))
  · by_cases h : ω ∈ G
    · have T := Q.times h
      simp only [mem_ofPred_eq, h, true_and, not_true_eq_false, false_and, or_false, ite_true]
      cases hl : tL G p R ω with
      | top => simp only [T.exit_top hl, and_true, ne_eq, not_true_eq_false, false_and, and_false, or_false]
      | coe v =>
        have h1 := T.exit v hl
        have h2 : p.exit ≠ pole := by rw [h1]; exact pt_ne _
        have h3 : value p.exit = R ω v := by rw [h1]; rfl
        simp only [h2, and_false, false_or, ne_eq, not_false_eq_true, true_and, h3]
        constructor
        · rintro ⟨h4, h5⟩
          rw [← ENNReal.coe_toNNReal h4, (Q.pair ω h).hR.2.1 h5]
        · rintro rfl; exact ⟨ENNReal.coe_ne_top, by rw [ENNReal.toNNReal_coe]⟩
    · simp only [mem_ofPred_eq, h, false_and, not_false_eq_true, true_and, false_or]
      rw [tL, dite_eq_right (fun h' => h h'.1)]

theorem measurable_nrm (hne : G.Nonempty) (t : ℝ≥0) :
    Measurable fun ω => if ω ∈ G then nrm (pull p (R ω)) (tE G p R ω) (tL G p R ω) t else 0 := by
  obtain ⟨ω₀, hω₀⟩ := hne
  have hu := measurable_uno (Q.pair ω₀ hω₀) Q.hp
  have e : (fun ω => if ω ∈ G then nrm (pull p (R ω)) (tE G p R ω) (tL G p R ω) t else 0) =
      fun ω => if ω ∈ G then (if t ≤ tE G p R ω then 0 else if (t : ℝ≥0∞) < tL G p R ω then
        ENNReal.ofReal ‖uno p (R ω t)‖ else ⊤) else 0 := funext fun ω => by
    by_cases h : ω ∈ G
    · simp only [h, ite_true, nrm]
      by_cases h1 : t ≤ tE G p R ω
      · simp only [h1, ite_true]
      · by_cases h2 : (t : ℝ≥0∞) < tL G p R ω
        · simp only [h1, h2, ite_true, ite_false]
          rw [uno_pull (Q.pair ω h) Q.hp Q.hs (Q.times h) (not_le.1 h1).le h2]
        · simp only [h1, h2, ite_false]
    · simp only [h, ite_false]
  rw [e]
  exact Measurable.ite Q.hG (Measurable.ite (measurableSet_le measurable_const Q.measurable_tE) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const Q.measurable_tL)
      (hu.comp (Q.hRm t)).norm.ennreal_ofReal measurable_const)) measurable_const

theorem measurable_clkG (t : ℝ≥0) : Measurable (clkG G p R t) := by
  by_cases hne : G.Nonempty
  · have e : clkG G p R t = fun ω => if ω ∈ G then (⨆ n : ℕ, if ω ∈ G then
        nrm (pull p (R ω)) (tE G p R ω) (tL G p R ω) (t * min 1 (TopologicalSpace.denseSeq ℝ≥0 n)) else 0) +
          ((t - tE G p R ω : ℝ≥0) : ℝ≥0∞) else t := funext fun ω => by
      by_cases h : ω ∈ G
      · simp only [h, ite_true, clkG, clk]
        rw [sSup_Icc_eq (φ := fun u => nrm (pull p (R ω)) (tE G p R ω) (tL G p R ω) (t * u))
          ((Q.thread h).nrm_continuous.comp (continuous_const.mul continuous_id))]
      · simp only [h, ite_false, clkG]
    rw [e]
    exact Measurable.ite Q.hG ((Measurable.iSup fun n => Q.measurable_nrm hne _).add
      (measurable_coe_nnreal_ennreal.comp (measurable_const.sub Q.measurable_tE))) measurable_const
  · have e : clkG G p R t = fun _ => (t : ℝ≥0∞) := funext fun ω => ite_eq_right fun h => hne ⟨ω, h⟩
    rw [e]; exact measurable_const

theorem measurable_path (u : ℝ) : Measurable fun ω => pathG G p R ω u := by
  by_cases hne : G.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne
    have hu := measurable_uno (Q.pair ω₀ hω₀) Q.hp
    set T : Ω → ℝ≥0 := fun ω => if ω ∈ G then clkInv (pull p (R ω)) (tE G p R ω) (tL G p R ω) u else 0 with hT
    have hTm : Measurable T := by
      refine measurable_of_Iio fun t => ?_
      have e : T ⁻¹' Iio t = (G ∩ {ω | ENNReal.ofReal u < clkG G p R t ω}) ∪ (Gᶜ ∩ {_ω | 0 < t}) := by
        ext ω
        by_cases h : ω ∈ G
        · simp only [hT, mem_preimage, h, ite_true, mem_Iio, mem_union, mem_inter_iff, true_and, mem_ofPred_eq,
            mem_compl_iff, not_true_eq_false, false_and, or_false, clkG]
          exact (Q.thread h).clkInv_lt
        · simp only [hT, mem_preimage, h, ite_false, mem_Iio, mem_union, mem_inter_iff, false_and, mem_ofPred_eq,
            mem_compl_iff, not_false_eq_true, true_and, false_or]
      rw [e]
      exact (Q.hG.inter (measurableSet_lt measurable_const (Q.measurable_clkG t))).union
        (Q.hG.compl.inter (MeasurableSet.const _))
    have e : (fun ω => pathG G p R ω u) = fun ω => if ω ∈ G then uno p (if ω ∈ G then R ω (T ω) else 0)
        else u * Complex.I := funext fun ω => by
      by_cases h : ω ∈ G
      · simp only [pathG, h, ite_true, hT, threadPath]
        have h1 := (Q.thread h).clkInv_spec (u := u)
        exact (uno_pull (Q.pair ω h) Q.hp Q.hs (Q.times h) h1.1 h1.2.1).symm
      · simp only [pathG, h, ite_false]
    rw [e]
    exact Measurable.ite Q.hG (hu.comp (Q.measurable_joint.comp (measurable_id.prodMk hTm))) measurable_const
  · have e : (fun ω => pathG G p R ω u) = fun _ => (u : ℂ) * Complex.I := funext fun ω =>
      ite_eq_right fun h => hne ⟨ω, h⟩
    rw [e]; exact measurable_const

end Reading

end IGBlueprint.Lib.ExtYu
