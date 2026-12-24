import IGBlueprint.Lib.N78_SexFinDefs
import IGBlueprint.Lib.N78_SexDblLaw
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.CurveMeasCore

/-!
# 78.1, `DoublePointStep`

A measurable double point of the first path is visited exactly once by the second one: `visited_once` for the law of the second path given the
first one, and the passage to the law of the pair (`ae_pair_of`; the event is measurable by `measurableSet_once`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_SexDbl

open IGBlueprint IGBlueprint.Lib

/-- One visit, in terms of traces of parts with rational ends. -/
theorem once_iff (B : Curve) (y : Sph) : (∃ τ : ℝ, B.times y = {τ}) ↔ y ∈ B.trace ∧
    ∀ q r : ℚ, (0:ℝ) ≤ q → (q:ℝ) < r → (r:ℝ) ≤ 1 → ¬ (y ∈ (B.part 0 q).trace ∧ y ∈ (B.part r 1).trace) := by
  have e : ∀ q r : ℚ, (0:ℝ) ≤ q → (q:ℝ) < r → (r:ℝ) ≤ 1 → (B.part 0 q).trace = B.run '' Icc 0 (q:ℝ) ∧ (B.part r 1).trace = B.run '' Icc (r:ℝ) 1 :=
    fun q r h0 h1 h2 => ⟨N15_1.trace_part B le_rfl h0 (h1.le.trans h2), N15_1.trace_part B (h0.trans h1.le) h2 le_rfl⟩
  constructor
  · rintro ⟨τ, hτ⟩
    have hm : τ ∈ B.times y := by rw [hτ]; rfl
    refine ⟨⟨τ, hm.1, hm.2⟩, fun q r h0 h1 h2 ⟨k1, k2⟩ => ?_⟩
    rw [(e q r h0 h1 h2).1] at k1
    rw [(e q r h0 h1 h2).2] at k2
    obtain ⟨t, ht, hty⟩ := k1
    obtain ⟨t', ht', hty'⟩ := k2
    have m1 : t ∈ B.times y := ⟨⟨ht.1, ht.2.trans (h1.le.trans h2)⟩, hty⟩
    have m2 : t' ∈ B.times y := ⟨⟨(h0.trans h1.le).trans ht'.1, ht'.2⟩, hty'⟩
    rw [hτ, mem_singleton_iff] at m1 m2
    linarith [ht.2, ht'.1]
  · rintro ⟨⟨τ, hτ, hy⟩, h⟩
    have key : ∀ t ∈ B.times y, ∀ t' ∈ B.times y, ¬ t < t' := fun t ht t' ht' hlt => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq2
      have h0 : (0:ℝ) ≤ q := ht.1.1.trans hq1.le
      have h2 : (r:ℝ) ≤ 1 := hr2.le.trans ht'.1.2
      refine h q r h0 hr1 h2 ?_
      rw [(e q r h0 hr1 h2).1, (e q r h0 hr1 h2).2]
      exact ⟨⟨t, ⟨ht.1.1, hq1.le⟩, ht.2⟩, ⟨t', ⟨hr2.le, ht'.1.2⟩, ht'.2⟩⟩
    refine ⟨τ, Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2 ⟨hτ, hy⟩)⟩
    exact le_antisymm (not_lt.1 (key τ ⟨hτ, hy⟩ t ht)) (not_lt.1 (key t ht τ ⟨hτ, hy⟩))

theorem measurableSet_once {Z : Curve → Sph} (hZ : Measurable Z) : MeasurableSet {q : Curve × Curve | ∃ τ : ℝ, q.2.times (Z q.1) = {τ}} := by
  have hp : ∀ u v : ℝ, MeasurableSet {q : Curve × Curve | Z q.1 ∈ (q.2.part u v).trace} := fun u v => by
    have hm : Measurable fun q : Curve × Curve => (q.1, q.2.part u v) :=
      measurable_fst.prodMk (CurveMeas.measurable_part.comp
        (f := fun q : Curve × Curve => (q.2, u, v)) (measurable_snd.prodMk measurable_const))
    exact hm (N15_3.measurableSet_mem_trace hZ)
  simp only [once_iff, ofPred_and, ofPred_forall]
  refine (N15_3.measurableSet_mem_trace hZ).inter (MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
  exact ((hp 0 q).inter (hp r 1)).compl

/-- **From the conditional law to the pair**: the hypothesis is only almost sure under the law of the pair. -/
theorem ae_pair_of {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hG : Given P F G K) {E : Set (X × Y)} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), (F ω, y) ∈ E) : ∀ᵐ ω ∂P, (F ω, G ω) ∈ E := by
  obtain ⟨κ, hκ, hκK, -⟩ := N1_1.map_pair_eq_compProd hG
  have hN : MeasurableSet {x | κ x (Prod.mk x ⁻¹' Eᶜ) = 0} := (Kernel.measurable_kernel_prodMk_left hE.compl) (measurableSet_singleton 0)
  refine N1_1.ae_of_given hG hE ?_
  have h1 : ∀ᵐ x ∂P.map F, κ x (Prod.mk x ⁻¹' Eᶜ) = 0 := by
    refine (ae_map_iff hG.1 hN).2 ?_
    filter_upwards [h, ae_of_ae_map hG.1 hκK] with ω h1 h2
    show κ (F ω) _ = 0
    rw [h2]
    exact h1
  filter_upwards [h1, hκK] with x h1 h2
  rw [← h2]
  exact h1

/-- **`DoublePointStep`.** -/
theorem doublePointStep : N78_SexFin.DoublePointStep := by
  intro p P hp hP Z hZ hD
  obtain ⟨hprob, hprop, ⟨K, hG, hKc⟩, -⟩ := hP
  have hfst : AEMeasurable (Prod.fst : DirectedPair → Curve) P := measurable_fst.aemeasurable
  set Z' := hZ.mk Z with hZ'
  have hZm : Measurable Z' := hZ.measurable_mk
  set E : Set (Curve × Curve) := {q | Z' q.1 = pt 0} ∪ {q | ∃ τ : ℝ, q.2.times (Z' q.1) = {τ}} with hE
  have hEm : MeasurableSet E := ((hZm.comp measurable_fst) (measurableSet_singleton (pt 0))).union (measurableSet_once hZm)
  have hmk := ae_of_ae_map hfst hZ.ae_eq_mk
  have main : ∀ᵐ x ∂P, (x.1, x.2) ∈ E := by
    refine ae_pair_of hG hEm ?_
    filter_upwards [hD, hmk, ae_of_ae_map hfst hKc, ae_of_ae_map hfst hG.2.2.2.1] with x hx hZx hc hpr
    rcases hx with h0 | ⟨z, hz, hZz, t, t', htt, hA⟩
    · exact Eventually.of_forall fun B => Or.inl (by show Z' x.1 = pt 0; rw [hZ', ← hZx, h0])
    · have := hpr
      filter_upwards [visited_once hp hc hz htt hA] with B hB
      refine Or.inr ?_
      show ∃ τ : ℝ, B.times (Z' x.1) = {τ}
      rw [hZ', ← hZx, hZz]
      exact hB
  filter_upwards [main, hmk, hprop] with x hx hZx hpx
  rw [hZx]
  rcases hx with h0 | h0
  · change Z' x.1 = pt 0 at h0
    refine ⟨0, ?_⟩
    rw [← hZ', h0]
    obtain ⟨-, hs, hf, hdis⟩ := hpx
    refine Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2 ⟨unitInterval.zero_mem, hs⟩)
    by_contra hne
    rcases ht.1.2.lt_or_eq with h1 | h1
    · exact disjoint_left.1 hdis ⟨t, ⟨lt_of_le_of_ne ht.1.1 (Ne.symm hne), h1⟩, rfl⟩ (Or.inl ht.2)
    · have h2 := ht.2
      rw [h1] at h2
      exact OnePoint.coe_ne_infty _ (h2.symm.trans hf)
  · exact h0

end IGBlueprint.Lib.N78_SexDbl
