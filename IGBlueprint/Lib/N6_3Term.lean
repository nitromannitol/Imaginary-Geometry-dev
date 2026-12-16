import IGBlueprint.Lib.N6_3Init
import IGBlueprint.S03

/-!
# Node 6.3: the terminal bridge read through the conditional law given the initial stub

* **Disintegration** (`term_of_kernel`): the joint law of the initial stub at level `N` and the
  reversed chord disintegrates through the conditional law `termKernel μ N` of the reversed
  chord given the stub (Mathlib's `Measure.condKernel`; `Curve` is standard Borel). If for
  almost every chord this conditional law agrees with a reference on every germ set, the
  terminal bridge `hterm` of `n6_3_of_term` holds at level `N`.
* **Transfer of null events suffices** (`eq_of_null`): against a probability reference that is
  zero-one on germ sets, a probability measure that gives zero to every reference-null germ set
  agrees with it on every germ set. This is the form of the printed argument ("we transfer a
  terminal null event").
* **Node 6.3 from the conditional terminal null transfer** (`n6_3_of_null`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint

theorem measurable_stubRev (N : ℕ) : Measurable fun c : Curve => (stubSeq N c, c.rev) :=
  (measurable_stub _).prodMk N17_2Rev.continuous_rev.measurable

/-- **The conditional law of the reversed chord given the initial stub at level `N`.** -/
def termKernel (μ : Measure Curve) [IsFiniteMeasure μ] (N : ℕ) : Kernel Curve Curve :=
  (μ.map fun c => (stubSeq N c, c.rev)).condKernel

/-- **Disintegration through the initial stub.** -/
theorem term_of_kernel (μ β : Measure Curve) [IsFiniteMeasure μ] (N : ℕ)
    (h : ∀ᵐ c ∂μ, ∀ G, Germ stubSeq G → termKernel μ N (stubSeq N c) G = β G)
    (E : Set (Curve × Curve)) (hE : MeasurableSet E) (hs : ∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) :
    μ {c | (stubSeq N c, c.rev) ∈ E} = ∫⁻ c, β (Prod.mk (stubSeq N c) ⁻¹' E) ∂μ := by
  have hm := measurable_stubRev N
  set ρ : Measure (Curve × Curve) := μ.map fun c => (stubSeq N c, c.rev) with hρ
  have h1 : μ {c | (stubSeq N c, c.rev) ∈ E} = ρ E := (Measure.map_apply hm hE).symm
  have h2 : ρ E = (ρ.fst ⊗ₘ ρ.condKernel) E := by rw [ρ.disintegrate ρ.condKernel]
  have hmk : Measurable fun y => ρ.condKernel y (Prod.mk y ⁻¹' E) :=
    Kernel.measurable_kernel_prodMk_left hE
  have hfst : ρ.fst = μ.map (stubSeq N) :=
    Measure.fst_map_prodMk (measurable_stub _) N17_2Rev.continuous_rev.measurable
  rw [h1, h2, Measure.compProd_apply hE, hfst,
    lintegral_map hmk (show Measurable (stubSeq N) from measurable_stub _)]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with c hc
  exact hc _ (hs _)

/-- **Transfer of null events suffices** against a zero-one probability reference. -/
theorem eq_of_null {ν β : Measure Curve} [IsProbabilityMeasure ν] [IsProbabilityMeasure β]
    (h01 : ∀ G, Germ stubSeq G → ZeroOne β G)
    (h : ∀ G, Germ stubSeq G → β G = 0 → ν G = 0) :
    ∀ G, Germ stubSeq G → ν G = β G := by
  intro G hG
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hGc : Germ stubSeq Gᶜ := fun M => (hG M).compl
  rcases h01 G hG with h0 | h1
  · rw [h0, h G hG h0]
  · have hc : β Gᶜ = 0 := by rw [prob_compl_eq_one_sub hGm, h1, tsub_self]
    rw [h1]
    exact (prob_compl_eq_zero_iff hGm).1 (h Gᶜ hGc hc)

theorem isProbabilityMeasure_ref {k a b : ℝ} (hk : 0 < k) :
    IsProbabilityMeasure (inChart exchange (adjLaw k a b)) := by
  haveI : IsProbabilityMeasure (adjLaw k a b) :=
    StageLaw.isProbabilityMeasure_chordal hk (ordered_adjacent _ _)
  unfold inChart
  infer_instance

/-- **The terminal bridge from the conditional terminal null transfer.** -/
theorem hterm_of_null (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hnull : ∀ N, ∀ᵐ c ∂chordal k w, ∀ G, Germ stubSeq G →
      inChart exchange (adjLaw k (w.total .right) (w.total .left)) G = 0 →
      haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
      termKernel (chordal k w) N (stubSeq N c) G = 0) :
    ∀ (N : ℕ) (E : Set (Curve × Curve)), MeasurableSet E →
      (∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) →
      chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
        ∫⁻ c, inChart exchange (adjLaw k (w.total .right) (w.total .left))
          (Prod.mk (stubSeq N c) ⁻¹' E) ∂chordal k w := by
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  haveI := isProbabilityMeasure_ref (a := w.total .right) (b := w.total .left) hk.1
  have h01 := zeroOne_exchange fun T hT =>
    adj_germ_zeroOne k _ _ hk.1 (total_gt hw .right) (total_gt hw .left) T hT
  intro N E hE hs
  haveI : IsMarkovKernel (termKernel (chordal k w) N) := by unfold termKernel; infer_instance
  refine term_of_kernel _ _ N ?_ E hE hs
  filter_upwards [hnull N] with c hc
  exact eq_of_null h01 hc

/-- **The terminal germ of an adjacent chord** (unconditional), from the first clause of the
adjacent reversal (the statement of 3.2): the reversed adjacent chord is the reference with the
exchanged weights. -/
theorem term_adj {k a b : ℝ} (hrev : AdjacentReversal k a b) (G : Set Curve)
    (hG : Germ stubSeq G) :
    adjLaw k a b (Curve.rev ⁻¹' G) = inChart exchange (adjLaw k b a) G := by
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  rw [← hrev.1, backwards, Measure.map_apply N17_2Rev.continuous_rev.measurable hGm]

/-- **The terminal null transfer, integrated**: the conditional null transfer gives the
unconditional terminal identification. -/
theorem term_uncond (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hnull : ∀ N, ∀ᵐ c ∂chordal k w, ∀ G, Germ stubSeq G →
      inChart exchange (adjLaw k (w.total .right) (w.total .left)) G = 0 →
      haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
      termKernel (chordal k w) N (stubSeq N c) G = 0)
    (G : Set Curve) (hG : Germ stubSeq G) :
    chordal k w (Curve.rev ⁻¹' G) = inChart exchange (adjLaw k (w.total .right) (w.total .left)) G := by
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have h := hterm_of_null k w hk hw hnull 0 (univ ×ˢ G) (MeasurableSet.univ.prod hGm)
    (fun y => by simpa [Set.mk_preimage_prod_right] using hG)
  simp only [Set.mk_preimage_prod_right (mem_univ _), mem_prod, mem_univ, true_and,
    lintegral_const, measure_univ, mul_one] at h
  exact h

/-- **Node 6.3 from the conditional terminal null transfer.** -/
theorem n6_3_of_null (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hnull : ∀ N, ∀ᵐ c ∂chordal k w, ∀ G, Germ stubSeq G →
      inChart exchange (adjLaw k (w.total .right) (w.total .left)) G = 0 →
      haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
      termKernel (chordal k w) N (stubSeq N c) G = 0) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_term k w hk hw (hterm_of_null k w hk hw hnull)

end IGBlueprint.Lib.N6_3
