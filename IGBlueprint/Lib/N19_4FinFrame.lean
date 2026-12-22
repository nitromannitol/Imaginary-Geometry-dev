import IGBlueprint.Lib.N19_4FinKer
import IGBlueprint.Lib.N19_4FinConv
import IGBlueprint.Lib.N19_4FinDefs

/-!
# Node 19.4: a counterflow given its two walls

`gap_pair`: a frame whose walls are read off a pair of curves is given by a kernel over the law of the pair.
`chord_iff`: if the law of the pair is invariant under the reversed reflection, the chord is invariant exactly when
the chord in the gaps is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N17_1Fin IGBlueprint.Lib.N17_3Fin
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath)
open IGBlueprint.Lib.N15_1 (walksPast fixed_walks)

variable {K : ℝ} {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- **A frame given its two walls.** -/
theorem gap_pair (hK : 4 < K) {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (hlr : l + r < 2 * crit K + 2)
    (F : N17_1Fin.Frame K b w P h X E) (hv : ∀ᵐ ω ∂P, Shows K b E l r ω)
    {A : Ω → Curve × Curve} (hA : AEMeasurable A P) (hg : ∀ᵐ ω ∂P, N17_3Fin.Walls K b X E A ω) :
    ∃ θ : Kernel (Curve × Curve) Curve, IsMarkovKernel θ ∧
      (P.map A ⊗ₘ θ).map Prod.snd = inChart exchange (chordal K w) ∧
      (∀ᵐ a ∂P.map A, independentPieces (θ a) {C | C.gap a.1 a.2} (fun C => inChart C.chart (adjLaw K l r))) ∧
      (∀ᵐ z ∂P.map A ⊗ₘ θ, frontierOrder z.1.1 z.1.2 z.2) ∧ ∀ᵐ z ∂P.map A ⊗ₘ θ, Wal z.1.1 z.1.2 z.2 := by
  have hex : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hc : AEMeasurable (fun ω => (X ω).path.map exchange) P := hex.comp_aemeasurable F.meas
  set A' := hA.mk A with hA'
  set c' := hc.mk _ with hc'
  have eA := hA.ae_eq_mk
  have ec := hc.ae_eq_mk
  have hη : walkKer (dual K) b P E ∘ₘ P = P := by
    ext S hS
    rw [Measure.bind_apply hS (Kernel.measurable _).aemeasurable,
      ← CondKernelAe.lintegral_condExpKernel (m := walksPast (dual K) b E) hS]
    exact lintegral_congr fun ω => by rw [walkKer_apply]
  have hmk : IsMarkovKernel (walkKer (dual K) b P E) := by unfold walkKer; infer_instance
  obtain ⟨θ, h1, h2, h3⟩ := kernel_fine (P := P) hA.measurable_mk hc.measurable_mk (walkKer (dual K) b P E) hη
    (by
      filter_upwards [fixed_walks F.hist, hg, eA,
        CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) (hg.and eA)] with ω₀ h1 h2 h3 h4
      rw [walkKer_apply]
      filter_upwards [h1, h4] with ω h5 ⟨h6, h7⟩
      rw [← h7, ← h3]
      refine Prod.ext ?_ ?_
      · exact chord_ext h6.1.1 h2.1.1 h6.1.2 h2.1.2 (h6.2.2.2.1.trans (h5.2.trans h2.2.2.2.1.symm))
      · exact chord_ext h6.2.1.1 h2.2.1.1 h6.2.1.2 h2.2.1.2 (h6.2.2.2.2.trans (h5.1.trans h2.2.2.2.2.symm)))
    (R := fun a μ => independentPieces μ {C | C.gap a.1 a.2} (fun C => inChart C.chart (adjLaw K l r)))
    (fun x ρ hρ hρ' => by
      have : IsMarkovKernel ((walkKer (dual K) b P E).map c') := Kernel.IsMarkovKernel.map _ hc.measurable_mk
      exact mix_pieces _ hρ')
    (by
      filter_upwards [gap_kernel hK hl hr hlr F hv, hg, eA,
        CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) ec] with ω₀ h1 h2 h3 h4
      rw [Kernel.map_apply _ hc.measurable_mk, walkKer_apply]
      obtain ⟨h5, h6⟩ := h1 _ _ _ h2.2.2.1.order h2.2.2.2.1 h2.2.2.2.2
      rw [← h3]
      refine ⟨fun C hC => ?_, fun n f hf hD => ?_⟩
      · refine ⟨(measurable_piece C).aemeasurable, ?_⟩
        rw [Measure.map_map (measurable_piece C) hc.measurable_mk]
        refine Eq.trans (Measure.map_congr ?_) (h5 C hC).2
        filter_upwards [h4] with ω h7
        show C.piece (hc.mk _ ω) = _
        rw [← h7]
      · have h7 := (h6 n f hf hD).congr (g := fun i ω => (f i).piece (c' ω)) fun i => by
          filter_upwards [h4] with ω h8
          show (f i).piece _ = (f i).piece (c' ω)
          rw [hc', ← h8]
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h7 ⊢
        intro S sets hsets
        rw [Measure.map_apply hc.measurable_mk
          (Finset.measurableSet_biInter _ fun i hi => measurable_piece _ (hsets i hi))]
        refine Eq.trans ?_ ((h7 S hsets).trans (Finset.prod_congr rfl fun i hi => ?_))
        · congr 1
          ext ω; simp [hc']
        · rw [Measure.map_apply hc.measurable_mk (measurable_piece _ (hsets i hi))]
          rfl)
  have hAA : P.map A = P.map A' := Measure.map_congr eA
  have hprob : IsProbabilityMeasure (P.map A') :=
    (Measure.isProbabilityMeasure_map_iff hA.measurable_mk.aemeasurable).2 inferInstance
  refine ⟨θ, h1, ?_, ?_⟩
  · rw [hAA, ← h2, Measure.map_map measurable_snd (hA.measurable_mk.prodMk hc.measurable_mk)]
    show P.map c' = _
    rw [inChart, ← F.law, AEMeasurable.map_map_of_aemeasurable hex.aemeasurable F.meas]
    exact (Measure.map_congr ec).symm
  · rw [hAA]
    have h4 : ∀ᵐ z ∂P.map A' ⊗ₘ θ, frontierOrder z.1.1 z.1.2 z.2 := by
      rw [← h2]
      refine AeFactor.ae_map_of_ae (hA.measurable_mk.prodMk hc.measurable_mk) ?_
      filter_upwards [hg, eA, ec] with ω h5 h6 h7
      show frontierOrder (hA.mk A ω).1 (hA.mk A ω).2 (hc.mk _ ω)
      rw [← h6, ← h7]; exact h5.2.2.1.order
    refine ⟨h3, h4, ?_⟩
    rw [← h2]
    refine AeFactor.ae_map_of_ae (hA.measurable_mk.prodMk hc.measurable_mk) ?_
    filter_upwards [hg, eA, ec] with ω h5 h6 h7
    show Wal (hA.mk A ω).1 (hA.mk A ω).2 (hc.mk _ ω)
    rw [← h6, ← h7]; exact wal_of h5.2.2.1

theorem scaled_adj' (hK : 0 < K) (a b : ℝ) : Scaled (adjLaw K a b) :=
  ⟨fun _ hc => N16_1Fin.adj_dil hK hc, N3_2.ae_trace hK (N3_2.ordered_adj _ _)⟩

/-- **A chord is symmetric exactly when the chord in its gaps is.** -/
theorem chord_iff (hK : 4 < K) {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (hlr : l + r < 2 * crit K + 2)
    (F : N17_1Fin.Frame K b w P h X E) (hv : ∀ᵐ ω ∂P, Shows K b E l r ω)
    {A : Ω → Curve × Curve} (hA : AEMeasurable A P) (hg : ∀ᵐ ω ∂P, N17_3Fin.Walls K b X E A ω)
    (hΛ : (P.map A).map (Prod.map starPath starPath) = P.map A) :
    (chordal K w).map starPath = chordal K w ↔ Sym K l r := by
  have hK0 : 0 < K := by linarith
  obtain ⟨θ, hθ, h1, h2, h3, h4⟩ := gap_pair hK hl hr hlr F hv hA hg
  have hp : IsProbabilityMeasure (P.map A) := (Measure.isProbabilityMeasure_map_iff hA).2 inferInstance
  have hQ : IsProbabilityMeasure (adjLaw K l r) := N3_2.prob_adj hK0 l r
  have hex : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hS := measurable_starPath
  have e : (inChart exchange (chordal K w)).map starPath = inChart exchange ((chordal K w).map starPath) := by
    rw [inChart, inChart, Measure.map_map hS hex, Measure.map_map hex hS]
    congr 1
    funext c
    exact star_exchange c
  have e2 : (fun c : Curve => c.map exchange) ∘ (fun c : Curve => c.map exchange) = id := funext exch_exch
  constructor
  · intro h5
    refine walls_conv (scaled_adj' hK0 _ _) hΛ θ h2 h3 h4 ?_
    rw [h1, e, h5]
  · intro h5
    have h6 := walls_rev (scaled_adj' hK0 _ _) h5 hΛ θ h2 h3
    rw [h1, e] at h6
    have h7 := congrArg (fun μ : Measure Curve => μ.map fun c => c.map exchange) h6
    simp only [inChart] at h7
    rwa [Measure.map_map hex hex, Measure.map_map hex hex, e2, Measure.map_id, Measure.map_id] at h7

end IGBlueprint.Lib.N19_4Fin
