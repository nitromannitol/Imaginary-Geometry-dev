import IGBlueprint.Lib.N17_3FinDet

/-!
# Node 17.3: reversal of a path between two walls

`walls_rev`: if the law of the pair of walls and the law `Q` are invariant under the reversed reflection and, given
the walls, the path consists of independent pieces with the law `Q` in the gaps, then the law of the path is
invariant under the reversed reflection.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath)
open IGBlueprint.Lib.N17_1Fin (measurable_piece)

/-- The pieces of the reversed reflection. -/
theorem star_pieces {Q : Measure Curve} (hQ : Scaled Q) (hinv : Q.map starPath = Q) {G : Set Chamber}
    (hG : ∀ C ∈ G, C.marked ∧ C.U ⊆ half) {μ : Measure Curve}
    (h : independentPieces μ G fun C => inChart C.chart Q)
    (hp : ∀ᵐ c ∂μ, ∀ C ∈ G, (mate C).piece (starPath c) = (turn true (C.piece c)).map antiH) :
    independentPieces (μ.map starPath) (mate '' G) fun C => inChart C.chart Q := by
  have hS := measurable_starPath
  have hM := measurable_moved antiH true
  have he : ∀ C ∈ G, (mate C).piece ∘ starPath =ᵐ[μ] (fun c => (turn true c).map antiH) ∘ C.piece := fun C hC =>
    hp.mono fun c hc => hc C hC
  have hlaw : ∀ C ∈ G, (μ.map starPath).map (mate C).piece = inChart (mate C).chart Q := by
    intro C hC
    rw [Measure.map_map (measurable_piece _) hS, Measure.map_congr (he C hC),
      ← Measure.map_map hM (measurable_piece C), (h.1 C hC).2]
    exact ((carry_anti hQ hQ hinv).law C (hG C hC).1 (hG C hC).2).2
  refine ⟨?_, fun n f hf hD => ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨(measurable_piece _).aemeasurable, hlaw C hC⟩
  · have hg : ∀ i, mate (f i) ∈ G := fun i => by
      obtain ⟨C, hC, hi⟩ := hD i
      rw [← hi, mate_mate]; exact hC
    have h1 := (h.2 n (fun i => mate (f i)) (mate_inj.comp hf) hg).comp (fun _ c => (turn true c).map antiH)
      fun _ => hM
    have h2 : iIndepFun (fun i => (f i).piece ∘ starPath) μ := h1.congr fun i => by
      have := (he _ (hg i)).symm
      rwa [mate_mate] at this
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h2 ⊢
    intro S sets hsets
    rw [Measure.map_apply hS (Finset.measurableSet_biInter _ fun i hi => measurable_piece _ (hsets i hi))]
    refine Eq.trans ?_ ((h2 S hsets).trans (Finset.prod_congr rfl fun i hi => ?_))
    · congr 1
      ext c; simp
    · rw [Measure.map_apply hS (measurable_piece _ (hsets i hi))]; rfl

theorem gap_marked {C : Chamber} {L R : Curve} (h : C.gap L R) : C.marked ∧ C.U ⊆ half :=
  ⟨h.1, N17_1Fin.gap_half h⟩

/-- **Reversal of a path between two walls.** -/
theorem walls_rev {Q : Measure Curve} (hQ : Scaled Q) (hinv : Q.map starPath = Q) {Λ : Measure (Curve × Curve)}
    [IsProbabilityMeasure Λ] (hΛ : Λ.map (Prod.map starPath starPath) = Λ) (θ : Kernel (Curve × Curve) Curve)
    [IsMarkovKernel θ]
    (h1 : ∀ᵐ w ∂Λ, independentPieces (θ w) {C | C.gap w.1 w.2} fun C => inChart C.chart Q)
    (h2 : ∀ᵐ z ∂Λ ⊗ₘ θ, frontierOrder z.1.1 z.1.2 z.2) :
    ((Λ ⊗ₘ θ).map Prod.snd).map starPath = (Λ ⊗ₘ θ).map Prod.snd := by
  have hS := measurable_starPath
  have hSS : Measurable (Prod.map starPath starPath) := hS.prodMap hS
  have h3 := h1.and (Measure.ae_ae_of_ae_compProd h2)
  have h4 := h3
  rw [← hΛ] at h4
  have h5 := ae_of_ae_map hSS.aemeasurable h4
  have key : ∀ᵐ w ∂Λ, (θ w).map starPath = θ (Prod.map starPath starPath w) := by
    filter_upwards [h3, h5] with w ⟨a1, a2⟩ ⟨b1, b2⟩
    obtain ⟨c, hc⟩ := a2.exists
    have hL := hc.1
    have hR := hc.2.1
    have hL' := hc.2.2.1
    have hR' := hc.2.2.2.1
    have e : {C : Chamber | C.gap (Prod.map starPath starPath w).1 (Prod.map starPath starPath w).2} =
        mate '' {C | C.gap w.1 w.2} := gaps_star hL hR hL' hR'
    rw [e] at b1
    have hstar : ∀ᵐ c ∂θ w, Runs (starPath w.1) (mate '' {C | C.gap w.1 w.2}) (starPath c) ∧
        ∀ C ∈ {C : Chamber | C.gap w.1 w.2}, (mate C).piece (starPath c) = (turn true (C.piece c)).map antiH := by
      filter_upwards [a2] with c hc
      have hv := hc.2.2.2.2.2.2.2.2.2.2.2.1
      exact runs_star hL hL' (runs_of hc) (fun C hC => ⟨hv _ ⟨hC.2.2.1.2.1, hC.2.2.2.1.2.1⟩,
        hv _ ⟨hC.2.2.1.1, hC.2.2.2.1.1⟩⟩) fun C hC => (gap_marked hC).2
    have hprob : IsProbabilityMeasure ((θ w).map starPath) :=
      (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
    refine pieces_unique (L := starPath w.1) (star_pieces hQ hinv (fun C hC => gap_marked hC) a1
      (hstar.mono fun c h => h.2)) b1 (AeFactor.ae_map_of_ae hS (hstar.mono fun c h => h.1)) ?_
    filter_upwards [b2] with c hc
    have := runs_of hc
    rwa [e] at this
  have hsnd : (Λ ⊗ₘ θ).map Prod.snd = θ ∘ₘ Λ := Measure.snd_compProd Λ θ
  rw [hsnd]
  ext B hB
  rw [Measure.map_apply hS hB, Measure.bind_apply (hS hB) (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hB (Kernel.measurable _).aemeasurable]
  conv_rhs => rw [← hΛ, lintegral_map (Kernel.measurable_coe θ hB) hSS]
  refine lintegral_congr_ae ?_
  filter_upwards [key] with w hw
  rw [← hw, Measure.map_apply hS hB]

end IGBlueprint.Lib.N17_3Fin
