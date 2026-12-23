import IGBlueprint.Lib.N17_1FinData
import IGBlueprint.Lib.N17_1FinProd

/-!
# Node 17.1: critical cut and ordered conditional traversals

`n17_1`: the critical counterflow in the strip chart, cut at its first visit of zero. The two arms are functions of
the path with the law of the strip arms, the first one is a function of the past, the rest has the residual law
given the past, and given the arms all pieces of the path in the gaps are independent critical paths.
`strip_walks` adds the law of the second arm given the past: in the pocket of the first arm `A` it is the chord with
the word `(k-4; 0, -k/2)`, `k = dual K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin

variable {K : ℝ}

/-- **The residual law is the law of the future in the pocket of the arm.** -/
theorem residual_eq (hK : narrow K) {A : Curve} (hA : landed A) :
    (futLaw K).map (fun f => glue (A, f)) = residual K A := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hg : Measurable fun f : Curve => glue (A, f) := measurable_glue.comp measurable_prodMk_left
  have hcomp : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hxd : MapsTo exchange (closure half) (closure half) := N3_2.mapsTo_exchange
  unfold residual chordIn
  rw [(exists_inc hA).old, inv_one, futLaw, inChart, Measure.map_map hg measurable_ex]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hK0 (fut_legal hK).1] with c hc
  have ht : (c.map exchange).trace ⊆ closure half := by
    rw [N6_3Fin.map_trace_of N17_2Rev.continuous_exchange]
    rintro _ ⟨z, hz, rfl⟩; exact hxd (hc hz)
  show glue (A, c.map exchange) = _
  rw [glue_eq hA ht, N17_2Chart.map_map hcomp hcomp hc N17_2Rev.continuous_exchange.continuousOn hxd
    ((chart_cont hA).comp cont_up.continuousOn up_closed)]
  rfl

/-- The two arms in the strip. -/
def arms (x : Curve × Curve) : Arms := (x.1, inread x)

theorem measurable_arms : Measurable arms := measurable_fst.prodMk measurable_inread

theorem fine_pieces (hK : 0 < K) {θ η : Kernel Curve Curve} [IsMarkovKernel θ] [IsMarkovKernel η]
    {x x' : Curve × Curve} (hx : x' = x)
    (h1 : independentPieces (θ x.1) {C | C.gap (escaping x.1) (alongRay .right)}
        (fun C => inChart C.chart (critical K)) ∧
      independentPieces (η x.2) {C | C.gap (wallB x.2) (alongRay .right)}
        fun C => inChart C.chart (critical K))
    (h2 : ∀ᵐ y ∂both θ η x, Fit x.1 x.2 y.1 y.2) :
    independentPieces ((both θ η x').map fun y => path (x', y)) (pastGaps (arms x) ∪ actualFuture (arms x))
      fun C => inChart C.chart (critical K) := by
  obtain ⟨A, B⟩ := x
  rw [hx]
  have e1 : (fun y => path ((A, B), y)) = glued A := rfl
  have e2 : arms (A, B) = (A, inread (A, B)) := rfl
  rw [e1, e2]
  rw [both_apply] at h2 ⊢
  exact glue_pieces hK h1.1 h1.2 h2

/-- The law of the second arm given the first one. -/
theorem second_eq (hK : narrow K) {A : Curve} (hA : landed A) :
    (chordal (dual K) (endw (dual K) 1)).map (fun B => inread (A, B)) =
      chordIn (incomingChart A) (dual K) (incoming (dual K) A) := by
  have hw : incoming (dual K) A = endw (dual K) 1 := by
    unfold incoming; rw [(exists_inc hA).old]; rfl
  rw [hw]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace (dual_range hK).1.1 (endw_ordered zero_le_one)] with c hc
  exact inread_eq (exists_inc hA) hc

/-- **The second arm given the past.** -/
theorem second_given (hK : narrow K) {θ η : Kernel Curve Curve} [IsMarkovKernel θ] [IsMarkovKernel η]
    {β : Curve → Curve} (hβ : Measurable β)
    (hfit : ∀ᵐ w ∂armsLaw K ⊗ₘ both θ η, landed w.1.1 ∧ w.1.2 = β w.2.2) {ν : Measure (Curve × Curve)}
    [IsProbabilityMeasure ν]
    (hν : (armsLaw K ⊗ₘ both θ η).map (fun w => ((w.2.1, w.1.1), w.2.2)) = ν.prod (futLaw K)) :
    Given (armsLaw K ⊗ₘ both θ η) (fun w => (w.2.1, w.1.1)) (fun w => inread w.1)
      fun x => chordIn (incomingChart x.2) (dual K) (incoming (dual K) x.2) := by
  have pA := lawA hK
  have pB := lawB hK
  have pf := fut_prob hK
  have pm : IsProbabilityMeasure (armsLaw K) := by unfold armsLaw; infer_instance
  set M := armsLaw K ⊗ₘ both θ η with hM
  have he : Measurable fun w : (Curve × Curve) × (Curve × Curve) => ((w.2.1, w.1.1), w.2.2) := by fun_prop
  have hH : Measurable fun z : (Curve × Curve) × Curve => inread (z.1.2, β z.2) :=
    measurable_inread.comp (by fun_prop)
  have h1 := given_prod (μ := ν) (ν := futLaw K) hH
  have hb : (futLaw K).map β = chordal (dual K) (endw (dual K) 1) := by
    have e1 : (ν.prod (futLaw K)).map Prod.snd = futLaw K := by rw [Measure.map_snd_prod, measure_univ, one_smul]
    have e2 : (armsLaw K).map Prod.snd = chordal (dual K) (endw (dual K) 1) := by
      unfold armsLaw; rw [Measure.map_snd_prod, measure_univ, one_smul]
    have e3 : M.map Prod.fst = armsLaw K := Measure.fst_compProd _ _
    rw [← e1, ← hν, Measure.map_map measurable_snd he, Measure.map_map hβ (measurable_snd.comp he), ← e2, ← e3,
      Measure.map_map measurable_snd measurable_fst]
    exact Measure.map_congr (hfit.mono fun w h => h.2.symm)
  have h2 : Given (ν.prod (futLaw K)) Prod.fst (fun z => inread (z.1.2, β z.2))
      fun x => chordIn (incomingChart x.2) (dual K) (incoming (dual K) x.2) := by
    refine N9_4Fin.given_congr h1 (AeFactor.ae_map_of_ae measurable_fst ?_)
    rw [← hν]
    refine AeFactor.ae_map_of_ae he ?_
    filter_upwards [hfit] with w hw
    show (futLaw K).map (fun f => inread (w.1.1, β f)) = chordIn (incomingChart w.1.1) _ _
    have hi : Measurable fun B : Curve => inread (w.1.1, B) := measurable_inread.comp measurable_prodMk_left
    rw [← second_eq hK hw.1, ← hb, Measure.map_map hi hβ]
    rfl
  refine given_of_joint h2 (by fun_prop) (measurable_inread.comp measurable_fst).aemeasurable ?_
  rw [← hν, Measure.map_map (measurable_fst.prodMk hH) he]
  refine Measure.map_congr ?_
  filter_upwards [hfit] with w hw
  show ((w.2.1, w.1.1), inread (w.1.1, w.1.2)) = ((w.2.1, w.1.1), inread (w.1.1, β w.2.2))
  rw [hw.2]

/-- **17.1 with the law of the second arm.** -/
theorem strip_walks (K : ℝ) (hK : narrow K) :
    let P := stripCounter K
    ∃ F : Curve → Arms, HasLawOn P F (stripArms (dual K)) ∧
      Recovers P beforeZero (Prod.fst ∘ F) ∧
      (∀ᵐ c ∂P, critSplit c (F c)) ∧
      Given P (fun c => (beforeZero c,(F c).1)) afterZero (residual K ∘ Prod.snd) ∧
      Conditional P F id (fun a μ => independentPieces μ (pastGaps a ∪ actualFuture a)
        (fun C => inChart C.chart (critical K))) ∧
      Given P (fun c => (beforeZero c, (F c).1)) (Prod.snd ∘ F)
        fun x => chordIn (incomingChart x.2) (dual K) (incoming (dual K) x.2) := by
  intro P
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨θ, η, t1, e1, hind, ⟨α, β, hα, hβ, hfit⟩, hP, ν, hν, hν'⟩ := split_data hK
  have pA := lawA hK
  have pB := lawB hK
  have pf := fut_prob hK
  have pm : IsProbabilityMeasure (armsLaw K) := by unfold armsLaw; infer_instance
  set M := armsLaw K ⊗ₘ both θ η with hM
  have hPM : P = M.map path := hP
  have hp := measurable_path
  have hb : Measurable beforeZero := N37_3.measurable_through isClosed_singleton
  have hfst : M.map Prod.fst = armsLaw K := Measure.fst_compProd _ _
  -- the arms as a function of the path
  obtain ⟨F, hF, -, hF'⟩ := AeFactor.ae_factor (P := M) hp (measurable_arms.comp measurable_fst)
    (ψ := fun c => (α (beforeZero c), inread (α (beforeZero c),
      β ((afterZero c).map (toFuture (α (beforeZero c), c)))))) (by
    filter_upwards [hfit] with w ⟨h1, h2, h3⟩
    obtain ⟨c1, c2⟩ := h1.meet.cut
    show (w.1.1, inread w.1) = (α (beforeZero (w.2.1.join (glue (w.1.1, w.2.2)))), _)
    rw [show path w = w.2.1.join (glue (w.1.1, w.2.2)) from rfl, c1, c2, ← h2, to_future h1.past.1 h1.half,
      ← h3])
  -- the rest as a function of the path
  obtain ⟨g, hg, hg', -⟩ := AeFactor.ae_factor (P := M) hp
    (φ := fun w => glue (w.1.1, w.2.2)) (measurable_glue.comp (by fun_prop)) (ψ := afterZero) (by
    filter_upwards [hfit] with w hw
    exact hw.1.meet.cut.2.symm)
  have hafter : AEMeasurable afterZero P := ⟨g, hg, by rw [hPM]; exact hg'⟩
  -- the arms determine the pair of independent paths
  obtain ⟨r, hr, -, hr'⟩ := AeFactor.ae_factor (P := armsLaw K) measurable_arms measurable_id
    (ψ := fun a => (a.1, a.2.map (InverseOn (incomingChart a.1) (closure half)))) (by
    filter_upwards [pair_ae hK] with x hx
    have h1 := hx.1.back_path
    exact Prod.ext rfl h1.symm)
  have hlaw : P.map F = (armsLaw K).map arms := by
    rw [hPM, Measure.map_map hF hp, ← hfst, Measure.map_map measurable_arms measurable_fst]
    exact Measure.map_congr (hF'.mono fun w h => h.symm)
  refine ⟨F, ⟨hF.aemeasurable, ?_⟩, ⟨hb.aemeasurable, α, hα, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hlaw, strip_eq (dual_range hK).1.1 (par_near hK).land]
    rfl
  · rw [hPM]
    refine AeFactor.ae_map_of_ae hp ?_
    filter_upwards [hfit, hF'] with w ⟨h1, h2, _⟩ h3
    show α (beforeZero (w.2.1.join (glue (w.1.1, w.2.2)))) = (F (path w)).1
    rw [← h3, h1.meet.cut.1, ← h2]
    rfl
  · rw [hPM]
    refine AeFactor.ae_map_of_ae hp ?_
    filter_upwards [hfit, hF'] with w h1 h3
    rw [← h3]
    exact crit_split h1.1
  · have hH : Measurable fun z : (Curve × Curve) × Curve => glue (z.1.2, z.2) :=
      measurable_glue.comp (by fun_prop)
    have h1 := given_prod (μ := ν) (ν := futLaw K) hH
    have he : Measurable fun w : (Curve × Curve) × (Curve × Curve) => ((w.2.1, w.1.1), w.2.2) := by fun_prop
    have h2 : Given (ν.prod (futLaw K)) Prod.fst (fun z => glue (z.1.2, z.2)) (residual K ∘ Prod.snd) := by
      refine N9_4Fin.given_congr h1 (AeFactor.ae_map_of_ae measurable_fst ?_)
      rw [← hν']
      refine AeFactor.ae_map_of_ae he ?_
      filter_upwards [hfit] with w hw
      exact residual_eq hK hw.1.past.1
    have hX : Measurable fun c => (beforeZero c, (F c).1) := hb.prodMk (measurable_fst.comp hF)
    refine given_of_joint h2 hX.aemeasurable hafter ?_
    have h3 : AEMeasurable (fun c => ((beforeZero c, (F c).1), afterZero c)) P := hX.aemeasurable.prodMk hafter
    rw [hPM] at h3 ⊢
    rw [AEMeasurable.map_map_of_aemeasurable h3 hp.aemeasurable, ← hν',
      Measure.map_map (measurable_fst.prodMk hH) he]
    refine Measure.map_congr ?_
    filter_upwards [hfit, hF'] with w ⟨h1, h2, _⟩ h4
    obtain ⟨c1, c2⟩ := h1.meet.cut
    show ((beforeZero (path w), (F (path w)).1), afterZero (path w)) = ((w.2.1, w.1.1), glue (w.1.1, w.2.2))
    rw [← h4, show path w = w.2.1.join (glue (w.1.1, w.2.2)) from rfl, c1, c2]
    rfl
  · refine ⟨_, given_of_joint (given_fine (both θ η) hp measurable_arms hr (hr'.mono fun x h => h.symm))
      hF.aemeasurable aemeasurable_id ?_, ?_⟩
    · rw [hPM, Measure.map_map (hF.prodMk measurable_id) hp]
      refine Measure.map_congr ?_
      filter_upwards [hF'] with w hw
      show (F (path w), path w) = (arms w.1, path w)
      rw [← hw]; rfl
    · rw [hlaw]
      refine AeFactor.ae_map_of_ae measurable_arms ?_
      filter_upwards [hind, hr', Measure.ae_ae_of_ae_compProd hfit] with x h1 h2 h3
      exact fine_pieces hK0 h2.symm h1 (h3.mono fun y hy => hy.1)
  · have hX : Measurable fun c => (beforeZero c, (F c).1) := hb.prodMk (measurable_fst.comp hF)
    have hY : Measurable (Prod.snd ∘ F) := measurable_snd.comp hF
    refine given_of_joint (second_given hK hβ (hfit.mono fun w h => ⟨h.1.past.1, h.2.2⟩) hν')
      hX.aemeasurable hY.aemeasurable ?_
    rw [hPM, Measure.map_map (hX.prodMk hY) hp]
    refine Measure.map_congr ?_
    filter_upwards [hfit, hF'] with w h1 h4
    show ((beforeZero (path w), (F (path w)).1), (F (path w)).2) = ((w.2.1, w.1.1), inread w.1)
    rw [← h4, show path w = w.2.1.join (glue (w.1.1, w.2.2)) from rfl, h1.1.meet.cut.1]
    rfl

/-- **17.1.** -/
theorem n17_1 (K : ℝ) (hK : narrow K) :
    let P := stripCounter K
    ∃ F : Curve → Arms, HasLawOn P F (stripArms (dual K)) ∧
      Recovers P beforeZero (Prod.fst ∘ F) ∧
      (∀ᵐ c ∂P, critSplit c (F c)) ∧
      Given P (fun c => (beforeZero c,(F c).1)) afterZero (residual K ∘ Prod.snd) ∧
      Conditional P F id (fun a μ => independentPieces μ (pastGaps a ∪ actualFuture a)
        (fun C => inChart C.chart (critical K))) := by
  obtain ⟨F, h1, h2, h3, h4, h5, -⟩ := strip_walks K hK
  exact ⟨F, h1, h2, h3, h4, h5⟩

end IGBlueprint.Lib.N17_1Fin
