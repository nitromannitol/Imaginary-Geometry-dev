import IGBlueprint.Lib.N3_2SampleRead
import IGBlueprint.Lib.N3_2Invariance

/-! Pasting gives the existence required in the two orders of sampling.
The whole-pair symmetry then descends to the single branch. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open YuWays

variable {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)

include hk ha hb in
theorem left_pastes : LeftPastes k a b := by
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  filter_upwards [thin_ae hk (show -2 < a+b+2 by linarith)] with c h
  obtain ⟨hc,hm⟩ := h
  letI := countable_disks hc
  letI : ∀ i : Disks c, IsProbabilityMeasure (diskLaw k a b i) := prob_disk hk.1
  let P := diskProduct k a b c
  letI : IsProbabilityMeasure P := by unfold P diskProduct;infer_instance
  obtain ⟨F,hF,hgood⟩ := sample_map hc ho ha hb
  have he (p : Pocket) (hp : p.ofChord c) (hs : p.side = .left) :
      (fun Y => pullArc p (Y (diskOf hp hs))) =ᵐ[P] p.branch ∘ F := by
    filter_upwards [hgood] with Y hy
    obtain ⟨hY,ey⟩ := hy
    rw [Function.comp_apply,ey,Pocket.branch,between_pasted hc hY hp hs]
    rfl
  have hl (p : Pocket) (hp : p.ofChord c) (hs : p.side = .left) :
      HasLawOn (P.map F) p.branch (adjLaw k a b) :=
    law_factor hF (read_law hc ho ha hb hp hs) (he p hp hs)
  refine ⟨P.map F,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance,?_,?_,?_⟩
  · apply AeFactor.ae_map_of_ae hF
    filter_upwards [hgood] with Y hy
    obtain ⟨hY,ey⟩ := hy
    rw [ey]
    exact pasted hc hY hm
  · intro p hp hs
    refine ⟨Word.adjacent a b,⟨ordered_adj _ _,?_,?_⟩,hl p hp hs⟩
    · intro r hr
      rw [hs,cum_adjacent_side _ _ _ hr]
      rfl
    · intro x _
      unfold Pocket.read
      rw [hs,cum_adjacent_side _ _ _ (abs_nonneg _),cum_adjacent_side _ _ _ (abs_nonneg _)]
      rfl
  · intro n p hp hi
    exact across_factor hF (fun i => (hl _ (hp i).1 (hp i).2).1)
      (read_indep hc ho ha hb p hp hi) (fun i => he _ (hp i).1 (hp i).2)

include hk ha hb in
theorem reversed_adjacent :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b :=
  invariance_of_left_pastes hk ha hb (fun _ _ hu hv => left_pastes hk hu hv)

end IGBlueprint.Lib.N3_2
