import IGBlueprint.Lib.N3_2Mark
import IGBlueprint.Lib.N3_2Coupling
import IGBlueprint.Lib.N3_2Joint

/-! The invariant two-line law gives the reversed branch in the left
component at minus one. The existence input here is solely a forward paste. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint

variable {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)

include hk ha hb in
theorem left_read_law_of_rectangle (rect : AdjacentRectangle k a b) (h : LeftPastes k a b) :
    (pairLaw k a b).map readLeft = adjLaw k a b := by
  haveI := prob_pair hk.1 a b
  haveI := prob_adj hk.1 (a+b+2) 0
  obtain ⟨he,hl⟩ := second_order_of_rectangle hk ha hb rect h
  have hf : (pairLaw k a b).fst = adjLaw k (a+b+2) 0 := by
    rw [pairLaw,Measure.fst,Measure.map_map measurable_fst measurable_pairRead]
    exact he
  refine read_joint measurable_readLeft hf ?_
  filter_upwards [hl,marked_left hk (show -2 < a+b+2 by linarith)] with r hr hm
  refine Eq.trans (Measure.map_congr ?_) (left_branch_law hk.1 hm.2 hr).2
  filter_upwards [hr.2.1] with l hp
  exact readLeft_eq hm.2 hp.2.1 (branch_inside hm.2 hp)

include hk ha hb in
theorem left_read_law (h : LeftPastes k a b) :
    (pairLaw k a b).map readLeft = adjLaw k a b :=
  left_read_law_of_rectangle hk ha hb (fun {_ _} hA hB => adjacent_rectangle hk ha hb hA hB) h

include hk ha hb in
theorem left_read_star_of_rectangle (rect : AdjacentRectangle k a b) (h : LeftPastes k a b) :
    ∀ᵐ w ∂pairLaw k a b,
      starPath (readLeft w) = readLeft (Prod.map starPath starPath w) := by
  haveI := prob_pair hk.1 a b
  obtain ⟨he,hl⟩ := second_order_of_rectangle hk ha hb rect h
  have hf : (pairLaw k a b).fst = adjLaw k (a+b+2) 0 := by
    rw [pairLaw,Measure.fst,Measure.map_map measurable_fst measurable_pairRead]
    exact he
  have hJ := (pairLaw k a b).disintegrate (pairLaw k a b).condKernel
  rw [hf] at hJ
  rw [← hJ]
  refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun
    (measurable_starPath.comp measurable_readLeft)
    (measurable_readLeft.comp (measurable_starPath.prodMap measurable_starPath))) ?_
  filter_upwards [hl,marked_left hk (show -2 < a+b+2 by linarith)] with r hr hm
  filter_upwards [hr.2.1] with l hp
  exact left_star hm.1 hm.2 hp

include hk ha hb in
theorem left_read_star (h : LeftPastes k a b) :
    ∀ᵐ w ∂pairLaw k a b,
      starPath (readLeft w) = readLeft (Prod.map starPath starPath w) :=
  left_read_star_of_rectangle hk ha hb (fun {_ _} hA hB => adjacent_rectangle hk ha hb hA hB) h

include hk ha hb in
theorem invariance_of_left_pastes_of
    (rect : ∀ u v, -2 < u → -2 < v → AdjacentRectangle k u v)
    (hOne : PositiveOneForceStar k)
    (h : ∀ u v, -2 < u → -2 < v → LeftPastes k u v) :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b := by
  have h' := h a b ha hb
  refine star_general_of hk ha hb hOne (fun u v hu hv => factorization_of_rectangle hk hu hv (rect u v hu hv) (h u v hu hv))
    (measurable_readLeft.comp measurable_pairRead) ?_ ?_
  · rw [← Measure.map_map measurable_readLeft measurable_pairRead]
    exact left_read_law_of_rectangle hk ha hb (rect a b ha hb) h'
  · haveI := prob_adj hk.1 a (b+2)
    haveI := prob_adj hk.1 b 0
    have ho : ordinary k := ⟨hk.1,hk.2.le⟩
    have e := ae_of_ae_map measurable_pairRead.aemeasurable (left_read_star_of_rectangle hk ha hb (rect a b ha hb) h')
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (free_adj ho ha
        (show 0 ≤ b+2 by linarith)),
      Measure.quasiMeasurePreserving_snd.ae (free_adj ho hb le_rfl),e] with x hc hy he
    have hstar : Prod.map starPath starPath (pairRead x) =
        pairRead (Prod.map starPath starPath x) :=
      Prod.ext (joinRight_star hc hy) rfl
    rw [Function.comp_apply,he,hstar]
    rfl

include hk ha hb in
theorem invariance_of_left_pastes
    (h : ∀ u v, -2 < u → -2 < v → LeftPastes k u v) :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b :=
  invariance_of_left_pastes_of hk ha hb
    (fun _ _ hu hv {_ _} hA hB => adjacent_rectangle hk hu hv hA hB)
    (fun r hr s => star_one hk hr s) h

end IGBlueprint.Lib.N3_2
