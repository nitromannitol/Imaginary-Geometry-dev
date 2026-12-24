import IGBlueprint.Lib.N3_2Product
import IGBlueprint.Lib.N3_2Disintegrate
import IGBlueprint.Lib.N3_2OrdersYu

/-! Construct the ordered pair from independent inputs. The other conditional
law is determined by the rectangle identity and the existence of a paste. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint

def pairInput (k a b : ℝ) := (adjLaw k a (b+2)).prod (adjLaw k b 0)
def pairRead (x : Curve × Curve) := (joinRight x,x.1)
def pairLaw (k a b : ℝ) := (pairInput k a b).map pairRead

theorem measurable_pairRead : Measurable pairRead := measurable_joinRight.prodMk measurable_fst

theorem prob_adj {k : ℝ} (hk : 0 < k) (a b : ℝ) : IsProbabilityMeasure (adjLaw k a b) :=
  StageLaw.isProbabilityMeasure_chordal hk (ordered_adj _ _)

theorem prob_pair {k : ℝ} (hk : 0 < k) (a b : ℝ) : IsProbabilityMeasure (pairLaw k a b) := by
  haveI := prob_adj hk a (b+2)
  haveI := prob_adj hk b 0
  unfold pairLaw pairInput
  exact (Measure.isProbabilityMeasure_map_iff measurable_pairRead.aemeasurable).2 inferInstance

variable {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)

include hk ha hb in
theorem joint_rect_of_rectangle (rect : AdjacentRectangle k a b) {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pairLaw k a b (B ×ˢ A) =
      ∫⁻ r in B, holderDraw k (Word.adjacent a (b+2)) .left b r A ∂adjLaw k (a+b+2) 0 := by
  haveI := prob_adj hk.1 a (b+2)
  haveI := prob_adj hk.1 b 0
  rw [← rect hA hB,pairLaw,pairInput,
    Measure.map_apply measurable_pairRead (hB.prod hA),
    Measure.prod_apply (measurable_pairRead (hB.prod hA)),← lintegral_indicator hA]
  apply lintegral_congr_ae
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  filter_upwards [free_adj ho ha (show 0 ≤ b+2 by linarith)] with c hc
  by_cases h : c ∈ A
  · rw [indicator_of_mem h,right_holderDraw ho hb hc.2.2 hc.1 hc.2.1 hc.spec]
    unfold inChart
    have hm := N17_2Chart.aemeasurable_map isClosed_closure.isCompact
      hc.spec.1.2.2.2.2.1.1.1.2 (ae_trace hk.1 (ordered_adj b 0))
    unfold adjLaw
    rw [Measure.map_apply_of_aemeasurable hm hB]
    apply measure_congr
    filter_upwards [good_adjacent ho hb (show (-2:ℝ) < 0 by norm_num)] with y hy
    apply propext
    change (joinRight (c,y) ∈ B ∧ c ∈ A) ↔ y.map (incident c 1).chart ∈ B
    rw [joinRight_eq hc.spec hy.2,and_iff_left h]
  · rw [indicator_of_notMem h]
    simp [pairRead,Set.preimage,h]

include hk ha hb in
theorem joint_rect {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pairLaw k a b (B ×ˢ A) =
      ∫⁻ r in B, holderDraw k (Word.adjacent a (b+2)) .left b r A ∂adjLaw k (a+b+2) 0 :=
  joint_rect_of_rectangle hk ha hb (fun {_ _} hA hB => adjacent_rectangle hk ha hb hA hB) hA hB

/-- The only existence assertion needed to identify the second order. -/
def LeftPastes (k a b : ℝ) : Prop :=
  ∀ᵐ r ∂adjLaw k (a+b+2) 0, ∃ μ, HolderLaw k (Word.adjacent a (b+2)) .left b r μ

include hk ha hb in
theorem second_order_of_rectangle (rect : AdjacentRectangle k a b) (h : LeftPastes k a b) :
    letI := prob_pair hk.1 a b
    (pairInput k a b).map joinRight = adjLaw k (a+b+2) 0 ∧
      ∀ᵐ r ∂adjLaw k (a+b+2) 0,
        HolderLaw k (Word.adjacent a (b+2)) .left b r ((pairLaw k a b).condKernel r) := by
  haveI := prob_pair hk.1 a b
  haveI := prob_adj hk.1 (a+b+2) 0
  let L := holderDraw k (Word.adjacent a (b+2)) .left b
  have hl : ∀ᵐ r ∂adjLaw k (a+b+2) 0, HolderLaw k (Word.adjacent a (b+2)) .left b r (L r) :=
    h.mono fun r hr => Classical.epsilon_spec hr
  obtain ⟨e,he⟩ := probability_of_rectangles (J := pairLaw k a b) (L := L)
    (hl.mono fun _ h => h.1) (fun _ _ hB hA => joint_rect_of_rectangle hk ha hb rect hA hB)
  constructor
  · rw [pairLaw,Measure.fst,Measure.map_map measurable_fst measurable_pairRead] at e
    exact e
  · filter_upwards [he,hl] with r hr hr'
    rw [hr];exact hr'

include hk ha hb in
theorem second_order (h : LeftPastes k a b) :
    letI := prob_pair hk.1 a b
    (pairInput k a b).map joinRight = adjLaw k (a+b+2) 0 ∧
      ∀ᵐ r ∂adjLaw k (a+b+2) 0,
        HolderLaw k (Word.adjacent a (b+2)) .left b r ((pairLaw k a b).condKernel r) :=
  second_order_of_rectangle hk ha hb (fun {_ _} hA hB => adjacent_rectangle hk ha hb hA hB) h

include hk ha hb in
theorem factorization_of_rectangle (rect : AdjacentRectangle k a b) (hl : LeftPastes k a b) :
    Nonempty (Factorization (adjLaw k a (b+2)) (adjLaw k b 0) (adjLaw k (a+b+2) 0)) := by
  obtain ⟨D,hD,he⟩ := exists_decode
  have hJ := (second_order_of_rectangle hk ha hb rect hl).1
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  have hc := free_adj ho ha (show 0 ≤ b+2 by linarith)
  have hy := free_adj ho hb le_rfl
  have hr := free_adj ho (show -2 < a+b+2 by linarith) le_rfl
  rw [← hJ] at hr
  have h := ae_of_ae_map measurable_joinRight.aemeasurable hr
  haveI := prob_adj hk.1 a (b+2)
  haveI := prob_adj hk.1 b 0
  refine ⟨⟨diskCode,D,joinRight,measurable_diskCode,hD,measurable_joinRight,hJ,
    hc.mono (fun _ e => ⟨he _ e,he _ e.star⟩),hy.mono (fun _ e => ⟨he _ e,he _ e.star⟩),?_,?_⟩⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae hy,h] with x hx hy' hr'
    exact product_code hx hy' hr'
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae hy,h] with x hx hy' hr'
    exact reflected_product_code hx hy' hr'

include hk ha hb in
theorem factorization (hl : LeftPastes k a b) :
    Nonempty (Factorization (adjLaw k a (b+2)) (adjLaw k b 0) (adjLaw k (a+b+2) 0)) :=
  factorization_of_rectangle hk ha hb (fun {_ _} hA hB => adjacent_rectangle hk ha hb hA hB) hl

end IGBlueprint.Lib.N3_2
