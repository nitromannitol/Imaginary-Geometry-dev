import IGBlueprint.Lib.N3_2Left
import IGBlueprint.Lib.ExtYuFull
import IGBlueprint.Lib.ExtZhanFinal

/-! # Node 3.2 with the two literature inputs proved

The library's proof of 3.2 calls the cited theorems of Yu and Zhan as stated in `External/`. The twelve
theorems between those calls and the node are repeated here word for word, with the proved versions
`ExtYu.prop_2_1` and `ExtZhan.reversal_one_force` in their place. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N3_2.Closed
open YuWays

/-- The two orders, Yu Proposition 2.1 at zero powers. -/
theorem rectangle {k ρ : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hl : w.left.Pairwise (fun a b => b.1 < a.1)) (hr : w.right.Pairwise (fun a b => a.1 < b.1))
    (hρ : -2 < ρ) (ht : (tildeWord w ρ).legal)
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k (tildeWord w ρ) .right ρ c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left ρ y A ∂chordal k (tildeWord w ρ) := by
  obtain ⟨h₁,h₂⟩ := ExtYu.prop_2_1 k ρ hk w hw.1 hl hr (fun _ => 0) (fun _ => 0)
    hρ hw.2 ht.2 A B hA hB
  simpa [firstWay,secondWay,zero_factor] using h₁.trans h₂.symm

theorem adjacent_rectangle {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k (tildeWord (Word.adjacent a (b+2)) b) .right b c B
      ∂adjLaw k a (b+2)) =
      ∫⁻ y in B, holderDraw k (Word.adjacent a (b+2)) .left b y A ∂adjLaw k (a+b+2) 0 := by
  have h : (Word.adjacent a (b+2)).legal := by
    refine ⟨ordered_adj _ _,fun s r hr => ?_⟩
    rw [cum_adjacent_side _ _ _ hr]
    cases s <;> simp [Side.select] <;> linarith
  obtain ⟨ht,he⟩ := shifted_adjacent hk.1 ha hb
  rw [← he]
  exact rectangle hk h (by simp [Word.adjacent]) (by simp [Word.adjacent]) hb ht hA hB

theorem star_one {k r : ℝ} (hk : flowing k) (hr : 0 ≤ r) (s : Side) :
    let P := adjLaw k (s.select r 0) (s.select 0 r)
    P.map starPath = P := by
  have ho : (Word.one s 0 r).ordered := by
    rw [N7_1K.ordered_iff]
    cases s <;> simp [Word.one,Side.select]
  have he : adjLaw k (s.select r 0) (s.select 0 r) = chordal k (Word.one s 0 r) := by
    apply N14_1.chordal_eq_of_cum hk.1 (ordered_adj _ _) ho
    intro t x hx
    rw [cum_adjacent_side _ _ _ hx]
    symm
    cases t <;> cases s
    · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ x then r else 0) = r
      simp [hx]
    · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ x then r else 0) = r
      simp [hx]
  dsimp only
  rw [he,star_map]
  exact ExtZhan.reversal_one_force k r hk.1 hk.2 (by linarith [hk.2]) s

theorem star_one_general {k b : ℝ} (hk : flowing k) (hb : -2 < b)
    (W : Factorization (adjLaw k 0 (b+2)) (adjLaw k b 0) (adjLaw k (0+b+2) 0)) :
    (adjLaw k b 0).map starPath = adjLaw k b 0 := by
  haveI : IsProbabilityMeasure (adjLaw k 0 (b+2)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure (adjLaw k b 0) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have hp : (adjLaw k 0 (b+2)).map starPath = adjLaw k 0 (b+2) :=
    star_one hk (r := b+2) (by linarith) .right
  have hr : (adjLaw k (0+b+2) 0).map starPath = adjLaw k (0+b+2) 0 :=
    star_one hk (r := 0+b+2) (by linarith) .left
  exact (W.cancel_inputs hr).1 hp

/-- First choose the separator, then vary the left margin. The input to
the last step reads only the single normalized branch at the mark minus one. -/
theorem star_general {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)
    (hW : ∀ l r : ℝ, -2 < l → -2 < r →
      Nonempty (Factorization (adjLaw k l (r+2)) (adjLaw k r 0) (adjLaw k (l+r+2) 0)))
    {B : Curve × Curve → Curve} (hB : Measurable B)
    (hM : ((adjLaw k a (b+2)).prod (adjLaw k b 0)).map B = adjLaw k a b)
    (hE : ∀ᵐ x ∂(adjLaw k a (b+2)).prod (adjLaw k b 0),
      starPath (B x) = B (Prod.map starPath starPath x)) :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b := by
  haveI : IsProbabilityMeasure (adjLaw k a (b+2)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure (adjLaw k b 0) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have h (r : ℝ) (hr : -2 < r) : (adjLaw k r 0).map starPath = adjLaw k r 0 :=
    star_one_general hk hr (hW 0 r (by norm_num) hr).some
  have hq := h b hb
  have hp := ((hW a b ha hb).some.cancel_inputs (h _ (by linarith))).2 hq
  rw [← star_map]
  exact star_of_branch hp hq hB hM hE

variable {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)

include hk ha hb in
theorem joint_rect {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pairLaw k a b (B ×ˢ A) =
      ∫⁻ r in B, holderDraw k (Word.adjacent a (b+2)) .left b r A ∂adjLaw k (a+b+2) 0 := by
  haveI := prob_adj hk.1 a (b+2)
  haveI := prob_adj hk.1 b 0
  rw [← adjacent_rectangle hk ha hb hA hB,pairLaw,pairInput,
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
theorem second_order (h : LeftPastes k a b) :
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
    (hl.mono fun _ h => h.1) (fun _ _ hB hA => joint_rect hk ha hb hA hB)
  constructor
  · rw [pairLaw,Measure.fst,Measure.map_map measurable_fst measurable_pairRead] at e
    exact e
  · filter_upwards [he,hl] with r hr hr'
    rw [hr];exact hr'

include hk ha hb in
theorem factorization (hl : LeftPastes k a b) :
    Nonempty (Factorization (adjLaw k a (b+2)) (adjLaw k b 0) (adjLaw k (a+b+2) 0)) := by
  obtain ⟨D,hD,he⟩ := exists_decode
  have hJ := (second_order hk ha hb hl).1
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
theorem left_read_law (h : LeftPastes k a b) :
    (pairLaw k a b).map readLeft = adjLaw k a b := by
  haveI := prob_pair hk.1 a b
  haveI := prob_adj hk.1 (a+b+2) 0
  obtain ⟨he,hl⟩ := second_order hk ha hb h
  have hf : (pairLaw k a b).fst = adjLaw k (a+b+2) 0 := by
    rw [pairLaw,Measure.fst,Measure.map_map measurable_fst measurable_pairRead]
    exact he
  refine read_joint measurable_readLeft hf ?_
  filter_upwards [hl,marked_left hk (show -2 < a+b+2 by linarith)] with r hr hm
  refine Eq.trans (Measure.map_congr ?_) (left_branch_law hk.1 hm.2 hr).2
  filter_upwards [hr.2.1] with l hp
  exact readLeft_eq hm.2 hp.2.1 (branch_inside hm.2 hp)

include hk ha hb in
theorem left_read_star (h : LeftPastes k a b) :
    ∀ᵐ w ∂pairLaw k a b,
      starPath (readLeft w) = readLeft (Prod.map starPath starPath w) := by
  haveI := prob_pair hk.1 a b
  obtain ⟨he,hl⟩ := second_order hk ha hb h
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
theorem invariance_of_left_pastes
    (h : ∀ u v, -2 < u → -2 < v → LeftPastes k u v) :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b := by
  have h' := h a b ha hb
  refine star_general hk ha hb (fun u v hu hv => factorization hk hu hv (h u v hu hv))
    (measurable_readLeft.comp measurable_pairRead) ?_ ?_
  · rw [← Measure.map_map measurable_readLeft measurable_pairRead]
    exact left_read_law hk ha hb h'
  · haveI := prob_adj hk.1 a (b+2)
    haveI := prob_adj hk.1 b 0
    have ho : ordinary k := ⟨hk.1,hk.2.le⟩
    have e := ae_of_ae_map measurable_pairRead.aemeasurable (left_read_star hk ha hb h')
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (free_adj ho ha
        (show 0 ≤ b+2 by linarith)),
      Measure.quasiMeasurePreserving_snd.ae (free_adj ho hb le_rfl),e] with x hc hy he
    have hstar : Prod.map starPath starPath (pairRead x) =
        pairRead (Prod.map starPath starPath x) :=
      Prod.ext (joinRight_star hc hy) rfl
    rw [Function.comp_apply,he,hstar]
    rfl

include hk ha hb in
theorem reversed_adjacent :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = adjLaw k a b :=
  invariance_of_left_pastes hk ha hb (fun _ _ hu hv => left_pastes hk hu hv)

/-- Node 3.2. -/
theorem n3_2 (k a b : ℝ) (hk : flowing k) (ha : -2 < a) (hb : -2 < b) : AdjacentReversal k a b :=
  adjacentReversal_of_invariance hk.1 (reversed_adjacent hk ha hb)

end IGBlueprint.Lib.N3_2.Closed
