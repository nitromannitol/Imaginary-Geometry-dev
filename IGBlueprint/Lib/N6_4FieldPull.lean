import IGBlueprint.Lib.N6_4FieldGap
import IGBlueprint.Lib.N5_4CommonFields
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict

/-! Node 6.4, field comparison near the chord end, back in chart
coordinates. The Möbius chart is the inverse chart at the opposite point.
Pulling the two observed fields back along the Möbius chart with the
argument correction turns their equality on the Möbius window into the
matching relation on the chart window; a field coupling with that relation
lifts to a coupling of the path and field pairs. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N2_2Integrand

theorem mobS_eq (j : ℝ) (z : ℂ) : mobS j z = mobR (-j) z := by
  unfold mobS mobR
  push_cast
  rw [show -(j : ℂ) + z = -((j : ℂ) - z) by ring, show -(j : ℂ) * z = -((j : ℂ) * z) by ring,
    neg_div_neg_eq]

theorem mobS_mem_QH {j : ℝ} (hj : j ≠ 0) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    mobS j z ∈ QuantumZipper.H := by
  rw [mobS_eq]
  exact mobR_mem_QH (neg_ne_zero.2 hj) hz

theorem differentiableOn_mobS {j : ℝ} : DifferentiableOn ℂ (mobS j) QuantumZipper.H := by
  have e : mobS j = mobR (-j) := funext (mobS_eq j)
  rw [e]
  exact differentiableOn_mobR

theorem injOn_mobS {j : ℝ} (hj : j ≠ 0) : InjOn (mobS j) QuantumZipper.H := by
  have e : mobS j = mobR (-j) := funext (mobS_eq j)
  rw [e]
  exact injOn_mobR (neg_ne_zero.2 hj)

theorem sub_ne_zero_of_QH {j : ℝ} {z : ℂ} (hz : z ∈ QuantumZipper.H) : (j : ℂ) - z ≠ 0 := by
  intro h
  have e : z = (j : ℂ) := (sub_eq_zero.1 h).symm
  have h' : (0 : ℝ) < z.im := hz
  rw [e, Complex.ofReal_im] at h'
  exact lt_irrefl _ h'

theorem continuousOn_mobArg_mobS {j : ℝ} (hj : j ≠ 0) :
    ContinuousOn (fun ζ => mobArg j (mobS j ζ)) QuantumZipper.H :=
  continuousOn_mobArg.comp differentiableOn_mobS.continuousOn fun _ hζ => mobS_mem_QH hj hζ

/-- **Pulling the first observed field back along the Möbius chart.** -/
theorem restrict_of_obs {k j : ℝ} (hj : j ≠ 0) {O W' : Window} (hW'H : points W' ⊆ QuantumZipper.H)
    (hOH : points O ⊆ QuantumZipper.H) (hS : MapsTo (mobS j) (points W') (points O)) (hv : HField) :
    pullAdd W' (mobS j) (fun ζ => chi k * mobArg j (mobS j ζ))
      (coordField O (mobR j) (mobArg j) (chi k) hv) = restrictField W' hv := by
  have hW' : W' ≤ hWin := fun z hz => hW'H hz
  have ha : ContinuousOn (fun z => -chi k * mobArg j z) (points O) :=
    continuousOn_const.mul (continuousOn_mobArg.mono hOH)
  have hb : ContinuousOn (fun ζ => chi k * mobArg j (mobS j ζ)) (points W') :=
    continuousOn_const.mul ((continuousOn_mobArg_mobS hj).mono hW'H)
  have hm : MapsTo (mobR j) (points O) (points hWin) := fun z hz => mobR_mem_QH hj (hOH hz)
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp (differentiableOn_mobR.mono hOH) ((injOn_mobR hj).mono hOH)
    hm ha (differentiableOn_mobS.mono hW'H) ((injOn_mobS hj).mono hW'H) hS hb,
    ← N21_2.pullAdd_id_restrict hW']
  apply N4_6FieldRead.pullAdd_congr_on
  · intro ζ hζ
    exact mobR_mobS hj (sub_ne_zero_of_QH (hW'H hζ))
  · intro ζ _
    change -chi k * mobArg j (mobS j ζ) + chi k * mobArg j (mobS j ζ) = 0
    ring

/-- **Pulling the second observed field back along the Möbius chart.** -/
theorem coord_of_obs {k j : ℝ} (hj : j ≠ 0) {O W' D : Window} (hW'H : points W' ⊆ QuantumZipper.H)
    (hOH : points O ⊆ QuantumZipper.H) (hS : MapsTo (mobS j) (points W') (points O))
    (hR : MapsTo (mobR j) (points O) (points D)) {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (points D)) (hfi : InjOn f (points D))
    (hfm : MapsTo f (points D) QuantumZipper.H) (ha : ContinuousOn a (points D)) (hw : HField) :
    pullAdd W' (mobS j) (fun ζ => chi k * mobArg j (mobS j ζ))
      (coordField O (f ∘ mobR j) (fun z => a (mobR j z) + mobArg j z) (chi k) hw) =
      coordField W' f a (chi k) hw := by
  have ha' : ContinuousOn (fun z => -chi k * (fun z => a (mobR j z) + mobArg j z) z) (points O) :=
    continuousOn_const.mul ((ha.comp (differentiableOn_mobR.continuousOn.mono hOH) hR).add
      (continuousOn_mobArg.mono hOH))
  have hb : ContinuousOn (fun ζ => chi k * mobArg j (mobS j ζ)) (points W') :=
    continuousOn_const.mul ((continuousOn_mobArg_mobS hj).mono hW'H)
  have hm : MapsTo (f ∘ mobR j) (points O) (points hWin) := fun z hz => hfm (hR hz)
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp (hf.comp (differentiableOn_mobR.mono hOH) hR)
    (hfi.comp ((injOn_mobR hj).mono hOH) hR) hm ha'
    (differentiableOn_mobS.mono hW'H) ((injOn_mobS hj).mono hW'H) hS hb]
  apply N4_6FieldRead.pullAdd_congr_on
  · intro ζ hζ
    change f (mobR j (mobS j ζ)) = f ζ
    rw [mobR_mobS hj (sub_ne_zero_of_QH (hW'H hζ))]
  · intro ζ hζ
    change -chi k * (a (mobR j (mobS j ζ)) + mobArg j (mobS j ζ)) + chi k * mobArg j (mobS j ζ) =
      -chi k * a ζ
    rw [mobR_mobS hj (sub_ne_zero_of_QH (hW'H hζ))]
    ring

/-- **A field coupling with the matching relation lifts to the pairs.** -/
theorem exists_pair_coupling {k : ℝ} (hk : 0 < k) {v w : Word} (hv : v.ordered) (hw : w.ordered)
    {W' : Window} (hW'H : points W' ⊆ QuantumZipper.H) {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (points W')) (hfi : InjOn f (points W'))
    (hfm : MapsTo f (points W') QuantumZipper.H) (ha : Lift (points W') f a)
    {P : Measure (HField × HField)} (hP : IsProbabilityMeasure P)
    (hP₁ : P.map Prod.fst = v.field k) (hP₂ : P.map Prod.snd ≪ w.field k)
    (hrel : ∀ᵐ z ∂P, restrictField W' z.1 = coordField W' f a (chi k) z.2) :
    ∃ J : Measure ((Curve × HField) × (Curve × HField)), IsProbabilityMeasure J ∧
      J.map Prod.fst ≪ paired k w ∧ J.map Prod.snd = paired k v ∧
      ∀ᵐ p ∂J, restrictField W' p.2.2 = coordField W' f a (chi k) p.1.2 := by
  have hvG := (N15_6.fieldGraph_graphPath hk hv).1
  have hwG := (N15_6.fieldGraph_graphPath hk hw).1
  set Φv : HField → Curve × HField := fun g => (graphPath k v g, g) with hΦv
  set Φw : HField → Curve × HField := fun g => (graphPath k w g, g) with hΦw
  have hΦvm : Measurable Φv := hvG.prodMk measurable_id
  have hΦwm : Measurable Φw := hwG.prodMk measurable_id
  have hpv : (v.field k).map Φv = paired k v :=
    (N14_1.pathOf_graphPath hk hv (N14_1.hasLawOn_id (v.field k))).2
  have hpw : (w.field k).map Φw = paired k w :=
    (N14_1.pathOf_graphPath hk hw (N14_1.hasLawOn_id (w.field k))).2
  set G : HField × HField → (Curve × HField) × (Curve × HField) := fun z => (Φw z.2, Φv z.1)
    with hGdef
  have hG : Measurable G := (hΦwm.comp measurable_snd).prodMk (hΦvm.comp measurable_fst)
  refine ⟨P.map G, (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 hP, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hG]
    change P.map (Φw ∘ Prod.snd) ≪ _
    rw [← Measure.map_map hΦwm measurable_snd, ← hpw]
    exact hP₂.map hΦwm
  · rw [Measure.map_map measurable_snd hG]
    change P.map (Φv ∘ Prod.fst) = _
    rw [← Measure.map_map hΦvm measurable_fst, hP₁, hpv]
  · have hR : Measurable (restrictField (U := hWin) W') := N25_2.measurable_restrictField hW'H
    have hC : Measurable (coordField W' f a (chi k) : HField → Fld W') :=
      N4_1.measurable_pullAdd hf hfi hfm (fun z hz => (ha.2 z hz).1) (continuousOn_const.mul ha.1)
    have hMeas : MeasurableSet {p : (Curve × HField) × (Curve × HField) |
        restrictField W' p.2.2 = coordField W' f a (chi k) p.1.2} :=
      measurableSet_eq_fun (hR.comp (measurable_snd.comp measurable_snd))
        (hC.comp (measurable_snd.comp measurable_fst))
    exact (ae_map_iff hG.aemeasurable hMeas).2 hrel

end IGBlueprint.Lib.N6_4
