import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N27_3JointDefs

/-! Node 27.3: the law of the gate path and field, and the measurable test of one arm. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

theorem gate_law {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) :
    IsProbabilityMeasure b.law ∧
    let f := fun h : HField => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h
    let c := fun h => graphPath k (b.word k x θ) (f h)
    Measurable (fun h => (c h, f h)) ∧
    HasLawOn b.law (fun h => (c h, f h)) (paired k (b.word k x θ)) := by
  have hw := N5_2.word_ordered b k x θ
  have hH : InteractingSLE.IsGFFWithBoundaryData b.law id b.value b.changes :=
    N42_1WordField.gffLaw_boundary b.changes.finite_toSet (N42_1WordField.steps_mean_spec hb)
  have hp : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
      (ContinuousOn.locallyIntegrableOn (fun z hz =>
        ((N42_1WordField.steps_mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
        QuantumZipper.isOpen_H.measurableSet)
  refine ⟨hp, ?_⟩
  intro f c
  have hfm : Measurable f := by
    refine N4_1.measurable_pullAdd (differentiable_id.add_const _).differentiableOn
      (fun a _ c _ e => add_right_cancel e) (fun z hz => ?_) (fun z _ => ?_) continuousOn_const
    · show 0 < (z + (x : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hz
    · rw [deriv_add_const, deriv_id'']
      exact one_ne_zero
  have hf : HasLawOn b.law f ((b.word k x θ).field k) :=
    N5_2.law_recentered_field hk hb hH x θ
  exact ⟨((N5_4.fieldGraph_graphPath hk.1 hw).1.comp hfm).prodMk hfm,
    N5_3.pathOf_graphPath hk.1 hw hf⟩

theorem arm_test {X : Type} [MeasurableSpace X]
    {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ)
    {N : Nest} (hn : N.valid)
    {F : X → ℂ → ℂ} {a : X → ℂ → ℝ}
    (hf : Measurable fun p : X × ℂ => F p.1 p.2)
    (ha : Measurable fun p : X × ℂ => a p.1 p.2)
    {G : Fld N.middle.inside → Curve} (hg : Measurable G)
    (ht : ∀ B : Launch, B.valid N → baseLaunch.matchesOn N k B →
      ∀ᵐ p ∂paired k B.word, G (B.localField N k p.2) = B.segment N p.1) :
    ∃ E : Set (X × HField), MeasurableSet E ∧ ∀ (r : X) (B : Launch),
      B.word = b.word k x θ → B.valid N →
      baseLaunch.matchesOn N k B →
      EqOn (F r) (localCoord B.embed) (points N.middle.inside) →
      EqOn (a r) B.arg (points N.middle.inside) →
      (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ QuantumZipper.Hbar ∧
        Tendsto (fun w => pt (F r w)) (𝓝[IGBlueprint.H] (value z)) (𝓝 (B.embed z))) →
      (∀ᵐ h ∂b.law, (r,h) ∈ E) ∧
      ∀ h : HField, (r,h) ∈ E →
        let c := graphPath k (b.word k x θ)
          (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h)
        c.start = pt 0 ∧ c.trace ⊆ closure half ∧
        G (B.localField N k (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h)) =
          B.segment N c := by
  obtain ⟨S, L, hS, hL, hcode⟩ := N4_6ReceivingCode.exists_receiving_code hn k hf ha
  obtain ⟨hp, hm, hlaw⟩ := gate_law hk hb x θ
  set f := fun h : HField => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h with hfd
  set c := fun h => graphPath k (b.word k x θ) (f h) with hcd
  have hstart : MeasurableSet {x : Curve × HField | x.1.start = pt 0 ∧ x.1.trace ⊆ closure half} :=
    ((N4_3Start.measurableSet_start (pt 0)).preimage measurable_fst).inter
      ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_fst)
  refine ⟨{q : X × HField | ((c q.2).start = pt 0 ∧ (c q.2).trace ⊆ closure half) ∧
    G (L (q.1, f q.2)) = S (q.1, c q.2)}, ?_, ?_⟩
  · have hcm : Measurable fun q : X × HField => (c q.2, f q.2) := hm.comp measurable_snd
    have hfm : Measurable fun q : X × HField => (q.1, f q.2) :=
      measurable_fst.prodMk (measurable_snd.comp hcm)
    have hsm : Measurable fun q : X × HField => (q.1, c q.2) :=
      measurable_fst.prodMk (measurable_fst.comp hcm)
    exact (hstart.preimage hcm).inter (measurableSet_eq_fun (hg.comp (hL.comp hfm)) (hS.comp hsm))
  intro r B hBw hBv hBm hBF hBa hBt
  obtain ⟨hSc, hLc⟩ := hcode r B hBv hBF hBa hBt
  refine ⟨?_, fun h hh => ?_⟩
  · have h1 := N4_1.ae_paired_geom hk.1 (N5_2.word_ordered b k x θ)
    have h2 := ht B hBv hBm
    rw [hBw] at h2
    have h3 := h1.and h2
    rw [← hlaw.2] at h3
    filter_upwards [ae_of_ae_map hlaw.1 h3] with h hh
    obtain ⟨⟨hs, htr⟩, hG⟩ := hh
    refine ⟨⟨hs, htr⟩, ?_⟩
    rw [hLc (f h), hSc (c h) hs htr]
    exact hG
  · obtain ⟨⟨hs, htr⟩, hG⟩ := hh
    refine ⟨hs, htr, ?_⟩
    rw [hLc (f h), hSc (c h) hs htr] at hG
    exact hG

end IGBlueprint.Lib.N27_3
