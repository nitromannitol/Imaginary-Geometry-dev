import IGBlueprint.Lib.N25_6FinOf
import IGBlueprint.Lib.N25_6FinLaw
import IGBlueprint.Lib.N4_1Final

/-!
# Node 25.6: the interior tests of a surviving disk pair

`tested_of_equivalent`: the interior test of a usable nest only asks that the law of the opened pair
is equivalent to the chordal experiment; node 4.1 then gives the common Borel graph.

`diskTests`: the first half of `InteriorTests`, for every surviving disk pair and every usable nest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N37_3 (idLaunch)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

variable {o : Opening} {N : Nest}

theorem model_eq (o : Opening) : o.model = idLaunch o.word := rfl

theorem middle_le (hN : N.valid) : N.middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1

/-- The model experiment is the stopped path with the restricted field. -/
theorem model_experiment {k : ℝ} (hk : 0 < k) (hN : N.valid) (hw : o.word.ordered) :
    (∀ᵐ x ∂paired k o.word, o.model.segment N x.1 = x.1.through N.inner.edge.trace) ∧
    o.model.experiment N k = (paired k o.word).map fun x =>
      (x.1.through N.inner.edge.trace, restrictField N.middle.inside x.2) := by
  have h1 : ∀ᵐ x ∂paired k o.word, o.model.segment N x.1 = x.1.through N.inner.edge.trace := by
    filter_upwards [N37_3.ae_paired_geom hk hw] with x hx
    exact N37_3.segment_id hN o.word hx.1 hx.2
  refine ⟨h1, Measure.map_congr ?_⟩
  filter_upwards [h1] with x hx
  rw [hx]
  exact Prod.ext rfl (N37_3.localField_id hN k o.word x.2)

/-- **The interior test only asks for the equivalence with the chordal experiment.** -/
theorem tested_of_equivalent {k : ℝ} (hk : 0 < k) (hN : N.valid) (hw : o.word.ready)
    {J : Measure (Curve × Fld N.middle.inside)} (hJ : Equivalent J (o.model.experiment N k)) :
    o.tested N k J := by
  have hv := N37_3.idLaunch_valid hN hw
  obtain ⟨-, G, hGm, hG, -⟩ := (N4_1Final.n4_1 k hk).1 N o.model o.model hN hv hv
    (N37_3.idLaunch_matches N k o.word)
  refine ⟨hJ, G, hGm, ?_, hG, fun B hB hm => ?_⟩
  · have hS : MeasurableSet {x : Curve × Fld N.middle.inside | G x.2 = x.1} :=
      measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ x ∂o.model.experiment N k, G x.2 = x.1 :=
      (ae_map_iff (N4_1.experiment_aemeasurable hN hv hk) hS).2 hG.1
    exact hJ.1.ae_le h1
  · exact N4_1.agreement_transfer hGm ((N4_1Final.n4_1 k hk).1 N o.model B hN hv hB hm).1
      (N4_1.experiment_aemeasurable hN hv hk) (N4_1.experiment_aemeasurable hN hB hk) hG

/-- **The local field is the restriction of the half-plane field.** -/
theorem pullAdd_eq {t : Tube.Tub} (g : Tube.Ge t) {V : Window} (hV : V ≤ hWin) (q b C : ℝ)
    {term : ℂ → ℝ} (ht : ∀ z ∈ points V, Tube.cH g q b C z = term z) (h : DiskField) :
    pullAdd V t.f term h = restrictField V (Tube.XF g q b C h) := by
  have hz := g.z_pos
  have hf := fbij hz
  have hd0 : ∀ z ∈ points V, deriv t.f z ≠ 0 := fun z hz' =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hf.1 hf.2.injOn (hV hz')
  have hP : PullAdd t.f term h (restrictField V (Tube.XF g q b C h)) := by
    intro φ
    refine ⟨pushD hz (asTest hWin φ), ?_, fun z hz' => ?_, ?_⟩
    · refine (tsupport_pushD hz _).trans (image_mono ?_)
      rw [N2_3.coe_asTest φ (φ.tsupport_subset.trans hV)]
      exact φ.tsupport_subset
    · have := confPush_gen hf (asTest hWin φ) (hV hz')
      rw [N2_3.coe_asTest φ (φ.tsupport_subset.trans hV)] at this
      exact this
    · rw [N2_3R.restrictField_apply hV, Tube.XF_apply, N2_3.coe_asTest φ (φ.tsupport_subset.trans hV)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show Tube.cH g q b C z * φ z = term z * φ z
      by_cases hzV : z ∈ points V
      · rw [ht z hzV]
      · rw [φ.zero_on_compl hzV, Pi.zero_apply, mul_zero, mul_zero]
  exact N4_1.pullAdd_unique hd0 (Classical.epsilon_spec (p := PullAdd t.f term h) ⟨_, hP⟩) hP

/-- **The opened pair of a surviving disk pair is equivalent to the chordal experiment.** -/
theorem window_law {k b C : ℝ} (hk : 0 < k) (hu : o.usable N) {J : Measure DiskPair}
    (hS : Surv (geo_of_valid hu.1) k b C J) :
    o.word.ready ∧ Measurable (fun x : DiskPair => (o.toWindow N k b C x).2) ∧
      AEMeasurable (o.toWindow N k b C) J ∧
      Equivalent (J.map (o.toWindow N k b C)) (o.model.experiment N k) := by
  obtain ⟨t, rfl, g, hE, hterm, -⟩ := exists_tub hu
  have hN := hu.2.1
  have hV := middle_le hN
  obtain ⟨hw, -, Q, hQJ, hJQ, hlaw⟩ := Tube.stage_law hk hu.1 g hS hE
  obtain ⟨G, hGm, hG⟩ := N37_3.exists_atOpening hk hw hN
  obtain ⟨hGJ, hmap⟩ := hlaw N.middle.inside hV G hGm hG
  have hfield : ∀ h : DiskField, pullAdd N.middle.inside t.f
      (fun z => t.windowTerm N k b z - t.calibration k b C) h =
        restrictField N.middle.inside (Tube.XF g k b C h) := fun h =>
    pullAdd_eq g hV k b C (hterm k b C) h
  have hlf : Measurable fun x : DiskPair => restrictField N.middle.inside (Tube.XF g k b C x.2) :=
    (N2_3R.measurable_restrictField hV).comp ((Tube.measurable_XF g k b C).comp measurable_snd)
  set Φ : DiskPair → Curve × Fld N.middle.inside := fun x =>
    (G (restrictField N.middle.inside (Tube.XF g k b C x.2)),
      restrictField N.middle.inside (Tube.XF g k b C x.2)) with hΦ
  have hΦm : Measurable Φ := (hGm.comp hlf).prodMk hlf
  have hedge : ∀ r : Radial, t.toEdge N r = t.cut r := fun r => by
    have e : t.exitClock N r = t.time r := by
      unfold Opening.exitClock Tube.Tub.time
      rw [hE]; rfl
    unfold Opening.toEdge Tube.Tub.cut
    rw [e]
  have hae : t.toWindow N k b C =ᵐ[J] Φ := by
    filter_upwards [hGJ] with x hx
    show (t.toEdge N x.1, pullAdd N.middle.inside t.f _ x.2) = Φ x
    rw [hfield, hedge, hΦ, ← hx]
  refine ⟨hw, ?_, ⟨Φ, hΦm, hae⟩, ?_⟩
  · have : (fun x : DiskPair => (t.toWindow N k b C x).2) =
        fun x => restrictField N.middle.inside (Tube.XF g k b C x.2) := funext fun x => hfield x.2
    rw [this]; exact hlf
  · have e2 : t.model.experiment N k = Q.map Φ := by
      rw [(model_experiment hk hN hw.1).2, ← hmap]
      refine Measure.map_congr ?_
      filter_upwards [hG] with p hp
      rw [hp]
    rw [Measure.map_congr hae, e2]
    exact ⟨hJQ.map hΦm, hQJ.map hΦm⟩

/-- **The disk half of `InteriorTests`.** -/
theorem diskTests {k : ℝ} (hk : 0 < k) : ∀ a : CircleWord, ∀ b C, ∀ J, DiskSurvival k b C a J →
    ∀ (o : Opening) (N : Nest), o.a = a → o.usable N →
      o.tested N k (J.map (o.toWindow N k b C)) := by
  rintro a b C J hJ o N rfl hu
  obtain ⟨hw, -, -, hE⟩ := window_law hk hu (surv_of_diskSurvival (geo_of_valid hu.1) hJ)
  exact tested_of_equivalent hk hu.2.1 hw hE

end IGBlueprint.Lib.N25_6Fin
