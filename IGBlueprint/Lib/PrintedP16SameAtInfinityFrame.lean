import IGBlueprint.Lib.PrintedP16SameAtInfinity
import IGBlueprint.Lib.CounterFrame

/-!
# The same boundary conditions far away, for the field `h`

The field which the seed reads is obtained from `h` by a change of sign and a translation, both
measurable bijections; a translation moves the disc by at most `‖z‖`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N25_7Fin (n25_7_of_prescription exists_algebra remote_ne tv_le_of_algebra)

/-- **The same boundary conditions far away**, for the field `h` and the counterflow line from
`z`. -/
theorem sameAtInfinity_counter (p : Seed) (hp : p.good) (z : ℂ) (J : Measure (PlanePair p))
    (hJ : CounterAt p z J) (hJf : J.map Prod.fst = p.rayLaw) (τ : PlaneRay → EReal)
    (hcs : CurveStop p.rayLaw τ) : SameAtInfinity p J τ := by
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  set e := counterFrame p hp z with he
  set K := J.map e with hKdef
  have hKP : PlanePrescription p K := counterAt_prescription hp hJ
  have hKf : K.map Prod.fst = p.rayLaw := (counterFrame_map_fst p hp z J).trans hJf
  have : IsProbabilityMeasure K := hKP.1
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).1 (hKdef ▸ hKP.1)
  -- the two sigma fields
  have hG : curveSigma p J τ = (curveSigma p K τ).comap e := by
    unfold curveSigma
    rw [MeasurableSpace.comap_iSup]
    exact iSup_congr fun n => (readSigma_comap_equiv e J
      (fun x : PlanePair p => x.1.prefixTo (stopAt τ n x.1))).symm
  have mG : @Measurable _ _ (curveSigma p K τ) (curveSigma p J τ) e.symm := by
    refine Measurable.of_comap_le ?_
    rw [hG, MeasurableSpace.comap_comp, e.self_comp_symm, MeasurableSpace.comap_id]
  have mO : ∀ R : ℝ, @Measurable _ _ (outerSigma p (R - ‖z‖)) (outerSigma p R) e.symm := by
    intro R
    refine Measurable.of_comap_le ?_
    change MeasurableSpace.comap e.symm (⨆ φ : {φ : Test ⊤ // resonant p.r φ ∧
      tsupport (φ : ℂ → ℝ) ⊆ (Metric.closedBall 0 R)ᶜ},
        MeasurableSpace.comap (fun x : PlanePair p => x.2.character φ.1) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun φ => ?_
    obtain ⟨φ, hres, hsupp⟩ := φ
    set ψ : Test ⊤ := PlaneTurn.tpush (-z) φ with hψ
    have hψa : ∀ x, ψ x = φ (x + z) := fun x => by
      have h := PlaneTurn.tpush_add (-z) φ (x + z)
      rwa [add_neg_cancel_right] at h
    have hψres : resonant p.r ψ := by
      unfold resonant at hres ⊢
      rw [hψ, IGBlueprint.Lib.N34_3.mass_tpush]
      exact hres
    have hψsupp : tsupport (ψ : ℂ → ℝ) ⊆ (Metric.closedBall 0 (R - ‖z‖))ᶜ := by
      intro x hx
      have e1 : (ψ : ℂ → ℝ) = (φ : ℂ → ℝ) ∘ Homeomorph.addRight z := funext hψa
      rw [e1, tsupport_comp_eq_preimage] at hx
      have h := hsupp hx
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at h ⊢
      have h2 := norm_add_le x z
      change R < ‖x + z‖ at h
      linarith
    have hch : (fun x : PlanePair p => x.2.character φ) ∘ e.symm =
        (starRingEnd ℂ) ∘ fun y : PlanePair p => y.2.character ψ := by
      funext y
      change (negRed p.r (IGBlueprint.Lib.N34_3.moveRed p.r (-z) y.2)).character φ =
        starRingEnd ℂ (y.2.character ψ)
      have h1 : (negRed p.r (IGBlueprint.Lib.N34_3.moveRed p.r (-z) y.2)).character φ =
          starRingEnd ℂ ((IGBlueprint.Lib.N34_3.moveRed p.r (-z) y.2).character φ) := by
        rw [negRed, IGBlueprint.Lib.N21_2.character_reduce hr hres]
        change cis (-((IGBlueprint.Lib.N34_3.moveRed p.r (-z) y.2).rep φ)) =
          starRingEnd ℂ (cis ((IGBlueprint.Lib.N34_3.moveRed p.r (-z) y.2).rep φ))
        rw [cis, cis, ← Complex.exp_conj]
        simp
      rw [h1, IGBlueprint.Lib.N34_3.moveRed, IGBlueprint.Lib.N21_2.character_reduce hr hres,
        IGBlueprint.Lib.N34_3.moveField_zero_apply]
      rfl
    rw [MeasurableSpace.comap_comp, hch, ← MeasurableSpace.comap_comp]
    refine le_trans (MeasurableSpace.comap_mono Complex.continuous_conj.measurable.comap_le) ?_
    exact le_iSup (fun φ : {φ : Test ⊤ // resonant p.r φ ∧
      tsupport (φ : ℂ → ℝ) ⊆ (Metric.closedBall 0 (R - ‖z‖))ᶜ} =>
        MeasurableSpace.comap (fun x : PlanePair p => x.2.character φ.1) inferInstance)
      ⟨ψ, hψres, hψsupp⟩
  intro ε hε
  have h := sameAtInfinity p hp K hKP hKf τ hcs ε hε
  have ht : Tendsto (fun R : ℝ => R - ‖z‖) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_id
  filter_upwards [ht.eventually h] with R hR
  intro C hC
  have hC' : MeasurableSet[(curveSigma p K τ).prod (outerSigma p (R - ‖z‖))]
      (Prod.map e.symm e.symm ⁻¹' C) := by
    have hm : @Measurable (PlanePair p × PlanePair p) (PlanePair p × PlanePair p)
        ((curveSigma p K τ).prod (outerSigma p (R - ‖z‖)))
        ((curveSigma p J τ).prod (outerSigma p R)) (Prod.map e.symm e.symm) := by
      refine Measurable.of_comap_le ?_
      change MeasurableSpace.comap (Prod.map e.symm e.symm)
          ((curveSigma p J τ).comap Prod.fst ⊔ (outerSigma p R).comap Prod.snd) ≤
        (curveSigma p K τ).comap Prod.fst ⊔ (outerSigma p (R - ‖z‖)).comap Prod.snd
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      refine sup_le_sup ?_ ?_
      · change MeasurableSpace.comap (e.symm ∘ Prod.fst) (curveSigma p J τ) ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono mG.comap_le
      · change MeasurableSpace.comap (e.symm ∘ Prod.snd) (outerSigma p R) ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (mO R).comap_le
    exact hm hC
  have key := hR _ hC'
  have e1 : K.real {y | τ y.1 ≠ ⊤ ∧ (y, y) ∈ Prod.map e.symm e.symm ⁻¹' C} =
      J.real {x | τ x.1 ≠ ⊤ ∧ (x, x) ∈ C} := by
    rw [measureReal_def, measureReal_def, hKdef, e.map_apply]
    congr 2
    ext x
    change (τ x.1 ≠ ⊤ ∧ (e.symm (e x), e.symm (e x)) ∈ C) ↔ _
    rw [e.symm_apply_apply]
    rfl
  have e2 : (K.prod K).real {q | τ q.1.1 ≠ ⊤ ∧ q ∈ Prod.map e.symm e.symm ⁻¹' C} =
      (J.prod J).real {q | τ q.1.1 ≠ ⊤ ∧ q ∈ C} := by
    have hp2 : K.prod K = (J.prod J).map (MeasurableEquiv.prodCongr e e) :=
      Measure.map_prod_map J J e.measurable e.measurable
    rw [measureReal_def, measureReal_def, hp2, (MeasurableEquiv.prodCongr e e).map_apply]
    congr 2
    ext ⟨x, y⟩
    change (τ x.1 ≠ ⊤ ∧ (e.symm (e x), e.symm (e y)) ∈ C) ↔ _
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rfl
  rwa [e1, e2] at key

end IGBlueprint.PrintedIV
