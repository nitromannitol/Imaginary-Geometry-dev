import IGBlueprint.Lib.N72_8FinDryLaw

/-!
# Node 72.8, `PastChart`: two lemmas on absolute continuity

`joint_pin`: a variable `S` is given by a value `q S` and an integer. If the joint law of `ρ` and `q S` is absolutely continuous against the product, so is the joint law of `ρ` and `S`.
`pin_ac`: the half-plane field on `uB`, read modulo the period, is absolutely continuous against the field of a sheet on a disc, read modulo the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Drc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt sheetAt_over)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N72_8Fin.Dry
open LQGMetric (ZBAdmissible)

/-- **From the value modulo a countable set to the value.** -/
theorem joint_pin {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Ω → X} {S : Ω → Z}
    (hρ : AEMeasurable ρ μ) (hS : AEMeasurable S μ) {q : Z → Z} (hq : Measurable q) {k : Z → ℤ} (hk : Measurable k) {σ : ℤ → Z → Z} (hσ : ∀ n, Measurable (σ n))
    (hs : ∀ z, σ (k z) (q z) = z) {E : Set X} (hE : MeasurableSet E)
    (h : (μ.restrict (ρ ⁻¹' E)).map (fun x => (ρ x, q (S x))) ≪ (μ.map ρ).prod ((μ.map S).map q)) :
    (μ.restrict (ρ ⁻¹' E)).map (fun x => (ρ x, S x)) ≪ (μ.map ρ).prod (μ.map S) := by
  have p1 : IsProbabilityMeasure (μ.map S) := (Measure.isProbabilityMeasure_map_iff hS).2 inferInstance
  have p2 : IsProbabilityMeasure ((μ.map S).map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have nE : NullMeasurableSet (ρ ⁻¹' E) μ := hρ.nullMeasurableSet_preimage hE
  refine Measure.AbsolutelyContinuous.mk fun C hC h0 => ?_
  have h1 : ∀ᵐ y ∂μ.map ρ, (μ.map S) (Prod.mk y ⁻¹' C) = 0 := Measure.measure_ae_null_of_prod_null h0
  rw [Measure.map_apply_of_aemeasurable (hρ.prodMk hS).restrict hC, Measure.restrict_apply₀' nE]
  have key : ∀ n : ℤ, μ {x | ((ρ x, S x) ∈ C ∧ ρ x ∈ E) ∧ k (S x) = n} = 0 := fun n => by
    set l := (μ.map S).map q with hl
    have mn : MeasurableSet {z : Z | k z = n} := hk (measurableSet_singleton n)
    set ln := ((μ.map S).restrict {z | k z = n}).map q with hln
    have hac : ln ≪ l := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map hq
    set d := ln.rnDeriv l with hd
    have hden : l.withDensity d = ln := Measure.withDensity_rnDeriv_eq ln l hac
    have md : Measurable d := Measure.measurable_rnDeriv _ _
    have mA : MeasurableSet {f | d f ≠ 0} := (md (measurableSet_singleton 0)).compl
    have mC : MeasurableSet {w : X × Z | (w.1, σ n w.2) ∈ C ∧ d w.2 ≠ 0} := ((measurable_fst.prodMk ((hσ n).comp measurable_snd)) hC).inter (measurable_snd mA)
    -- the null set of the product
    have h2 : ((μ.map ρ).prod l) {w : X × Z | (w.1, σ n w.2) ∈ C ∧ d w.2 ≠ 0} = 0 := by
      refine (Measure.measure_prod_null mC).2 ?_
      filter_upwards [h1] with y hy
      have mD : MeasurableSet {f : Z | (y, σ n f) ∈ C} := (measurable_prodMk_left.comp (hσ n)) hC
      have h3 : ln {f : Z | (y, σ n f) ∈ C} = 0 := by
        rw [hln, Measure.map_apply hq mD, Measure.restrict_apply (hq mD)]
        refine measure_mono_null (fun z hz => ?_) hy
        have h4 : (y, σ n (q z)) ∈ C := hz.1
        have h5 : k z = n := hz.2
        rw [← h5, hs] at h4; exact h4
      rw [← hden, withDensity_apply_eq_zero md] at h3
      refine measure_mono_null (fun f hf => ?_) h3
      exact ⟨hf.2, hf.1⟩
    have h6 := h h2
    have mj : AEMeasurable (fun x => (ρ x, q (S x))) (μ.restrict (ρ ⁻¹' E)) := (hρ.prodMk (hq.comp_aemeasurable hS)).restrict
    rw [Measure.map_apply_of_aemeasurable mj mC, Measure.restrict_apply₀' nE] at h6
    -- the values with density zero
    have h7 : ln {f | d f ≠ 0}ᶜ = 0 := by
      rw [← hden, withDensity_apply_eq_zero md]
      have : {x | d x ≠ 0} ∩ {f | d f ≠ 0}ᶜ = ∅ := inter_compl_self _
      rw [this]; exact measure_empty
    rw [hln, Measure.map_apply hq mA.compl, Measure.restrict_apply (hq mA.compl), Measure.map_apply_of_aemeasurable hS ((hq mA.compl).inter mn)] at h7
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h6 h7)
    obtain ⟨⟨a1, a2⟩, a3⟩ := hx
    by_cases h8 : d (q (S x)) = 0
    · exact Or.inr ⟨fun h9 => h9 h8, a3⟩
    · refine Or.inl ⟨⟨?_, h8⟩, a2⟩
      show (ρ x, σ n (q (S x))) ∈ C
      rw [← a3, hs]; exact a1
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null key)
  exact mem_iUnion.2 ⟨k (S x), ⟨hx.1, hx.2⟩, rfl⟩

/-- `chart_law` in the other direction (ADAPTED from `Dry.chart_law`). -/
theorem chart_law_rev {b : Steps} (hb : b.valid) {c : ℂ} {r r₁ : ℝ} (hr : 0 < r) (h1 : r < r₁) (hH : ball c r₁ ⊆ H) {f : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ f (ball c r₁))
    (hi : InjOn f (ball c r₁)) (hbd : Bornology.IsBounded (f '' ball c r₁)) (ha : Harmonic (ball c r₁) a) :
    b.law.map (restrictField (win (ball c r))) ≪ ((gffLaw (win (f '' ball c r₁)) 0).map (restrictField (win (f '' ball c r)))).map (pullAdd (win (ball c r)) f a) := by
  have p0 : ∀ r, points (win (ball c r)) = ball c r := Rid.ball_pts c
  have hs : ball c r ⊆ ball c r₁ := ball_subset_ball h1.le
  have o1 : points (win (f '' ball c r₁)) = f '' ball c r₁ := (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball hd hi).interior_eq
  have o2 : points (win (f '' ball c r)) = f '' ball c r := (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (hd.mono hs) (hi.mono hs)).interior_eq
  have ca : ContinuousOn a (ball c r₁) := N25_2.continuousOn_of_harmonic ha
  have le1 : win (ball c r) ≤ win (ball c r₁) := by show points _ ⊆ points _; rw [p0, p0]; exact hs
  have le2 : win (f '' ball c r) ≤ win (f '' ball c r₁) := by show points _ ⊆ points _; rw [o1, o2]; exact image_mono hs
  have le3 : win (ball c r₁) ≤ hWin := ball_le hH
  have adm1 : ZBAdmissible (win (ball c r₁)) := LQGMetric.zbAdmissible_of_subset_H le3
  have adm2 : ZBAdmissible (win (f '' ball c r₁)) := LQGMetric.zbAdmissible_of_isBounded (by show Bornology.IsBounded (points _); rw [o1]; exact hbd)
  have hcl : closure (points (win (ball c r))) = closedBall c r := by rw [p0]; exact closure_ball c hr.ne'
  have hcp : IsCompact (closure (points (win (ball c r)))) := by rw [hcl]; exact isCompact_closedBall c r
  have hin : closure (points (win (ball c r))) ⊆ points (win (ball c r₁)) := by rw [hcl, p0]; exact closedBall_subset_ball h1
  have hne : (points (win (ball c r₁))).Nonempty := by rw [p0]; exact ⟨c, mem_ball_self (hr.trans h1)⟩
  have mR := N25_2.measurable_restrictField le2
  have mP : Measurable (pullAdd (win (ball c r)) f a : Fld (win (f '' ball c r)) → _) := N25_6Fin.measurable_pull (by rw [p0]; exact hd.mono hs) (by rw [p0]; exact hi.mono hs)
    (by rw [p0, o2]; exact mapsTo_image _ _) (by rw [p0]; exact ca.mono hs)
  have mQ : Measurable (pullAdd (win (ball c r₁)) f a : Fld (win (f '' ball c r₁)) → _) := N25_6Fin.measurable_pull (by rw [p0]; exact hd) (by rw [p0]; exact hi)
    (by rw [p0, o1]; exact mapsTo_image _ _) (by rw [p0]; exact ca)
  have e : (pullAdd (win (ball c r)) f a : Fld (win (f '' ball c r)) → _) ∘ restrictField (win (f '' ball c r)) =
      restrictField (win (ball c r)) ∘ (pullAdd (win (ball c r₁)) f a : Fld (win (f '' ball c r₁)) → _) := by
    funext T
    refine (N25_6Fin.pullAdd_restr (by rw [p0]; exact hd.mono hs) (by rw [p0]; exact hi.mono hs) (by rw [p0, o2]; exact mapsTo_image _ _) le2 (by rw [p0]; exact ca.mono hs) T).trans ?_
    exact (N21_2.restrictField_pullAdd le1 (by rw [p0]; exact hd) (by rw [p0]; exact hi) (by rw [p0, o1]; exact mapsTo_image _ _) (by rw [p0]; exact ca) T).symm
  have hl : (gffLaw (win (f '' ball c r₁)) 0).map (pullAdd (win (ball c r₁)) f a) = gffLaw (win (ball c r₁)) a := by
    have h := N9_5Fin.pull_law (m := 0) (g := a) adm2 adm1 (f := f) (by show SupercriticalConformalCovariance.IsConformalBijection f (points _) (points _); rw [p0, o1]; exact ⟨hd, hi.bijOn_image⟩) continuousOn_const (by rw [p0]; exact ca)
    rw [h]; congr 1; funext x; simp
  rw [Measure.map_map mP mR, e, ← Measure.map_map (N25_2.measurable_restrictField le1) mQ, hl]
  have q1 := (N25_2.proper_equiv_ref adm1 (m := a) (by rw [p0]; exact ha) le_rfl hcp hin hne).2
  have q2 := (N25_2.proper_equiv_ref N7_1F.hWin_adm (m := b.mean) (by rw [N7_3Fin.points_hWin]; exact (N25_6Fin.mean_spec hb).1) le3 hcp hin hne).1
  exact q2.trans q1

end IGBlueprint.Lib.N72_8Fin.Drc
