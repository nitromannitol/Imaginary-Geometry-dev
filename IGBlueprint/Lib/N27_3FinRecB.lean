import IGBlueprint.Lib.N27_3FinInH
import IGBlueprint.Lib.N27_3FinRec
import IGBlueprint.Lib.N27_3FinOwn

/-!
# Node 27.3: measurability of the past, the reading and the code of a ray

`exists_joint'`: the joint reading function on almost standard spaces. `hol`: the hole of a stopped ray.
`meas_cod`, `meas_seen`: codes of rays and of curves are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm onGood onGood_eq measurable_onGood hits)
open IGBlueprint.Lib.N21_2Fin (GivenL)

section Joint

variable {Ω Y Z C : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] {J : Measure Ω}
  [IsProbabilityMeasure J] {y : Ω → Y} {R : Ω → Z} {E : Ω → C} {K : Y → Measure Ω}

/-- **One reading function for all fibres**, on almost standard spaces. -/
theorem exists_joint' (hJ : StdAe J) (hy : AEMeasurable y J) (hR : AEMeasurable R J) (hE : AEMeasurable E J)
    (hK : Given J y id K) {A : Y → Prop}
    (h : ∀ᵐ x ∂J.map y, A x → ∃ g : Z → C, Measurable g ∧ ∀ᵐ ω ∂K x, E ω = g (R ω)) :
    ∃ g : Y × Z → C, Measurable g ∧ ∀ᵐ ω ∂J, A (y ω) → E ω = g (y ω, R ω) := by
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure J
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := hJ
  have hSne : Nonempty S := ⟨c hne.some⟩
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hK
  have hP : IsProbabilityMeasure (J.map c) := 
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  set y₁ := hy.mk y
  set R₁ := hR.mk R
  set E₁ := hE.mk E
  have m1 : Measurable (y₁ ∘ d) := hy.measurable_mk.comp hd
  have m2 : Measurable (R₁ ∘ d) := hR.measurable_mk.comp hd
  have m3 : Measurable (E₁ ∘ d) := hE.measurable_mk.comp hd
  have e1 : ∀ᵐ ω ∂J, y₁ (d (c ω)) = y ω := by
    filter_upwards [hdc, hy.ae_eq_mk] with ω h1 h2
    rw [h1]; exact h2.symm
  have hmy : (J.map c).map (y₁ ∘ d) = J.map y := by
    rw [Measure.map_map m1 hc]; exact Measure.map_congr e1
  have hkm : IsMarkovKernel (κ.map c) := Kernel.IsMarkovKernel.map _ hc
  have hG : GivenL (J.map c) (y₁ ∘ d) id (κ.map c) := by
    refine N21_2Fin.givenL_of_map_eq m1.aemeasurable aemeasurable_id ?_
    rw [hmy, Measure.map_map (m1.prodMk measurable_id) hc]
    have h1 : J.map ((fun ω => ((y₁ ∘ d) ω, id ω)) ∘ c) = (J.map fun ω => (y ω, id ω)).map (Prod.map id c) := by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hc).aemeasurable
        (hy.prodMk aemeasurable_id)]
      refine Measure.map_congr ?_
      filter_upwards [e1] with ω h1
      exact Prod.ext h1 rfl
    rw [h1, hlaw, Measure.compProd_map hc]
  obtain ⟨g, hg, hgE⟩ := exists_joint (A := A) m1 m2 m3 hG.given (by
    rw [hmy]
    have h2 : ∀ᵐ x ∂J.map y, ∀ᵐ ω ∂κ x, E₁ (d (c ω)) = E ω ∧ R₁ (d (c ω)) = R ω := by
      have h3 : ∀ᵐ ω ∂J, E₁ (d (c ω)) = E ω ∧ R₁ (d (c ω)) = R ω := by
        filter_upwards [hdc, hE.ae_eq_mk, hR.ae_eq_mk] with ω a1 a2 a3
        rw [a1]; exact ⟨a2.symm, a3.symm⟩
      set N := toMeasurable J {ω | ¬ (E₁ (d (c ω)) = E ω ∧ R₁ (d (c ω)) = R ω)}
      have hN : J N = 0 := by rw [measure_toMeasurable]; exact h3
      have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
      have h4 := hK.2.2.2.2 univ N MeasurableSet.univ hNm
      have h5 : J {ω | y ω ∈ univ ∧ id ω ∈ N} = 0 := measure_mono_null (fun ω h => h.2) hN
      rw [h5, preimage_univ, Measure.restrict_univ] at h4
      have h6 : ∫⁻ x, κ x N ∂J.map y = 0 := by
        rw [lintegral_map' (κ.measurable_coe hNm).aemeasurable hy, h4]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_of_ae_map hy hκK] with ω h; rw [h]
      filter_upwards [(lintegral_eq_zero_iff (κ.measurable_coe hNm)).1 h6] with x hx
      exact measure_mono_null (subset_toMeasurable _ _) hx
    filter_upwards [h, hκK, h2] with x a1 a2 a3 hA
    obtain ⟨g, hg, hgE⟩ := a1 hA
    refine ⟨g, hg, ?_⟩
    rw [Kernel.map_apply _ hc]
    refine (ae_map_iff hc.aemeasurable (measurableSet_eq_fun m3 (hg.comp m2))).2 ?_
    rw [← a2] at hgE
    filter_upwards [hgE, a3] with ω b1 b2
    show E₁ (d (c ω)) = g (R₁ (d (c ω)))
    rw [b2.1, b2.2]; exact b1)
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_of_ae_map hc.aemeasurable hgE, hdc, hE.ae_eq_mk, hR.ae_eq_mk, e1] with ω a1 a2 a3 a4 a5 hA
  have h4 := a1 (by rw [show (y₁ ∘ d) (c ω) = y ω from a5]; exact hA)
  have h5 : (E₁ ∘ d) (c ω) = E ω := by show E₁ (d (c ω)) = _; rw [a2]; exact a3.symm
  have h6 : (R₁ ∘ d) (c ω) = R ω := by show R₁ (d (c ω)) = _; rw [a2]; exact a4.symm
  rw [h5, h6, show (y₁ ∘ d) (c ω) = y ω from a5] at h4
  exact h4

end Joint

/-! ### The hole -/

/-- The hole of a ray which stands still at the end. -/
def hol (e : PlaneRay) : Set ℂ := open Classical in if e ∈ Good then insert 0 (range e.η) else ∅

theorem meas_hol {C : Set ℂ} (hC : IsCompact C) : MeasurableSet {e | Disjoint C (hol e)} := by
  have e1 : {e | Disjoint C (hol e)} = Goodᶜ ∪ (Good ∩ ({_e | (0 : ℂ) ∉ C} \ N24_3Fin.leftSet ⟨Cᶜ, hC.isClosed.isOpen_compl⟩)) := by
    ext e
    by_cases he : e ∈ Good
    · have e2 : hol e = insert 0 (range e.η) := ite_eq_left he
      show Disjoint C (hol e) ↔ _
      rw [e2, disjoint_insert_right, disjoint_left]
      simp only [mem_union, mem_compl_iff, he, not_true, false_or, mem_inter_iff,
        true_and, Set.mem_sdiff, N24_3Fin.leftSet, mem_ofPred_eq, not_exists]
      refine and_congr_right fun _ => ⟨fun h u hu => h (not_not.1 hu) ⟨u, rfl⟩, fun h z hz ⟨u, hu⟩ => ?_⟩
      exact h u (by show e.η u ∉ Cᶜ; rw [hu]; exact not_not.2 hz)
    · simp [hol, he]
  rw [e1]
  exact N22_1Fin.measurableSet_good.compl.union
    (N22_1Fin.measurableSet_good.inter ((MeasurableSet.const _).diff (N24_3Fin.leftSet_meas _)))

theorem hol_absolute {e : PlaneRay} (he : e ∈ Good) (t : ℝ) : hol (e.absolute t) = e.trace t := by
  rw [hol, ite_eq_left (N22_1Fin.good_absolute he t)]
  show insert 0 _ = insert 0 _
  congr 1
  ext z
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨min t u, mem_Iic.2 (min_le_left _ _), rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, by show e.η (min t u) = _; rw [min_eq_right hu]⟩

/-! ### The codes -/

theorem meas_cod {τ : PlaneRay → ℝ} (hτ : Measurable τ) {D : Set ℂ} (hD : IsOpen D) :
    Measurable (onGood fun e => cod e.η (τ e) D) := by
  have hrat : ∀ e ∈ Good, ∀ b, cod e.η (τ e) D b ↔ ∃ q r : ℚ, τ e ≤ q ∧ (r : ℝ) < τ e ∧ e.η q ∈ rb b ∧
      e ∉ hits Dᶜ r q := fun e he b => by
    have hc : Continuous e.η := he.2.1
    constructor
    · rintro ⟨t, ht, htb, hts⟩
      have h1 : ∀ᶠ q in 𝓝 t, e.η q ∈ rb b ∧ e.η q ∈ D :=
        (hc.continuousAt.eventually_mem (isOpen_ball.mem_nhds htb)).and
          (hc.continuousAt.eventually_mem (hD.mem_nhds (hts t ⟨ht, le_rfl⟩)))
      obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
      have h3 : ∀ᶠ r in 𝓝 (τ e), e.η r ∈ D := hc.continuousAt.eventually_mem (hD.mem_nhds (hts _ ⟨le_rfl, ht⟩))
      obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show τ e - δ < τ e by linarith)
      have hd : ∀ u : ℝ, t ≤ u → u ≤ q → dist u t < ε := fun u h5 h6 => by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      refine ⟨q, r, by linarith, hr2, (h2 (hd q hq1.le le_rfl)).1, ?_⟩
      rintro ⟨u, hu, hu2⟩
      refine hu2 ?_
      rcases lt_or_ge u (τ e) with h5 | h5
      · exact h4 (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hu.1])
      · rcases le_or_gt u t with h6 | h6
        · exact hts u ⟨h5, h6⟩
        · exact (h2 (hd u h6.le hu.2)).2
    · rintro ⟨q, r, h1, h2, h3, h4⟩
      exact ⟨q, h1, h3, fun s hs => not_not.1 fun h => h4 ⟨s, ⟨h2.le.trans hs.1, hs.2⟩, h⟩⟩
  refine measurable_pi_iff.2 fun b => measurable_to_prop ?_
  have e1 : (fun e => onGood (fun e => cod e.η (τ e) D) e b) ⁻¹' {True} =
      (Good ∩ ⋃ q : ℚ, ⋃ r : ℚ, {e | τ e ≤ q} ∩ {e | (r : ℝ) < τ e} ∩ {e | e.η q ∈ rb b} ∩ (Good ∩ hits Dᶜ r q)ᶜ) ∪
      (Goodᶜ ∩ {_e | (default : Cd) b}) := by
    ext e
    rw [mem_preimage, mem_singleton_iff, eq_iff_iff, iff_true]
    by_cases he : e ∈ Good
    · rw [onGood_eq he, hrat e he b]
      simp only [mem_union, mem_inter_iff, he, true_and, mem_iUnion, mem_compl_iff, not_true, false_and, or_false,
        mem_ofPred_eq, and_assoc]
    · simp only [mem_union, mem_inter_iff, he, false_and, false_or, mem_compl_iff, not_false_eq_true, true_and,
        mem_ofPred_eq]
      rw [onGood, ite_eq_right he]
  rw [e1]
  refine (N22_1Fin.measurableSet_good.inter (.iUnion fun q => .iUnion fun r => ?_)).union
    (N22_1Fin.measurableSet_good.compl.inter (MeasurableSet.const _))
  exact (((measurableSet_le hτ measurable_const).inter (measurableSet_lt measurable_const hτ)).inter
    (N22_1Fin.measurable_rayη q (isOpen_ball.measurableSet))).inter
      (N22_1Fin.measurableSet_good_hits hD.isClosed_compl _ _).compl

attribute [-instance] curveTopology
attribute [local instance] sphMetric sph_secondCountable

/-- Curves which meet `B` before they leave `D`. -/
theorem meas_seen {B D : Set Sph} (hB : IsOpen B) (hD : IsOpen D) :
    MeasurableSet {c : Curve | ∃ t, c.rep t ∈ B ∧ ∀ s ≤ t, c.rep s ∈ D} := by
  let _ : MeasurableSpace RawCurve := borel _
  have : BorelSpace RawCurve := ⟨rfl⟩
  have hm : Measurable Curve.ofRaw := continuous_ofRaw.measurable
  refine (hm.measurableSet_preimage_iff_of_surjective ofRaw_surjective).1 ?_
  have e1 : Curve.ofRaw ⁻¹' {c : Curve | ∃ t, c.rep t ∈ B ∧ ∀ s ≤ t, c.rep s ∈ D} =
      ⋃ t : unitInterval, {p : RawCurve | p t ∈ B} ∩ {p | MapsTo p (Iic t) D} := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    have h0 := N17_2Chart.ofRaw_rep (Curve.ofRaw p)
    constructor
    · rintro ⟨t, h1, h2⟩
      obtain ⟨t', h3, h4⟩ := raw_code h0 hB hD h1 h2
      exact ⟨t', h3, fun s hs => h4 s hs⟩
    · rintro ⟨t, h1, h2⟩
      exact raw_code h0.symm hB hD h1 fun s hs => h2 hs
  rw [e1]
  refine (isOpen_iUnion fun t => ?_).measurableSet
  exact (hB.preimage (ContinuousEvalConst.continuous_eval_const t)).inter
    (ContinuousMap.isOpen_setOfPred_mapsTo isClosed_Iic.isCompact hD)

end IGBlueprint.Lib.N27_3Fin
