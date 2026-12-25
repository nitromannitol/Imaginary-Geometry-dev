import IGBlueprint.Lib.PrintedP16U1Final
import IGBlueprint.Lib.PrintedP16U1Cur5

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

/-! # The separator leaves the tip, and the mark is read from the curve -/

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin
  IGBlueprint.Lib.N21_3Fin

variable {p : Seed} {J : Measure (PlanePair p)}

/-- A function which is almost surely a Borel function of an observation is measurable for the
completed σ-algebra of that observation. -/
theorem measurable_readSigma_of_factor {Ω H Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Y] (P : Measure Ω) (F : Ω → H) {f : Ω → Y} (hf : Measurable f) {g : H → Y}
    (hg : Measurable g) (h : ∀ᵐ x ∂P, f x = g (F x)) : Measurable[readSigma P F] f := by
  intro T hT
  refine MeasurableSpace.measurableSet_generateFrom
    ⟨hf hT, F ⁻¹' (g ⁻¹' T), ⟨_, hg hT, rfl⟩, h.mono fun x hx => ?_⟩
  change f x ∈ T ↔ g (F x) ∈ T
  rw [hx]

theorem readSigma_le_of_factor {Ω H H' : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace H'] (P : Measure Ω) (F : Ω → H) (F' : Ω → H') {g : H' → H}
    (hg : Measurable g) (h : ∀ᵐ x ∂P, F x = g (F' x)) : readSigma P F ≤ readSigma P F' := by
  refine MeasurableSpace.generateFrom_le fun A hA => ?_
  obtain ⟨hA, B, ⟨C, hC, rfl⟩, hAB⟩ := hA
  refine MeasurableSpace.measurableSet_generateFrom
    ⟨hA, F' ⁻¹' (g ⁻¹' C), ⟨_, hg hC, rfl⟩, ?_⟩
  filter_upwards [hAB, h] with x h1 h2
  refine h1.trans ?_
  change F x ∈ C ↔ g (F' x) ∈ C
  rw [h2]

/-- The earlier stopped curves and the driver phase are read from the stopped curve. -/
theorem curve_reads (hr : 0 < p.r) [IsProbabilityMeasure J] (hadm : ∀ᵐ x ∂J, x.1.admissible)
    {s t : ℝ} (hst : s ≤ t) :
    (∃ g : Curve → Curve, Measurable g ∧ ∀ᵐ x ∂J, x.1.prefixTo s = g (x.1.prefixTo t)) ∧
    ∃ g : Curve → ℂ, Measurable g ∧ ∀ᵐ x ∂J, cis (x.1.U s) = g (x.1.prefixTo s) := by
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun _ h => good_of_admissible h
  have hstd : StdAe J := stdAe_plane hr hgood
  have hstarts : ∀ᵐ x ∂J, x.1 ∈ Starts := by
    filter_upwards [hadm, hgood] with x h1 h2
    exact starts_of h2 (h1.2 0).1.1
  have hpre : ∀ u : ℝ, AEMeasurable (fun x : PlanePair p => x.1.prefixTo u) J := fun u => by
    refine ⟨fun x => prefCurve (fun _ => u) x.1,
      (measurable_prefCurve measurable_const).comp measurable_fst, ?_⟩
    filter_upwards [hstarts] with x h1
    rw [prefCurve_eq _ h1]
  set E : Set (PlanePair p) := {x | x.1 ∈ Good ∧ x.1.generated ∧ goodRay x.1}
  have hE : ∀ᵐ x ∂J, x ∈ E := by
    filter_upwards [hadm, hgood] with x h1 h2
    exact ⟨h2, fun T => (h1.2 T).1, goodRay_of_admissible h1⟩
  have : Nonempty Curve := ⟨default⟩
  have hη : ∀ x ∈ E, ∀ y ∈ E, ∀ u : ℝ, x.1.prefixTo u = y.1.prefixTo u →
      EqOn x.1.η y.1.η (Iic u) := fun x hx y hy u hxy v hv =>
    (match_time (hx.2.1 _) (hy.2.1 _) hxy hv).2
  constructor
  · obtain ⟨g, hg, hge⟩ := inj_factor (P := J) hstd (hpre t) (hpre s) (c := id) (d := id)
      measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE fun x hx y hy hxy =>
        (prefix_congr (hx.2.1 s) fun v hv =>
          hη x hx y hy t hxy (show v ≤ t from le_trans hv hst)).symm
    exact ⟨g, hg, hge⟩
  · have hm : Measurable fun x : PlanePair p => cis (rU s x.1) :=
      continuous_cis.measurable.comp ((measurable_rU s).comp measurable_fst)
    obtain ⟨g, hg, hge⟩ := inj_factor (P := J) hstd (hpre s) hm.aemeasurable (c := id) (d := id)
      measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE fun x hx y hy hxy => by
        show cis (rU s x.1) = cis (rU s y.1)
        rw [rU_eq hx.2.2, rU_eq hy.2.2]
        exact cis_U_le (hx.2.1 s) (hy.2.1 s) (hη x hx y hy s hxy) hx.1.1 hy.1.1 le_rfl
    refine ⟨g, hg, ?_⟩
    filter_upwards [hge, hE] with x h1 hx
    rw [← rU_eq hx.2.2 s]
    exact h1

/-- A coupling with the Markov property at times of the curve has it for the curve
filtration. -/
theorem curveMarkov_of (hp : p.good) (hρ : p.ρ ≠ 0) (hJ : CurvePrescription p J) :
    N21_3U.CurveMarkov p J := by
  have := hJ.1
  have hr := N21_2.seed_r_pos hp
  have hadm := hJ.2.2.1
  refine ⟨hJ.1, hJ.2.1, hadm, fun t => ?_, fun s t hst => ?_⟩
  · obtain ⟨M, hM, hG⟩ := hJ.2.2.2 (fun _ => t) aemeasurable_const fun s => by
      by_cases h : t ≤ s
      · exact ⟨univ, @MeasurableSet.univ PlaneRay (observed fun e : PlaneRay => e.prefixTo s),
          .of_forall fun e => by simp [h]⟩
      · exact ⟨∅, @MeasurableSet.empty PlaneRay (observed fun e : PlaneRay => e.prefixTo s),
          .of_forall fun e => by simp [h]⟩
    have e : N21_3U.curFilt p J t = readSigma J fun x : PlanePair p => x.1.prefixTo t := by
      refine le_antisymm (iSup_le fun u => ?_) (N21_3U.read_le_curFilt le_rfl)
      obtain ⟨⟨g, hg, hge⟩, -⟩ := curve_reads hr hadm u.2
      exact readSigma_le_of_factor J _ _ hg hge
    refine ⟨M, hM, ?_⟩
    rw [e]
    exact hG
  · obtain ⟨-, gU, hgU, hU⟩ := curve_reads hr hadm (le_refl s)
    obtain ⟨gX, hgX, hX⟩ := cisX_read hp hρ hJ s
    have hm : Measurable fun x : PlanePair p => (cis (rU s x.1), cis (rX s x.1)) :=
      (continuous_cis.measurable.comp ((measurable_rU s).comp measurable_fst)).prodMk
        (continuous_cis.measurable.comp ((measurable_rX s).comp measurable_fst))
    refine (measurable_readSigma_of_factor J (fun x : PlanePair p => x.1.prefixTo s) hm
      (hgU.prodMk hgX) ?_).mono (N21_3U.read_le_curFilt hst) le_rfl
    filter_upwards [hU, hX, hadm] with x h1 h2 h3
    have hx := goodRay_of_admissible h3
    show (cis (rU s x.1), cis (rX s x.1)) = (gU (x.1.prefixTo s), gX (x.1.prefixTo s))
    rw [rU_eq hx, rX_eq hx, h1, h2]

/-- At every time the separator has been away from the tip before. -/
theorem offTip : OffTip := fun p hp hρ J hJ t => by
  have := hJ.1
  have hk : kap p ≠ 0 := by
    have h1 := Real.sqrt_pos.2 hp.1
    unfold kap cco uco
    exact mul_ne_zero (mul_ne_zero four_ne_zero (div_ne_zero one_ne_zero h1.ne'))
      (div_ne_zero hρ (mul_ne_zero two_ne_zero h1.ne'))
  have h := N21_3U.ae_inv_hs hp hk (curveMarkov_of hp hρ hJ) (t - 1) 1
  have e : t - 1 + ((1 : ℝ≥0) : ℝ) = t := by simp
  rw [e] at h
  filter_upwards [h, hJ.2.2.1] with x hx hadm
  have hne : (volume.restrict (Ioc (t - 1) t)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    simp
  have : (ae (volume.restrict (Ioc (t - 1) t))).NeBot := ae_neBot.2 hne
  obtain ⟨v, hv, hmem⟩ := (hx.1.and (ae_restrict_mem measurableSet_Ioc)).exists
  refine ⟨v, hmem.2, fun hc => ?_⟩
  have hg := goodRay_of_admissible hadm
  rw [hs, rX_eq hg] at hv
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hc
  have h2 : x.1.X v = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h3 : x.1.X v / 2 = n * π := by rw [h2]; ring
  rw [h3, Real.sin_int_mul_pi] at hv
  exact lt_irrefl 0 hv

/-- **Uniqueness of the curve.** -/
theorem curveUnique : CurveUnique := curveUnique_of_offTip offTip

end IGBlueprint.PrintedIV
