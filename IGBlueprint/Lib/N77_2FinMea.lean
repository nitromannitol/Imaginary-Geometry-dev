import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N27_1FinRdC
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 77.2: the event that the tip is visited once is measurable up to null sets

`exists_cap_read`: the capacity of a hull is a Borel function of the hull.
`exists_time_read`: for a fixed time `x` of the curve a Borel function reads the capacity of the piece up to `x`.
`null_single`: the event of the second clause is null-measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)
open scoped Real NNReal

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib

section Cap
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The capacity of a hull is Borel in the hull. -/
theorem exists_cap_read : ∃ g : NonemptyCompacts ℂ → ℝ, Measurable g ∧
    ∀ K : NonemptyCompacts ℂ, N24_3Fin.Hull (K : Set ℂ) → g K = N24_3Fin.capOf (K : Set ℂ) := by
  obtain ⟨ψ,hψ,hψe⟩ := N27_3K2.exists_chart_read
  let z : ℕ → ℂ := fun n => ((1/((n : ℝ)+2) : ℝ) : ℂ)
  have hz (n : ℕ) : z n ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz0 (n : ℕ) : z n ≠ 0 := by
    have : (0 : ℝ) < 1/((n : ℝ)+2) := by positivity
    exact Complex.ofReal_ne_zero.2 this.ne'
  have hzt : Tendsto z atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall hz0⟩
    have h1 : Tendsto (fun n : ℕ => 1/((n : ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    rwa [Complex.ofReal_zero] at h2
  refine ⟨fun K => -Real.log (limUnder atTop fun n => ‖ψ (K,z n)/z n‖),?_,fun K hK => ?_⟩
  · refine (Real.measurable_log.comp ?_).neg
    exact measurable_limUnder fun n => ((hψ.comp (measurable_id.prodMk measurable_const)).div_const _).norm
  · have hf := hK.spec
    have h1 : HasDerivAt (N21_3.recipChart (N24_3Fin.mapOf (K : Set ℂ))) (Real.exp (-N24_3Fin.capOf (K : Set ℂ)) : ℂ) 0 := by
      have h2 := ((N21_3.differentiableOn_recipChart hf hK.zero).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      rwa [show deriv (N21_3.recipChart (N24_3Fin.mapOf (K : Set ℂ))) 0 = _ from hf.2.2] at h2
    have h3 : Tendsto (fun n => ‖ψ (K,z n)/z n‖) atTop (𝓝 (Real.exp (-N24_3Fin.capOf (K : Set ℂ)))) := by
      have h4 := ((hasDerivAt_iff_tendsto_slope.1 h1).comp hzt).norm
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at h4
      refine h4.congr fun n => ?_
      rw [Function.comp_apply,slope_def_field,N21_3.recipChart_zero hf,sub_zero,sub_zero,
        hψe (K,z n) ⟨⟨hK.zero,_,hf⟩,hz n⟩]
    simp only [h3.limUnder_eq,Real.log_exp,neg_neg]

/-- The piece of a curve up to time `x` as the trace of a ray. -/
def hl (x : ℝ) (A : Curve) : PlaneRay := ⟨0,0,fun t => value (A.run (x*Real.exp (min t 0)))⟩

theorem value_cont : ∀ {y : Sph}, y ≠ pole → ContinuousAt value y := fun {y} hy => by
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe z => exact N1_1.continuousAt_value z

/-- **The capacity of the piece up to a fixed time.** -/
theorem exists_time_read {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ G : Curve → ℝ, Measurable G ∧
    ∀ (e : PlaneRay) (κ : ℝ → ℝ), e.generated → Kap e κ → ∀ s, G e.path < s ↔ x < κ s := by
  obtain ⟨g,hg,hge⟩ := exists_cap_read
  refine ⟨fun A => g (limUnder atTop fun n => N21_3.gridNC (hl x A) 0 n),?_,fun e κ hgen hκ s => ?_⟩
  · refine hg.comp (StronglyMeasurable.limUnder fun n => ((N21_3.continuous_finNC _).measurable.comp
      (measurable_pi_iff.2 fun i => N1_1.measurable_value.comp (N1_1.measurable_run _))).stronglyMeasurable).measurable
  · obtain ⟨t,ht⟩ := hκ.onto x hx
    have hmem (r : ℝ) : x*Real.exp (min r 0) ∈ Ioo (0 : ℝ) 1 := by
      have h1 : Real.exp (min r 0) ≤ 1 := Real.exp_le_one_iff.2 (min_le_right _ _)
      exact ⟨mul_pos hx.1 (Real.exp_pos _),(mul_le_of_le_one_right hx.1.le h1).trans_lt hx.2⟩
    have hfin (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : e.path.run y ≠ pole := by
      obtain ⟨r,rfl⟩ := hκ.onto y hy
      rw [hκ.run]; exact OnePoint.coe_ne_infty _
    have hrun := N17_2Window.continuous_run e.path
    have hray : N21_3.GoodRay (hl x e.path) := by
      constructor
      · refine continuous_iff_continuousAt.2 fun r => ?_
        exact ContinuousAt.comp (g := value) (f := fun r => e.path.run (x*Real.exp (min r 0))) (value_cont (hfin _ (hmem r)))
          (hrun.comp (by fun_prop)).continuousAt
      · have h1 : Tendsto (fun r : ℝ => x*Real.exp (min r 0)) atBot (𝓝 0) := by
          have h2 : Tendsto (fun r : ℝ => x*Real.exp r) atBot (𝓝 (x*0)) := Real.tendsto_exp_atBot.const_mul x
          rw [mul_zero] at h2
          exact h2.congr' (by filter_upwards [eventually_le_atBot 0] with r hr; rw [min_eq_left hr])
        have h3 := (hrun.tendsto 0).comp h1
        rw [hκ.run0] at h3
        exact (N1_1.continuousAt_value 0).tendsto.comp h3
    have htr : (hl x e.path).trace 0 = e.trace t := by
      unfold PlaneRay.trace
      congr 1
      ext w
      constructor
      · rintro ⟨r,hr,rfl⟩
        obtain ⟨q,hq⟩ := hκ.onto _ (hmem r)
        refine ⟨q,?_,?_⟩
        · refine hκ.mono.le_iff_le.1 ?_
          rw [hq,ht]; exact mul_le_of_le_one_right hx.1.le (Real.exp_le_one_iff.2 (min_le_right _ _))
        · change _ = value (e.path.run (x*Real.exp (min r 0)))
          rw [←hq,hκ.run]; rfl
      · rintro ⟨q,hq,rfl⟩
        have h1 : 0 < κ q/x := div_pos (hκ.mem q).1 hx.1
        have h2 : κ q/x ≤ 1 := (div_le_one hx.1).2 (ht ▸ hκ.mono.monotone hq)
        refine ⟨Real.log (κ q/x),Real.log_nonpos h1.le h2,?_⟩
        change value (e.path.run (x*Real.exp (min (Real.log (κ q/x)) 0))) = _
        rw [min_eq_left (Real.log_nonpos h1.le h2),Real.exp_log h1,mul_div_cancel₀ _ hx.1.ne',hκ.run]; rfl
    have hH := N24_3Fin.hull_trace (hgen t) le_rfl
    have hK : ((N21_3.hullNC (hl x e.path) 0 : NonemptyCompacts ℂ) : Set ℂ) = e.trace t := by
      rw [N21_3.coe_hullNC hray,htr,hH.comp.isClosed.closure_eq]
    have hG : g (limUnder atTop fun n => N21_3.gridNC (hl x e.path) 0 n) = t := by
      rw [(N21_3.tendsto_gridNC hray 0).limUnder_eq,hge _ (by rw [hK]; exact hH),hK,N24_3Fin.capOf_trace (hgen t) le_rfl]
    simp only [hG]
    rw [←ht]
    exact hκ.mono.lt_iff_lt.symm

end Cap

/-- A curve with a line below its next translate. -/
def Lined (A : Curve) : Prop := ∃ a : Passage, Cuts a.pos ∧ a.lifts A

theorem Lined.kap {A : Curve} (h : Lined A) : ∃ κ, Kap (coordinateRay' A) κ ∧ (coordinateRay' A).generated ∧
    (coordinateRay' A).path = A ∧ ∀ s, capTime' (coordinateRay' A) A s = κ s := by
  obtain ⟨a,h1,h2⟩ := h
  obtain ⟨e,c,he,-,-,hA⟩ := stub_of_lift h1 h2
  obtain ⟨h3,h4,h5,-⟩ := he.chosen hA
  obtain ⟨κ,hκ⟩ := exists_kap h3 h4
  exact ⟨κ,hκ,h3,h5,fun s => by have := hκ.capTime_eq s; rwa [h5] at this⟩

theorem meas_runs : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have h1 : Measurable fun p : Curve × ℝ => (p.1.rep,projIcc (0 : ℝ) 1 zero_le_one p.2) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk (continuous_projIcc.measurable.comp measurable_snd)
  have h2 : Continuous fun p : RawCurve × unitInterval => p.1 p.2 := continuous_eval
  have e : (fun p : Curve × ℝ => p.1.run p.2) = (fun p : RawCurve × unitInterval => p.1 p.2) ∘
      fun p => (p.1.rep,projIcc (0 : ℝ) 1 zero_le_one p.2) := funext fun p => N17_2Window.run_eq _ _
  rw [e]
  exact h2.measurable.comp h1

section Eq
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem meas_runeq : MeasurableSet {p : Curve × (ℝ × ℝ) | p.1.run p.2.1 = p.1.run p.2.2} :=
  measurableSet_eq_fun (meas_runs.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (meas_runs.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

end Eq

/-- **The event that the tip is visited once is null-measurable.** -/
theorem null_single {μ : Measure Curve} [IsFiniteMeasure μ] (hμ : ∀ᵐ A ∂μ, Lined A) {τ : Curve → ℝ} (hτ : Measurable τ) :
    NullMeasurableSet {A | singleTip' A (τ A)} μ := by
  choose G hG hGe using fun q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1} => exists_time_read q.2
  let R : Set (Curve × (ℝ × ℝ)) := {p | p.2.1 ∈ unitInterval ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 ∧
    (∀ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}, ((q : ℚ) : ℝ) < p.2.2 ↔ G q p.1 < τ p.1) ∧
      p.1.run p.2.1 = p.1.run p.2.2 ∧ p.2.1 ≠ p.2.2}
  have m1 : Measurable fun p : Curve × (ℝ × ℝ) => p.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun p : Curve × (ℝ × ℝ) => p.2.2 := measurable_snd.comp measurable_snd
  have hR : MeasurableSet R := by
    have he : R = (fun p : Curve × (ℝ × ℝ) => p.2.1) ⁻¹' unitInterval ∩ ((fun p : Curve × (ℝ × ℝ) => p.2.2) ⁻¹' Ioo (0 : ℝ) 1 ∩
        ((⋂ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}, {p : Curve × (ℝ × ℝ) | ((q : ℚ) : ℝ) < p.2.2 ↔ G q p.1 < τ p.1}) ∩
          ({p : Curve × (ℝ × ℝ) | p.1.run p.2.1 = p.1.run p.2.2} ∩ {p : Curve × (ℝ × ℝ) | p.2.1 = p.2.2}ᶜ))) := by
      ext p
      simp only [R,mem_inter_iff,mem_iInter,mem_preimage,mem_ofPred_eq,mem_compl_iff,ne_eq]
    rw [he]
    refine (measurableSet_Icc.preimage m1).inter ((measurableSet_Ioo.preimage m2).inter ((MeasurableSet.iInter fun q => ?_).inter
      (meas_runeq.inter (measurableSet_eq_fun m1 m2).compl)))
    exact (measurableSet_lt measurable_const m2).iff
      (measurableSet_lt ((hG q).comp measurable_fst) (hτ.comp measurable_fst))
  have hstd : N22_1Fin.StdAe μ := ⟨Curve,inferInstance,inferInstance,id,id,measurable_id,measurable_id,ae_of_all _ fun _ => rfl⟩
  refine (N27_1Fin.proj_null hstd hR).compl.congr ?_
  filter_upwards [hμ] with A hA
  obtain ⟨κ,hκ,hgen,hp,hc⟩ := hA.kap
  have hrun : A.run (κ (τ A)) = pt ((coordinateRay' A).η (τ A)) := by have := hκ.run (τ A); rwa [hp] at this
  have hq (q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}) : G q A < τ A ↔ ((q : ℚ) : ℝ) < κ (τ A) := by
    have := hGe q _ κ hgen hκ (τ A); rwa [hp] at this
  have hm := hκ.mem (τ A)
  have hsing : singleTip' A (τ A) ↔ ∀ y ∈ unitInterval, A.run y = A.run (κ (τ A)) → y = κ (τ A) := by
    change A.times (pt ((coordinateRay' A).η (τ A))) = {capTime' (coordinateRay' A) A (τ A)} ↔ _
    rw [hc,←hrun]
    constructor
    · intro h y hy he
      have : y ∈ A.times (A.run (κ (τ A))) := ⟨hy,he⟩
      rw [h] at this; exact this
    · intro h
      exact Subset.antisymm (fun y hy => h y hy.1 hy.2) (singleton_subset_iff.2 ⟨⟨hm.1.le,hm.2.le⟩,rfl⟩)
  refine propext ((?_ : (¬ ∃ y, (A,y) ∈ R) ↔ _).trans hsing.symm)
  constructor
  · intro h y hy he
    by_contra hne
    exact h ⟨(y,κ (τ A)),hy,hm,fun q => (hq q).symm,he,hne⟩
  · rintro h ⟨⟨y,y'⟩,hy,hy',hqy,he,hne⟩
    have h1 : y' = κ (τ A) := by
      rcases lt_trichotomy y' (κ (τ A)) with h2 | h2 | h2
      · obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn h2
        have h3 : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hy'.1.trans hq1,hq2.trans hm.2⟩
        exact absurd ((hqy ⟨q,h3⟩).2 ((hq ⟨q,h3⟩).2 hq2)) (not_lt.2 hq1.le)
      · exact h2
      · obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn h2
        have h3 : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.trans hq1,hq2.trans hy'.2⟩
        exact absurd ((hq ⟨q,h3⟩).1 ((hqy ⟨q,h3⟩).1 hq2)) (not_lt.2 hq1.le)
    have he : A.run y = A.run y' := he
    rw [h1] at he
    exact hne ((h y hy he).trans h1.symm)

end IGBlueprint.Lib.N77_2Fin
