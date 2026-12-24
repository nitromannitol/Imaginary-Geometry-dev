import IGBlueprint.Lib.N78_KmvCrs

/-!
# Node 78.1: `GaussStep` from the thin trace, the measurability of `flowMean` and the convergence of the means

In a coupling let `Z` be the stopped path and `G` the past up to the visit. `cond_green`: given `G` the field is Gaussian about its
conditional mean with the Dirichlet variance of the complement of `Z` (`N4_5L.condExp_limit`, `N4_5Q.traceCov`). `cond_far`: for
tests off `Z` the conditional mean given `G` is the mean under the law given `Z` (`cond_ball` on small cells). By `cross_core` this
is true for every test, so the conditional law given `G` is a function of `Z` (`gauss_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 InteractingSLE.WangWu IGBlueprint.Lib.N78_Kmi IGBlueprint.Lib.N78_Kmn
open IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N18_1Fin (MeanConv)

section Coupling

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **Given the past up to the visit the field is Gaussian** with the variance of the complement of the stopped path. -/
theorem cond_green (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h) (hfa : ∀ᵐ ω ∂P, Facts w (X ω))
    (r : RecordedDrive w X) {S : Set Sph} (hS : IsClosed S) {R τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n)) (hRm : Monotone R) (hτm : ∀ n, τ n ≤ τ (n + 1)) (hle : τ ≤ R)
    (hRl : ∀ n, ∀ᵐ ω ∂P, R n ω < (X ω).life) (hRt : ∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life))
    (hfree : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → pt ((X ω).η t) ∉ S) → ∀ n, τ n ω = R n ω)
    (hvis : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : ℝ≥0∞) < (X ω).life → (∀ t < T, pt ((X ω).η t) ∉ S) → pt ((X ω).η T) ∈ S →
      ∀ᶠ n in atTop, τ n ω = T) (hh : Measurable h) (Φ : HTest) :
    P[fun ω => cis (h ω Φ) | ⨆ n, (hτ n).measurableSpace] =ᵐ[P]
      fun ω => charGaussian ((P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace]) ω)
        (greenCov (offTr ((X ω).path.through S)) Φ Φ) := by
  have : IsProbabilityMeasure P := hC.1
  have hτl : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life := fun n => (hRl n).mono fun ω hω => (hle n ω).trans_lt hω
  choose M hM hc using fun n => N4_5T.master_green hC hk hw.1 r (hτ n) (hτl n)
  refine condExp_limit (stopFilt hτ hτm) (X := fun ω => h ω Φ) ((LQGMetric.measurable_distOn_apply Φ).comp hh)
    (m := fun n ω => M n ω Φ) (v := fun n ω => greenCov (offAt (X ω) (τ n ω)) Φ Φ) (fun n => ?_) ?_
  · have e : (fun ω => cis (h ω Φ)) = fun ω => Complex.exp (Complex.I * (h ω Φ : ℂ)) := funext fun ω => by
      rw [cis, mul_comm]
    rw [e]
    exact hc n Φ
  · filter_upwards [tendsto_ae_condExp (μ := P) (ℱ := stopFilt hτ hτm) (fun ω => h ω Φ),
      ae_all_iff.2 fun n => N4_5T.condExp_master hC (hτ n) (hτl n) (hM n) (hc n) Φ, hfa, ae_all_iff.2 hRl, hRt, hfree, hvis]
      with ω a b hF hRl hRt hfree hvis
    refine ⟨a.congr b, ?_⟩
    rcases visit_cases' hF hS with ⟨T, hT, hb, hTS, he⟩ | ⟨hb, he⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hvis T hT hb hTS] with n hn
      rw [hn, he, trace_stop hF hT]
    · rw [he]
      refine (N4_5Q.traceCov (X ω) hF.gen (fun n => R n ω) (fun m n hmn => hRm hmn ω) hRl hRt Φ).congr fun n => ?_
      rw [hfree hb n]

theorem cell_compact (n : ℕ) (j : ℤ × ℤ) : IsCompact (pouCell n j) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_pouCell n j) (Metric.isBounded_iff.2 ⟨4 / 2 ^ n, fun x hx y hy => ?_⟩)
  exact cell_dist hx hy

theorem cell_convex (n : ℕ) (j : ℤ × ℤ) : Convex ℝ (pouCell n j) := by
  have e : pouCell n j = (Complex.reLm ⁻¹' {x : ℝ | |x * 2 ^ n - j.1| ≤ 1}) ∩ (Complex.imLm ⁻¹' {x : ℝ | |x * 2 ^ n - j.2| ≤ 1}) := rfl
  have hc : ∀ m : ℤ, Convex ℝ {x : ℝ | |x * 2 ^ n - m| ≤ 1} := fun m => by
    have h1 : {x : ℝ | |x * 2 ^ n - m| ≤ 1} = Icc (((m : ℝ) - 1) / 2 ^ n) (((m : ℝ) + 1) / 2 ^ n) := by
      ext x
      have h2 : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
      rw [mem_ofPred_eq, abs_le, mem_Icc, div_le_iff₀ h2, le_div_iff₀ h2]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [h1]
    exact convex_Icc _ _
  rw [e]
  exact ((hc _).linear_preimage _).inter ((hc _).linear_preimage _)

/-- **Tests off the stopped path**: the conditional mean given the past up to the visit is the mean under the law given the path. -/
theorem cond_far (hk : 0 < k) (hw : w.ready) {G : MeasurableSpace Ω} {Z : Ω → Curve}
    {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ]
    (hlaw : μ.map Prod.fst = @Measure.map _ _ mΩ _ Z P) (hZ : @AEMeasurable _ _ _ mΩ Z P)
    (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (hi : ∀ ψ : HTest, @Integrable _ _ _ _ mΩ (fun ω => h ω ψ) P)
    (hball : ∀ (Φ : HTest) (K : Set ℂ), IsCompact K → IsPreconnected K → K ⊆ points hWin → K.Nonempty → tsupport Φ ⊆ K →
      ∀ᵐ ω ∂P, K ⊆ (offTr (Z ω) : Set ℂ) → (P[fun ω => h ω Φ | G]) ω = ∫ z, flowMean k w (Z ω) z * Φ z)
    (hoff : ∀ φ : HTest, ∀ᵐ c ∂μ.map Prod.fst, tsupport φ ⊆ (offTr c : Set ℂ) → testMean μ φ c = ∫ z, flowMean k w c z * φ z)
    (ψ : HTest) : ∀ᵐ ω ∂P, tsupport ψ ⊆ (offTr (Z ω) : Set ℂ) → (P[fun ω => h ω ψ | G]) ω = testMean μ ψ (Z ω) := by
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hR, hR0⟩ : ∃ R, tsupport ψ ⊆ closedBall 0 R ∧ 0 ≤ R :=
    ⟨|R₀|, hR₀.trans (closedBall_subset_closedBall (le_abs_self _)), abs_nonneg _⟩
  have hdec : ∀ n, ∑ j ∈ pouIdx (scaleIdx R n), pouTest ψ n j = ψ := fun n => sum_pouTest hR (le_scaleIdx R n)
  have h1 : ∀ n, ∀ᵐ ω ∂P, (P[fun ω => h ω ψ | G]) ω = ∑ j ∈ pouIdx (scaleIdx R n), (P[fun ω => h ω (pouTest ψ n j) | G]) ω := fun n => by
    have a := condExp_finsetSum (μ := P) (s := pouIdx (scaleIdx R n)) (f := fun j ω => h ω (pouTest ψ n j)) (fun j _ => hi _) G
    have e : (∑ j ∈ pouIdx (scaleIdx R n), fun ω => h ω (pouTest ψ n j)) = fun ω => h ω ψ := by
      funext ω
      rw [Finset.sum_apply, ← map_sum, hdec]
    rw [e] at a
    filter_upwards [a] with ω b
    rw [b, Finset.sum_apply]
  have h2 : ∀ n, ∀ᵐ ω ∂P, testMean μ ψ (Z ω) = ∑ j ∈ pouIdx (scaleIdx R n), testMean μ (pouTest ψ n j) (Z ω) := fun n => by
    have a := piece_sum k hk w hw.1 μ hμ ψ hR hR0 n
    rw [hlaw] at a
    exact ae_of_ae_map hZ a
  have h3 : ∀ n j, ∀ᵐ ω ∂P, ((tsupport (pouTest ψ n j)).Nonempty → pouCell n j ⊆ (offTr (Z ω) : Set ℂ)) →
      (P[fun ω => h ω (pouTest ψ n j) | G]) ω = testMean μ (pouTest ψ n j) (Z ω) := fun n j => by
    have ho := hoff (pouTest ψ n j)
    rw [hlaw] at ho
    have ho' := ae_of_ae_map hZ ho
    by_cases hne : (tsupport (pouTest ψ n j)).Nonempty
    · by_cases hH : pouCell n j ⊆ points hWin
      · have hs : tsupport (pouTest ψ n j) ⊆ pouCell n j := (tsupport_pouTest_subset ψ n j).trans inter_subset_right
        filter_upwards [hball (pouTest ψ n j) (pouCell n j) (cell_compact n j) (cell_convex n j).isPreconnected hH (hne.mono hs) hs, ho']
          with ω a b hω
        rw [a (hω hne), b (hs.trans (hω hne))]
      · exact Eventually.of_forall fun ω hω => absurd ((hω hne).trans (N4_5K.offTr_sub _)) hH
    · have h0 : pouTest ψ n j = 0 := by
        have h5 := tsupport_eq_empty_iff.1 (not_nonempty_iff_eq_empty.1 hne)
        ext z
        exact congrFun h5 z
      have h6 : (fun ω => h ω (pouTest ψ n j)) = 0 := by
        funext ω
        rw [h0, map_zero]; rfl
      rw [h6, condExp_zero]
      refine Eventually.of_forall fun ω _ => ?_
      unfold testMean
      rw [h0]
      simp
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, ae_all_iff.2 fun n => ae_all_iff.2 (h3 n)] with ω a b c hω
  obtain ⟨δ, hδ, hδK⟩ := ψ.hasCompactSupport.isCompact.exists_cthickening_subset_open (offTr (Z ω)).isOpen hω
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 4 / 2 ^ n ≤ δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    rw [one_div_pow] at hn
    calc (4 : ℝ) / 2 ^ n = 4 * (1 / 2 ^ n) := by ring
      _ ≤ _ := by linarith
  rw [a n, b n]
  refine Finset.sum_congr rfl fun j _ => c n j ?_
  rintro ⟨y, hy⟩ z hz
  obtain ⟨h5, h6⟩ := tsupport_pouTest_subset ψ n j hy
  exact hδK (mem_cthickening_of_dist_le z y δ _ h5 ((cell_dist hz h6).trans hn))

end Coupling

end IGBlueprint.Lib.N78_Kmv

namespace IGBlueprint.E3

open IGBlueprint.Lib IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N4_5K (offTr)

theorem measurable_charGaussian : Measurable fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
  unfold charGaussian
  exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp measurable_fst).const_mul _).sub
    ((Complex.measurable_ofReal.comp measurable_snd).div_const _))

/-- **`GaussStep` from its inputs.** -/
theorem gauss_of (hThin : ThinTraceStep) (hMeas : FlowMeasStmt) (hConv : ConvStep) : GaussStep := by
  intro q hq hq4 w hw S hS hfin φ
  obtain ⟨-, hoff⟩ := flowOff_of hMeas hConv q hq hq4 w hw S hS hfin
  unfold stoppedLaw at *
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw q w (coupled q w) :=
    Classical.epsilon_spec (n2_3.1 q hq w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have r : RecordedDrive w X := N2_2.recordedDrive_of_coupling hC
  have hfa := ae_facts ⟨hq, hq4.le⟩ hw hC hXm hfg
  have hF : ∀ᵐ ω ∂e.law, N7_3Fin.Facts w (X ω) := hfa.mono fun _ h => h.1
  have hrun : ∀ᵐ ω ∂e.law, IsRunOf w (X ω).path (X ω) := by
    filter_upwards [hF, hC.2.1.1.2.2.2.2] with ω a b using run_of a b
  have hMC : ∀ᵐ ω ∂e.law, N18_1Fin.MeanConv q w (X ω) := by
    by_cases hl : w.legal
    · exact hfa.mono fun ω h => meanConv h.1 (h.2 hl) hl
    · exact hConv q hq hq4 w hw hl e.law F X B h hC hXm hfg
  obtain ⟨R, τ, hR, hτ, hRm, hτm, hle, hRl, hRt, hfree, hvis, Z, hZm, hZe⟩ := stops_with hq hw hC hXm hfg r hS
  have hG : ⨆ n, (hτ n).measurableSpace ≤ e.sigma := iSup_le fun n => (hτ n).measurableSpace_le
  have hZ : Measurable Z := hZm.mono hG le_rfl
  have hthr : Measurable fun x : Curve × HField => (x.1.through S, x.2) := measurable_stop hS
  have h1 := N37_3.aemeasurable_pathPair hq hw.1
  have hpair : e.law.map (fun ω => (Z ω, h ω)) = (paired q w).map fun x => (x.1.through S, x.2) := by
    have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hhm
    rw [← hlaw] at h1
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable (hlaw ▸ h1), ← hlaw,
      AEMeasurable.map_map_of_aemeasurable (hthr.comp_aemeasurable h1) hXh.aemeasurable]
    exact Measure.map_congr (hZe.mono fun ω hω => Prod.ext hω rfl)
  have hthin : ThinTrace (((paired q w).map fun x => (x.1.through S, x.2)).map Prod.fst) := by
    have e1 : ((paired q w).map fun x => (x.1.through S, x.2)).map Prod.fst =
        ((paired q w).map Prod.fst).map fun c => c.through S := by
      rw [Measure.map_map measurable_fst hthr, Measure.map_map (N37_3.measurable_through hS) measurable_fst]; rfl
    rw [e1]
    exact thin_through _ S hS (trace_through S) (hThin q hq hq4 w hw.1 hw)
  have hsnd : ((paired q w).map fun x => (x.1.through S, x.2)).map Prod.snd = (paired q w).map Prod.snd := by
    rw [Measure.map_map measurable_snd hthr]; rfl
  set μ := (paired q w).map fun x => (x.1.through S, x.2) with hμ
  have hμP : IsProbabilityMeasure μ := by
    rw [← hpair]
    exact (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hhm).aemeasurable).2 inferInstance
  have hm : Harmonic (points hWin) (w.mean q) := (N2_2Integrand.mean_ext w q).1
  have hi : ∀ ψ : HTest, Integrable (fun ω => h ω ψ) e.law := fun ψ => by
    have h1 := integrable_test hm (hsnd.trans (N37_3.paired_snd hq hw.1)) ψ
    rw [← hpair] at h1
    exact h1.comp_measurable (hZ.prodMk hhm)
  have hfst : μ.map Prod.fst = e.law.map Z := fst_law hZ hhm hpair
  have hσG : MeasurableSpace.comap Z inferInstance ≤ ⨆ n, (hτ n).measurableSpace := hZm.comap_le
  have hσ : MeasurableSpace.comap Z inferInstance ≤ e.sigma := hσG.trans hG
  -- tests off the path, then all tests
  have hfar := cond_far (G := ⨆ n, (hτ n).measurableSpace) (Z := Z) hq hw hfst hZ.aemeasurable hsnd hi
    (fun Φ K hKc hKp hKH ⟨z₀, hz₀⟩ hΦ => by
      filter_upwards [hZe, cond_ball hq hw hC hF hrun hMC r hS hR hτ (fun n => hRm n.le_succ) (fun n => hτm n.le_succ) hle hRl hRt
        hfree hvis Φ hKc hKp hKH hz₀ hΦ] with ω a b hω
      rw [a] at hω ⊢
      exact b hω) hoff
  have hall := cross_core (Y := fun ψ => e.law[fun ω => h ω ψ | ⨆ n, (hτ n).measurableSpace])
    (A := fun ψ => e.law[fun ω => |h ω ψ| | ⨆ n, (hτ n).measurableSpace]) q hq w hw.1 hZ hhm hpair hsnd hthin hi
    (fun ψ => integrable_condExp) (fun ψ => integrable_condExp) (fun ψ => abs_cond _ (hi ψ))
    (fun ψ => condExp_condExp_of_le hσG hG) (fun s f => by
      have a := condExp_finsetSum (μ := e.law) (s := s) (f := fun j ω => h ω (f j)) (fun j _ => hi _) (⨆ n, (hτ n).measurableSpace)
      have e1 : (∑ j ∈ s, fun ω => h ω (f j)) = fun ω => h ω (∑ j ∈ s, f j) := by
        funext ω
        rw [Finset.sum_apply, ← map_sum]
      rw [e1] at a
      filter_upwards [a] with ω b
      rw [b, Finset.sum_apply]) hfar φ
  -- the conditional character
  set g : Curve → ℂ := fun c => charGaussian (testMean μ φ c) (greenCov (offTr c) φ φ) with hg
  have hgm : Measurable g := measurable_charGaussian.comp ((measurable_testMean φ).prodMk (N4_5M.measurable_cov_offTr φ φ))
  have hcG : e.law[fun ω => cis (h ω φ) | ⨆ n, (hτ n).measurableSpace] =ᵐ[e.law] fun ω => g (Z ω) := by
    filter_upwards [cond_green hq hw hC hF r hS hτ hRm (fun n => hτm n.le_succ) hle hRl hRt hfree hvis hhm φ, hall, hZe] with ω a b c
    rw [a, b, ← c]
  have hci : Integrable (fun ω => cis (h ω φ)) e.law :=
    Integrable.of_bound ((measurable_cis φ).comp hhm).aestronglyMeasurable 1 (Eventually.of_forall fun ω => N4_5L.norm_cis_le _)
  have hZc : e.law[fun ω => cis (h ω φ) | MeasurableSpace.comap Z inferInstance] =ᵐ[e.law] fun ω => g (Z ω) := by
    refine (condExp_condExp_of_le hσG hG).symm.trans ((condExp_congr_ae hcG).trans ?_)
    exact (condExp_of_stronglyMeasurable (f := fun ω => g (Z ω)) hσ (hgm.comp (comap_measurable Z)).stronglyMeasurable
      (integrable_condExp.congr hcG)).eventuallyEq
  have hker := cond_fun hZ hhm hpair (measurable_cis φ).stronglyMeasurable hci
  have hkm : Measurable fun c => ∫ u, cis (u φ) ∂μ.condKernel c :=
    ((measurable_cis φ).stronglyMeasurable.integral_kernel (κ := μ.condKernel)).measurable
  rw [hfst]
  refine (ae_map_iff hZ.aemeasurable (measurableSet_eq_fun hkm hgm)).2 ?_
  filter_upwards [hker, hZc] with ω a b
  exact a.symm.trans b

/-- **`flowMean_stopped`** from the thin trace, the measurability of `flowMean` and the convergence of the means for words which are
ready but not legal. -/
theorem flowMean_stopped_of' (hThin : ThinTraceStep) (hMeas : FlowMeasStmt) (hConv : ConvStep)
    (q : ℝ) (hq : 0 < q) (hq4 : q < 4) (w : Word) (hw : w.ready) (S : Set Sph)
    (hS : IsClosed S) : StoppedMean q w S (flowMean q w) :=
  flowMean_stopped_of hThin hMeas (flowOff_of hMeas hConv) (gauss_of hThin hMeas hConv) q hq hq4 w hw S hS

end IGBlueprint.E3
