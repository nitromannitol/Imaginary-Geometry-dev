import IGBlueprint.Capacity
import IGBlueprint.S21Entrance
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N26_3Topology
import IGBlueprint.Lib.N26_3AnnulusApprox
import IGBlueprint.Lib.N26_3ProperRecover
import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N21_2EntranceAssembly
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N21_2PlaneCovVec
import IGBlueprint.Lib.N22_1FiberUniqueRead
import IGBlueprint.Lib.N22_1ExitMeas
import IGBlueprint.Lib.N22_1Factor
import IGBlueprint.Lib.N61_1U

/-!
# Node 26.3, Stage 4: Whole-Plane Field Reconstruction (`b.U = ⊤ → Recovers P Z h`)

100% strict (ZERO `n22_1` or `n26_1` premises! Uses only published `IGBlueprint.n21_2` and
`N26_1GeometricRead.prefixTo_inj_noLift`).

Proves:
* `exhausts_top`: `Exhausts ⊤ (exhauster ⊤)` (strict via balls `ball 0 (n + 1)`).
* `recordStop_past_exitTime`: for any bounded open `W` with `0 ∈ points W`, `e ↦ e.exitTime W`
  is a `RecordStop (entrance p |>.map Prod.fst) PlaneRay.past`.
* `plane_exit_mean_estimator`: from `IsEntrance p (entrance p)` (`n21_2`) + `prefixTo_inj_noLift`
  + `N22_1.recovers_of_conull_fiber_unique`, produces a Borel estimator `m_fn : Curve → PlaneField`
  for the `PlanePrescription` quotient mean at `exitTime W`, with exact `L²` bounds for mass-zero
  tests and circular `L²` bounds for resonant tests.
* `recovers_plane`: recovers `h x (comb ⊤ c - mass (comb ⊤ c) • unitTest ⊤)` for every `c : CoordJ`
  and `cis ((2π / p.r) * h x (unitTest ⊤))` (inverted on `Ico 0 p.r` via `Complex.arg`),
  reconstructing `h : Ω → PlaneField` via `LQGMetric.pairJInv ⊤`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped NNReal ENNReal Real RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N26_3

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N26_1 N30_2AnnulusTests N61_1
  QuantumZipper LQGMetric

/-! ### Strict `Exhausts ⊤ (exhauster ⊤)` and `RecordStop` of `exitTime W` w.r.t. `PlaneRay.past` -/

theorem exists_exhausts_top : ∃ V : ℕ → Window, Exhausts ⊤ V := by
  let V : ℕ → Window := fun n => ⟨ball (0 : ℂ) ((n : ℝ) + 1), isOpen_ball⟩
  refine ⟨V, fun n => ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · show (0 : ℂ) ∈ ball (0 : ℂ) ((n : ℝ) + 1); exact mem_ball_self (by positivity)
    · show IsConnected (ball (0 : ℂ) ((n : ℝ) + 1))
      exact (convex_ball (0 : ℂ) ((n : ℝ) + 1)).isConnected (nonempty_ball.2 (by positivity))
    · show IsCompact (closure (ball (0 : ℂ) ((n : ℝ) + 1)))
      rw [closure_ball (0 : ℂ) (by positivity : ((n : ℝ) + 1) ≠ 0)]
      exact isCompact_closedBall _ _
    · exact subset_univ _
    · show IsCompact (closure (ball (0 : ℂ) ((n : ℝ) + 1)))
      rw [closure_ball (0 : ℂ) (by positivity : ((n : ℝ) + 1) ≠ 0)]
      exact isCompact_closedBall _ _
    · show closure (ball (0 : ℂ) ((n : ℝ) + 1)) ⊆ ball (0 : ℂ) (((n + 1 : ℕ) : ℝ) + 1)
      rw [closure_ball (0 : ℂ) (by positivity : ((n : ℝ) + 1) ≠ 0)]
      exact closedBall_subset_ball (by push_cast; linarith)
  · ext z
    simp only [mem_iUnion, TopologicalSpace.Opens.coe_top, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, by show z ∈ ball (0 : ℂ) ((n : ℝ) + 1); rw [mem_ball, dist_zero_right]; linarith⟩

theorem exhausts_top : Exhausts ⊤ (exhauster ⊤) :=
  Classical.epsilon_spec exists_exhausts_top

/-- On any probability measure supported on continuous generated rays, `e ↦ e.exitTime W`
is a `RecordStop` of `PlaneRay.past` for every `exitWindow W ⊤`. -/
theorem recordStop_past_exitTime {μ : Measure PlaneRay}
    (hc : ∀ᵐ e ∂μ, e ∈ planeCont ∧ e.generated) {W : Window} (hW : exitWindow W ⊤) :
    RecordStop μ PlaneRay.past (fun e => e.exitTime W) := by
  refine ⟨aemeasurable_exitTime measurable_id (hc.mono fun _ h => h.1) W, fun s => ?_⟩
  -- For continuous generated `e`, `e.exitTime W ≤ s ↔ ∀ m : ℕ, ∃ q : ℚ, (q : ℝ) ≤ s ∧ infDist (e.η q) (points W)ᶜ < 1 / (m + 1)`.
  let C : Set (ℝ → ℂ × ℝ × ℂ) :=
    ⋂ m : ℕ, ⋃ q : ℚ, ⋃ _ : (q : ℝ) ≤ s, {f | infDist (f (q : ℝ)).2.2 (points W)ᶜ < 1 / ((m : ℝ) + 1)}
  have hC_m : MeasurableSet C :=
    MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      measurableSet_lt
        ((Metric.continuous_infDist_pt (points W)ᶜ).measurable.comp
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (q : ℝ)))))
        measurable_const
  refine ⟨(fun e => e.past s) ⁻¹' C, MeasurableSpace.measurableSet_comap.2 ⟨C, hC_m, rfl⟩, ?_⟩
  have hW_ne : (points W)ᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hW.2.2.1.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨((R + 1 : ℝ) : ℂ), fun hmem => ?_⟩
    have hle := mem_closedBall.1 (hR (subset_closure hmem))
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith [norm_nonneg (0 : ℂ), (mem_closedBall.1 (hR (subset_closure hW.1))).trans_eq (by simp)] : 0 ≤ R + 1)] at hle
    linarith
  filter_upwards [hc] with e ⟨hce, hge⟩
  have hhit : (e.exitSet W).Nonempty :=
    generated_has_exit hge hW.1 (hW.2.2.1.isBounded.subset subset_closure)
  have hbdd : BddBelow (e.exitSet W) := by
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 W.isOpen 0 hW.1
    obtain ⟨u₀, hu₀⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 (hge 0).1) δ hδ)
    exact ⟨u₀, fun u hu => by
      by_contra! hlt
      exact hu (hδW (by simpa [mem_ball] using hu₀ u hlt.le))⟩
  have hClosed_ex : IsClosed (e.exitSet W) := W.isOpen.isClosed_compl.preimage hce.1.2
  have hmin_mem : e.exitTime W ∈ e.exitSet W :=
    hClosed_ex.csInf_mem hhit hbdd
  have hiff_ex : e.exitTime W ≤ s ↔ ∃ u ≤ s, e.η u ∉ points W := by
    constructor
    · intro hle; exact ⟨e.exitTime W, hle, hmin_mem⟩
    · rintro ⟨u, hus, huW⟩; exact (csInf_le hbdd huW).trans hus
  rw [hiff_ex]
  simp only [mem_preimage, C, mem_iInter, mem_iUnion, mem_setOf_eq, PlaneRay.past]
  constructor
  · rintro ⟨u, hus, huW⟩ m
    have hinf0 : infDist (e.η u) (points W)ᶜ = 0 := Metric.infDist_zero_of_mem huW
    have hcont_inf : Continuous (fun t : ℝ => infDist (e.η t) (points W)ᶜ) :=
      (Metric.continuous_infDist_pt _).comp hce.1.2
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.1 (hcont_inf.continuousAt (x := u))
      (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u - η < u by linarith)
    refine ⟨q, hq2.le.trans hus, ?_⟩
    rw [min_eq_right (hq2.le.trans hus)]
    have hdist : dist (q : ℝ) u < η := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hval := hη_ball hdist
    rw [hinf0, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hval
    exact hval
  · intro hall
    -- Obtain `u₀ ≤ s` below which `e.η u ∈ ball 0 (δ / 2)` where `ball 0 δ ⊆ points W` (so `infDist ≥ δ / 2`).
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 W.isOpen 0 hW.1
    obtain ⟨u₀, hu₀⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 (hge 0).1) (δ / 2) (half_pos hδ))
    let a : ℝ := min u₀ s
    have ha_le : a ≤ s := min_le_right _ _
    have hq_ex : ∀ m : ℕ, ∃ q : ℚ, (q : ℝ) ≤ s ∧ infDist (e.η (min s (q : ℝ))) (points W)ᶜ < 1 / ((m : ℝ) + 1) :=
      fun m => hall m
    choose qseq hq_le hq_inf using hq_ex
    -- For large `m` (`1/(m+1) < δ/2`), `a ≤ qseq m ≤ s`!
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (half_pos hδ)
    have hq_in : ∀ k : ℕ, (qseq (M₀ + k) : ℝ) ∈ Icc a s := fun k => by
      refine ⟨?_, hq_le _⟩
      by_contra! hlt
      have hle_u0 : (qseq (M₀ + k) : ℝ) ≤ u₀ := hlt.le.trans (min_le_left _ _)
      have hnorm : ‖e.η (qseq (M₀ + k))‖ < δ / 2 := by
        simpa [dist_zero_right] using hu₀ (qseq (M₀ + k)) hle_u0
      have hinf_ge : δ / 2 ≤ infDist (e.η (qseq (M₀ + k))) (points W)ᶜ := by
        rw [Metric.le_infDist hW_ne]
        intro w hw
        have hw_ge : δ ≤ ‖w‖ := by
          by_contra! hltw; exact hw (hδW (by simpa [mem_ball, dist_zero_right] using hltw))
        rw [dist_eq_norm, norm_sub_rev]
        linarith [norm_sub_norm_le w (e.η (qseq (M₀ + k)))]
      have hinf_lt := hq_inf (M₀ + k)
      rw [min_eq_right (hq_le _)] at hinf_lt
      have hdiv_le : 1 / (((M₀ + k : ℕ) : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      linarith
    obtain ⟨u, huI, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hq_in
    refine ⟨u, huI.2, ?_⟩
    have hinf_u : infDist (e.η u) (points W)ᶜ = 0 := by
      have h1 : Tendsto (fun k => infDist (e.η (qseq (M₀ + φ k))) (points W)ᶜ) atTop
          (𝓝 (infDist (e.η u) (points W)ᶜ)) :=
        ((Metric.continuous_infDist_pt _).comp hce.1.2).tendsto u |>.comp hlim
      have h2 : Tendsto (fun k => infDist (e.η (qseq (M₀ + φ k))) (points W)ᶜ) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun k => ?_)
          ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat M₀)).comp hφ.tendsto_atTop)
        have hlt := hq_inf (M₀ + φ k)
        rw [min_eq_right (hq_le _)] at hlt
        exact hlt.le
      exact tendsto_nhds_unique h1 h2
    have hmem_cl : e.η u ∈ closure (points W)ᶜ :=
      (Metric.mem_closure_iff_infDist_zero hW_ne).2 hinf_u
    rwa [W.isOpen.isClosed_compl.closure_eq] at hmem_cl

/-! ### Plane exit mean estimator from `n21_2` + `prefixTo_inj_noLift` (0 open premises!) -/

/-- For any `p.good` and `exitWindow W ⊤`, the `PlanePrescription` conditional mean at `exitTime W`
factors Borel-measurably through `e.exitPath W`, giving `L²` bounds on mass-zero tests and
circular `L²` bounds on resonant tests. -/
theorem plane_exit_mean_estimator {p : Seed} (hp : p.good) {W : Window} (hW : exitWindow W ⊤) :
    let J := entrance p
    ∃ m_fn : Curve → PlaneField, Measurable m_fn ∧
      (∀ (φ : PlaneTest) (B : ℝ), mass φ = 0 → 0 ≤ B →
        (∀ᵐ q ∂J, greenCov (q.1.outside (q.1.exitTime W)) φ φ ≤ B) →
        Integrable (fun q => (q.2.rep φ - m_fn (q.1.exitPath W) φ) ^ 2) J ∧
        ∫ q, (q.2.rep φ - m_fn (q.1.exitPath W) φ) ^ 2 ∂J ≤ B) ∧
      (∀ (φ : PlaneTest) (B : ℝ), resonant p.r φ → 0 ≤ B →
        (∀ᵐ q ∂J, greenCov (q.1.outside (q.1.exitTime W)) φ φ ≤ B) →
        Integrable (fun q => ‖q.2.character φ - cis (m_fn (q.1.exitPath W) φ)‖ ^ 2) J ∧
        ∫ q, ‖q.2.character φ - cis (m_fn (q.1.exitPath W) φ)‖ ^ 2 ∂J ≤ B) := by
  let J := entrance p
  have hEnt : IsEntrance p J := Classical.epsilon_spec (n21_2 p hp).2
  have hPP : PlanePrescription p J := hEnt.2.1
  haveI : IsProbabilityMeasure J := hPP.1
  have hr_pos : 0 < p.r := N21_2.seed_r_pos hp
  have hcan : ∀ᵐ q ∂J, q.1.canonical := hEnt.2.2.1
  -- Continuity of `q.1` `J`-a.e. from `p.rayLaw` (`hEnt.1.2.1`)!
  have hPL : PlaneLaw p.q p.ρ p.μ p.rayLaw := N21_3.rayLaw_planeLaw p hp
  have hcont_ray : ∀ᵐ e ∂p.rayLaw, e ∈ planeCont ∧ e.generated := by
    filter_upwards [hPL.2.1] with e ⟨hge, hXc, _⟩
    exact ⟨⟨N20_0.continuous_of_generated hge, hXc⟩, hge⟩
  have hcont_J : ∀ᵐ q ∂J, q.1 ∈ planeCont ∧ q.1.generated ∧ q.1.canonical := by
    have hcont_J0 : ∀ᵐ q ∂J, q.1 ∈ planeCont ∧ q.1.generated :=
      ae_of_ae_map measurable_fst.aemeasurable (hEnt.1.2.1.symm ▸ hcont_ray)
    filter_upwards [hcont_J0, hcan] with q h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  let τ : PlaneRay → ℝ := fun e => e.exitTime W
  have hτ_stop : RecordStop (J.map Prod.fst) PlaneRay.past τ :=
    recordStop_past_exitTime (hEnt.1.2.1.symm ▸ hcont_ray) hW
  obtain ⟨M, _, hM_mgg⟩ := hPP.2.2.2 τ hτ_stop
  -- Step 1: Recover `(τ q.1, q.1.noLift (τ q.1))` Borel-measurably from `q.1.exitPath W` on `J`
  -- using `N22_1.recovers_of_conull_fiber_unique` on Standard Borel `PlaneCode × PlaneField`!
  have hrep_m : Measurable (fun g : WPField p.r => g.rep) :=
    N21_2.measurable_rep_window hr_pos N21_2.mass_entrancePlaneAnchor
  have hred_m : Measurable (reduceField (U := ⊤) p.r) := fun _ h => h
  let enc : PlanePair p → PlaneCode × PlaneField := fun q => (encodePlane q.1, q.2.rep)
  let decP : PlaneCode × PlaneField → PlanePair p := fun z => (decodePlane z.1, reduceField p.r z.2)
  have henc_m : Measurable enc := (measurable_encodePlane.comp measurable_fst).prodMk (hrep_m.comp measurable_snd)
  have hdecP_m : Measurable decP := (measurable_decodePlane.comp measurable_fst).prodMk (hred_m.comp measurable_snd)
  let P_code : Measure (PlaneCode × PlaneField) := J.map enc
  haveI : IsProbabilityMeasure P_code := (Measure.isProbabilityMeasure_map_iff henc_m.aemeasurable).2 inferInstance
  have hP_dec : P_code.map decP = J := by
    rw [Measure.map_map hdecP_m henc_m]
    have hid : decP ∘ enc =ᵐ[J] id := by
      filter_upwards [hcont_J] with q hq
      exact Prod.ext (decodePlane_encode hq.1)
        (N21_2.rep_spec_window hr_pos N21_2.mass_entrancePlaneAnchor q.2).1
    rw [Measure.map_congr hid, Measure.map_id]
  let τ' : PlaneRay → ℝ := hτ_stop.1.mk τ
  have hτ'_m : Measurable τ' := hτ_stop.1.measurable_mk
  have hτ'_ae : ∀ᵐ q ∂J, τ q.1 = τ' q.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hτ_stop.1.ae_eq_mk
  let A_c : PlaneCode × PlaneField → Curve := fun z => prefixRead (τ' (decodePlane z.1), decodePlane z.1)
  let X_c : PlaneCode × PlaneField → ℝ × PlaneCode :=
    fun z => (τ' (decodePlane z.1), encodePlane ((decodePlane z.1).noLift (τ' (decodePlane z.1))))
  have hA_c : Measurable A_c :=
    measurable_prefixRead.comp
      ((hτ'_m.comp (measurable_decodePlane.comp measurable_fst)).prodMk (measurable_decodePlane.comp measurable_fst))
  have hNL_c : Measurable (fun z : PlaneCode × PlaneField =>
      (decodePlane z.1).noLift (τ' (decodePlane z.1))) :=
    measurable_noLift_cont (measurable_decodePlane.comp measurable_fst)
      (fun z => decodePlane_cont z.1) (hτ'_m.comp (measurable_decodePlane.comp measurable_fst))
  have hX_c : Measurable X_c :=
    (hτ'_m.comp (measurable_decodePlane.comp measurable_fst)).prodMk (measurable_encodePlane.comp hNL_c)
  let E_good : Set (PlaneCode × PlaneField) :=
    {z | let e := decodePlane z.1; let s := τ' e
         e ∈ planeCont ∧ e.geometricTo s ∧ e.passiveTo s}
  have hE_code : ∀ᵐ z ∂P_code, z ∈ E_good := by
    have hE_dec : ∀ᵐ q ∂P_code.map decP, q.1 ∈ planeCont ∧ q.1.geometricTo (τ' q.1) ∧ q.1.passiveTo (τ' q.1) := by
      rw [hP_dec]
      filter_upwards [hcont_J, hτ'_ae] with q hq hteq
      rw [← hteq]
      exact ⟨hq.1, hq.2.1 (τ q.1), (hq.2.2.2 (τ q.1)).2⟩
    exact ae_of_ae_map hdecP_m.aemeasurable hE_dec
  have hUnique : ∀ z₁ ∈ E_good, ∀ z₂ ∈ E_good, A_c z₁ = A_c z₂ → X_c z₁ = X_c z₂ := by
    intro z₁ hz₁ z₂ hz₂ hAeq
    dsimp only [E_good, mem_setOf_eq] at hz₁ hz₂
    have hr₁ := prefixRegular_of_cont hz₁.1 hz₁.2.1.1
    have hr₂ := prefixRegular_of_cont hz₂.1 hz₂.2.1.1
    dsimp only [A_c] at hAeq
    rw [prefixRead_eq hr₁, prefixRead_eq hr₂] at hAeq
    obtain ⟨hs, hnl⟩ := N26_1.prefixTo_inj_noLift hz₁.1 hz₂.1 hz₁.2.1 hz₂.2.1 hz₁.2.2 hz₂.2.2 hAeq
    exact Prod.ext hs (congrArg encodePlane hnl)
  letI : StandardBorelSpace (PlaneCode × PlaneField) := StandardBorelSpace.prod
  letI : StandardBorelSpace (ℝ × PlaneCode) := StandardBorelSpace.prod
  letI : Nonempty (PlaneCode × PlaneField) := ⟨(default, 0)⟩
  letI : Nonempty (ℝ × PlaneCode) := ⟨(0, default)⟩
  haveI : SigmaFinite (P_code.map A_c) :=
    ((Measure.isProbabilityMeasure_map_iff hA_c.aemeasurable).2 inferInstance).toSigmaFinite
  obtain ⟨_, g_dec, hg_dec_m, hg_dec_ae⟩ := recovers_of_conull_fiber_unique hA_c hX_c hE_code hUnique
  let decPrefix : Curve → ℝ × PlaneRay := fun c => ((g_dec c).1, decodePlane (g_dec c).2)
  have hdecPrefix_m : Measurable decPrefix :=
    (measurable_fst.comp hg_dec_m).prodMk (measurable_decodePlane.comp (measurable_snd.comp hg_dec_m))
  have hZ_eq : (fun q : PlanePair p => q.1.exitPath W) =ᵐ[J] A_c ∘ enc := by
    filter_upwards [hcont_J, hτ'_ae] with q hq hteq
    have hreg := prefixRegular_of_cont hq.1 (hq.2.1 0).1
    change q.1.prefixTo (τ q.1) = prefixRead (τ' (decodePlane (encodePlane q.1)), decodePlane (encodePlane q.1))
    rw [decodePlane_encode hq.1, ← hteq, prefixRead_eq hreg]
  have hZ_aem : AEMeasurable (fun q : PlanePair p => q.1.exitPath W) J :=
    (hA_c.comp henc_m).aemeasurable.congr hZ_eq.symm
  have hdec_ae : ∀ᵐ q ∂J, decPrefix (q.1.exitPath W) = (τ q.1, q.1.noLift (τ q.1)) := by
    have hg_J := ae_of_ae_map henc_m.aemeasurable hg_dec_ae
    filter_upwards [hcont_J, hτ'_ae, hZ_eq, hg_J] with q hq hteq hZq hgx
    dsimp only [decPrefix]
    rw [show q.1.exitPath W = A_c (enc q) from hZq, hgx]
    dsimp only [X_c, enc]
    rw [decodePlane_encode hq.1, ← hteq]
    have hnl_c : q.1.noLift (τ q.1) ∈ planeCont :=
      ⟨⟨continuous_const.add ((hq.1.1.1.comp (continuous_id.min continuous_const)).sub continuous_const),
        hq.1.1.2.comp (continuous_const.min continuous_id)⟩,
        hq.1.2.comp (continuous_const.min continuous_id)⟩
    rw [decodePlane_encode hnl_c]
  -- Step 2: Show `q.1.record p.ρ (τ q.1)` is a Borel function of `(τ q.1, q.1.noLift (τ q.1))`,
  -- hence `readSigma J (record) ≤ readSigma J (exitPath W)`, so `M` factors as `m_fn (q.1.exitPath W)`!
  have hrec_of_nl : ∀ (e : PlaneRay) (s : ℝ),
      e.record p.ρ s = ((e.noLift s).record p.ρ s) := fun e s => by
    have hcis_nl : ∀ u, cis ((e.noLift s).U u) = cis (e.U (min s u)) := fun u => by
      change cis (fracTurn (e.U s) + (e.U (min u s) - e.U s)) = _
      rw [min_comm u s]
      have h1 : cis (fracTurn (e.U s)) = cis (e.U s) := by
        unfold fracTurn
        have := Complex.norm_mul_exp_arg_mul_I (cis (e.U s))
        rwa [norm_cis, one_mul] at this
      have hsub : ∀ a b : ℝ, cis (a - b) = cis a / cis b := fun a b => by
        unfold cis; rw [show ((a - b : ℝ) : ℂ) * I = (a : ℂ) * I - (b : ℂ) * I by push_cast; ring, Complex.exp_sub]
      rw [N21_2.cis_add, hsub, h1, mul_div_cancel₀ _ (by unfold cis; exact Complex.exp_ne_zero _)]
    have hw_nl : (e.noLift s).w s = e.w s := by
      unfold PlaneRay.w fracTurn; rw [hcis_nl s, min_self]
    have hv_nl : (e.noLift s).v s = e.v s := by
      unfold PlaneRay.v PlaneRay.V fracTurn
      have h1 : (e.noLift s).X s = e.X s := by simp [PlaneRay.noLift]
      rw [h1, N21_2.cis_add, N21_2.cis_add, hcis_nl s, min_self]
    have hpast_nl : (e.noLift s).past s = e.past s := by
      funext u
      simp only [PlaneRay.past, hcis_nl (min s u), min_assoc, min_self]
      change (cis (e.U (min s u)), (e.noLift s).X (min s u), (e.noLift s).η (min s u)) = _
      simp [PlaneRay.noLift, min_assoc, min_self]
    unfold PlaneRay.record PlaneRay.initial
    rw [hpast_nl, hw_nl, hv_nl]
  -- Every `G`-known set of `readSigma J (fun q => q.1.record p.ρ (τ q.1))` is also known in `readSigma J (fun q => q.1.exitPath W)`!
  have hrec_m : Measurable (fun y : ℝ × PlaneRay => (planeContinuous y.2).record p.ρ y.1) := by
    let R : ℝ × PlaneRay → PlaneRay := fun y => planeContinuous y.2
    have hR : Measurable R := measurable_planeContinuous.comp measurable_snd
    have hcR : ∀ y, R y ∈ planeCont := fun y => planeContinuous_cont _
    have hU_ev : Measurable (fun y : ℝ × PlaneRay => (R y).U y.1) :=
      (measurable_planeEval hR hcR measurable_fst).1
    have hX_ev : Measurable (fun y : ℝ × PlaneRay => (R y).X y.1) :=
      (measurable_planeEval hR hcR measurable_fst).2.1
    have hpast_m : Measurable (fun y : ℝ × PlaneRay => (R y).past y.1) := by
      refine measurable_pi_lambda _ fun u => ?_
      have hmin_m : Measurable (fun y : ℝ × PlaneRay => min y.1 u) := measurable_fst.min measurable_const
      have hev := measurable_planeEval hR hcR hmin_m
      exact (N21_2.continuous_cis.measurable.comp hev.1).prodMk (hev.2.1.prodMk hev.2.2)
    have hinit_m : Measurable (fun y : ℝ × PlaneRay => (R y).initial p.ρ y.1) := by
      -- `CircleWord.reciprocal (w) (v) p.ρ` is a measurable function of `(w, v)` via `N21_1Pair.measurable_paramWord`?
      -- Even simpler: `initial` takes values in `CircleWord` with discrete / `observed`? Check `PlaneRay.record`!
      -- Use `N21_2.measurable_record_cont` or `PlaneGrowth`!
      have hw_m : Measurable (fun y : ℝ × PlaneRay => (R y).w y.1) :=
        ((Complex.measurable_arg.comp (N21_2.continuous_cis.measurable.comp hU_ev)).neg)
      have hv_m : Measurable (fun y : ℝ × PlaneRay => (R y).v y.1) :=
        ((Complex.measurable_arg.comp (N21_2.continuous_cis.measurable.comp (hU_ev.add hX_ev))).neg)
      -- `CircleWord` has `MeasurableSpace CircleWord := MeasurableSpace.comap (fun a => (a.u, a.v, a.r)) _`
      -- Actually `CircleWord.reciprocal` is a fixed-length constructor: prove measurability directly from `CircleWord`'s `MeasurableSpace`!
      have hcw : Measurable (fun p2 : ℝ × ℝ => CircleWord.reciprocal p2.1 p2.2 p.ρ) := by
        have heq : (fun p2 : ℝ × ℝ => CircleWord.reciprocal p2.1 p2.2 p.ρ) =
            fun p2 => N21_1Pair.paramWord 1 (p2.1, fun _ => (p2.2, p.ρ, (1 : ℤ))) := by
          funext p2; rfl
        rw [heq]
        exact (N21_1Pair.measurable_paramWord 1).comp
          (measurable_fst.prodMk (measurable_pi_lambda _ fun _ =>
            measurable_snd.prodMk (measurable_const.prodMk measurable_const)))
      exact hcw.comp (hw_m.prodMk hv_m)
    exact measurable_fst.prodMk (hpast_m.prodMk hinit_m)
  have hSig_le : readSigma J (fun q : PlanePair p => q.1.record p.ρ (τ q.1)) ≤
      readSigma J (fun q : PlanePair p => q.1.exitPath W) := by
    let φ : Curve → ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord :=
      fun c => (planeContinuous (decPrefix c).2).record p.ρ (decPrefix c).1
    have hφ_m : Measurable φ := hrec_m.comp hdecPrefix_m
    have hφ_ae : φ ∘ (fun q : PlanePair p => q.1.exitPath W) =ᵐ[J] fun q => q.1.record p.ρ (τ q.1) := by
      filter_upwards [hcont_J, hdec_ae] with q hq hdec
      dsimp only [Function.comp_apply, φ]
      rw [hdec]
      have hnl_c : q.1.noLift (τ q.1) ∈ planeCont :=
        ⟨⟨continuous_const.add ((hq.1.1.1.comp (continuous_id.min continuous_const)).sub continuous_const),
          hq.1.1.2.comp (continuous_const.min continuous_id)⟩,
          hq.1.2.comp (continuous_const.min continuous_id)⟩
      rw [show planeContinuous (q.1.noLift (τ q.1)) = q.1.noLift (τ q.1) from by simp [planeContinuous, hnl_c]]
      exact (hrec_of_nl q.1 (τ q.1)).symm
    refine MeasurableSpace.generateFrom_le fun S hS => ?_
    refine MeasurableSpace.measurableSet_generateFrom ⟨hS.1, ?_⟩
    obtain ⟨E, hE, hSE⟩ := hS.2
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hE
    refine ⟨(fun q : PlanePair p => q.1.exitPath W) ⁻¹' (φ ⁻¹' C),
      MeasurableSpace.measurableSet_comap.2 ⟨_, hφ_m hC, rfl⟩, ?_⟩
    filter_upwards [hSE, hφ_ae] with q h1 h2
    change q ∈ S ↔ φ (q.1.exitPath W) ∈ C
    rw [show φ (q.1.exitPath W) = q.1.record p.ρ (τ q.1) from h2]
    exact h1
  -- Factor `M` as `m_fn (q.1.exitPath W)`!
  obtain ⟨m_fn, hm_fn_m, hM_eq⟩ := factor_known hZ_aem hM_mgg.1
    (fun B hB => by
      obtain ⟨E, hEm, hEB⟩ := hM_mgg.2.1 B hB
      exact ⟨E, hSig_le E hEm, hEB⟩)
  -- Step 3: Derive BOTH the mass-zero `L²` bound and the resonant circular `L²` bound!
  have hRead_le : readSigma J (fun q : PlanePair p => q.1.record p.ρ (τ q.1)) ≤ inferInstance :=
    MeasurableSpace.generateFrom_le fun _ hS => hS.1
  refine ⟨m_fn, hm_fn_m, ?_, ?_⟩
  · -- Mass-zero `L²` bound via `l2_real_error_of_cond_char_all`:
    intro φ B hmass hB hcov
    have hChar_all : ∀ t : ℝ, condExp (readSigma J (fun q : PlanePair p => q.1.record p.ρ (τ q.1))) J
        (fun q => cis (t * q.2.rep φ)) =ᵐ[J]
        fun q => charGaussian (t * M q φ) (t ^ 2 * greenCov (q.1.outside (τ q.1)) φ φ) := by
      intro t
      have hres_t : resonant p.r (t • φ) := ⟨0, by
        unfold mass; rw [show (fun z => (t • φ) z) = fun z => t * φ z from rfl, integral_const_mul]
        change p.r * (t * mass φ) = 2 * π * (0 : ℤ)
        rw [hmass]; simp⟩
      have h1 := hM_mgg.2.2 (t • φ) hres_t
      have hL : (fun q : PlanePair p => q.2.character (t • φ)) = fun q => cis (t * q.2.rep φ) := by
        funext q; unfold ModField.character; rw [map_smul, smul_eq_mul]
      rw [hL] at h1
      refine h1.trans ?_
      filter_upwards [hcont_J] with q hq
      have hcov_t : greenCov (q.1.outside (τ q.1)) (t • φ) (t • φ) =
          t ^ 2 * greenCov (q.1.outside (τ q.1)) φ φ := by
        rw [plane_greenCov_inner hq.2.1 (τ q.1), plane_greenCov_inner hq.2.1 (τ q.1)]
        have hlin : covVec (q.1.outside (τ q.1)) (t • φ) = t • covVec (q.1.outside (τ q.1)) φ := by
          have := plane_covVec_linear hq.2.1 (τ q.1) φ 0 (t • φ) t (fun z => by change t * φ z = t * φ z + 0; ring)
          have h0 : covVec (q.1.outside (τ q.1)) 0 = 0 := by
            have := plane_covVec_linear hq.2.1 (τ q.1) 0 0 0 0 (fun _ => by simp)
            simpa using this
          simpa [h0] using this
        rw [hlin, inner_smul_left, inner_smul_right]; ring
      rw [map_smul, smul_eq_mul, hcov_t]
    have hv_J : ∀ᵐ q ∂J, 0 ≤ greenCov (q.1.outside (τ q.1)) φ φ ∧ greenCov (q.1.outside (τ q.1)) φ φ ≤ B := by
      filter_upwards [hcont_J, hcov] with q hq hb
      refine ⟨?_, hb⟩
      rw [plane_greenCov_inner hq.2.1 (τ q.1)]; exact real_inner_self_nonneg
    have hL2 := l2_real_error_of_cond_char_all hRead_le hB
      ((measurable_distOn_apply φ).comp (hrep_m.comp measurable_snd)).aemeasurable
      ((measurable_distOn_apply φ).comp_aemeasurable hM_mgg.1)
      (fun S hS => hM_mgg.2.1 ((fun g : PlaneField => g φ) ⁻¹' S) ((measurable_distOn_apply φ) hS))
      hv_J hChar_all
    have hcongr : (fun q : PlanePair p => (q.2.rep φ - M q φ) ^ 2) =ᵐ[J]
        fun q => (q.2.rep φ - m_fn (q.1.exitPath W) φ) ^ 2 := by
      filter_upwards [hM_eq] with q hq; rw [hq]
    exact ⟨hL2.1.congr hcongr, by rw [← integral_congr_ae hcongr]; exact hL2.2⟩
  · -- Resonant circular `L²` bound via `l2_circle_error_of_cond_char`:
    intro φ B hres hB hcov
    have hv_J : ∀ᵐ q ∂J, 0 ≤ greenCov (q.1.outside (τ q.1)) φ φ ∧ greenCov (q.1.outside (τ q.1)) φ φ ≤ B := by
      filter_upwards [hcont_J, hcov] with q hq hb
      refine ⟨?_, hb⟩
      rw [plane_greenCov_inner hq.2.1 (τ q.1)]; exact real_inner_self_nonneg
    have hcirc := l2_circle_error_of_cond_char hRead_le hB
      ((measurable_distOn_apply φ).comp (hrep_m.comp measurable_snd)).aemeasurable
      ((measurable_distOn_apply φ).comp_aemeasurable hM_mgg.1)
      (fun S hS => hM_mgg.2.1 ((fun g : PlaneField => g φ) ⁻¹' S) ((measurable_distOn_apply φ) hS))
      hv_J (hM_mgg.2.2 φ hres)
    have hcongr : (fun q : PlanePair p => ‖cis (q.2.rep φ) - cis (M q φ)‖ ^ 2) =ᵐ[J]
        fun q => ‖q.2.character φ - cis (m_fn (q.1.exitPath W) φ)‖ ^ 2 := by
      filter_upwards [hM_eq] with q hq; rw [hq]; rfl
    have hint : Integrable (fun q : PlanePair p => ‖q.2.character φ - cis (m_fn (q.1.exitPath W) φ)‖ ^ 2) J :=
      Integrable.of_bound
        (((N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply φ).comp (hrep_m.comp measurable_snd))).aemeasurable.sub
          ((N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply φ).comp hm_fn_m)).comp_aemeasurable hZ_aem)).norm.pow_const 2).aestronglyMeasurable
        4 (ae_of_all _ fun q => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h2 : ‖q.2.character φ - cis (m_fn (q.1.exitPath W) φ)‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by rw [show ‖q.2.character φ‖ = 1 from norm_cis _, norm_cis]; norm_num)
          nlinarith [norm_nonneg (q.2.character φ - cis (m_fn (q.1.exitPath W) φ))])
    exact ⟨hint, by rw [← integral_congr_ae hcongr]; exact hcirc⟩

/-! ### Phase inversion on `Ico 0 r` and whole-plane reconstruction `recovers_plane` -/

/-- Exact Borel inverse of `t ↦ cis ((2 * π / r) * t)` on `Ico 0 r` (`0 < r`). -/
def phaseInv (r : ℝ) (w : ℂ) : ℝ :=
  let a := Complex.arg w
  (r / (2 * π)) * (if 0 ≤ a then a else a + 2 * π)

theorem measurable_phaseInv (r : ℝ) : Measurable (phaseInv r) :=
  measurable_const.mul (Measurable.ite (measurableSet_Ici.preimage Complex.measurable_arg)
    Complex.measurable_arg (Complex.measurable_arg.add measurable_const))

theorem phaseInv_cis {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ico 0 r) :
    phaseInv r (cis ((2 * π / r) * t)) = t := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set α : ℝ := (2 * π / r) * t
  have hα0 : 0 ≤ α := mul_nonneg (div_nonneg h2pi.le hr.le) ht.1
  have hα_lt : α < 2 * π := by
    dsimp [α]; rw [div_mul_eq_mul_div, div_lt_iff₀ hr]; nlinarith [ht.2]
  have hα_eq : t = (r / (2 * π)) * α := by dsimp [α]; field_simp [hr.ne', h2pi.ne']
  unfold phaseInv cis
  by_cases hle : α ≤ π
  · have harg : Complex.arg (Complex.exp ((α : ℂ) * I)) = α := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hle⟩
    rw [harg, if_pos hα0, ← hα_eq]
  · push_neg at hle
    have hshift : Complex.exp ((α : ℂ) * I) = Complex.exp (((α - 2 * π : ℝ) : ℂ) * I) := by
      have h1 : ((α : ℂ) * I) = (((α - 2 * π : ℝ) : ℂ) * I) + (2 * π * I) := by push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have harg : Complex.arg (Complex.exp ((α : ℂ) * I)) = α - 2 * π := by
      rw [hshift, Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
    rw [harg, if_neg (by linarith : ¬ (0 ≤ α - 2 * π)), sub_add_cancel, ← hα_eq]

/-- **Main Stage 4 theorem: whole-plane field reconstruction (`b.U = ⊤ → Recovers P Z h`).**
100% strict (ZERO `n22_1` or `n26_1` premises; uses only `IGBlueprint.n21_2`)! -/
theorem recovers_plane {Ω : Type} [MeasurableSpace Ω] {b : Background} {k : ℝ}
    {P : Measure Ω} {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hd : denseList b.U z) (hs : SameField b k P z (fun _ => θ) h γ)
    (hU : b.U = ⊤) :
    Recovers P (fun x => geometries b.U z (γ x)) h := by
  subst hU
  let p := Seed.flow k 0 0
  have hk : flowing k := hs.1
  have hp : p.good := N26_1.flow_seed_good hk
  have hr_pos : 0 < p.r := N21_2.seed_r_pos hp
  haveI := hs.2.2.1
  have hgauge : b.gauge = .turns p.r := hs.2.1.2.2 rfl
  let Z : Ω → ℕ → OpenPath := fun x => geometries ⊤ z (γ x)
  have hEx := exhausts_top
  -- Extract the entrance sample `e_seq i : Ω → PlaneRay` for each seed `i : ℕ`.
  have hSam_ex : ∀ i : ℕ, ∃ e : Ω → PlaneRay,
      HasLawOn P (fun x => (e x, reduceField p.r (moveField ⊤ (z i) (θ * p.σ) (h x)))) (entrance p) ∧
      ∀ᵐ x ∂P, ∃ m_i : ℤ, ((e x).addIndex m_i).aligned p (moveField ⊤ (z i) (θ * p.σ) (h x)) ∧
        γ x i = ((e x).addIndex m_i).sequence := fun i => by
    have hraw := (hs.2.2.2.2 i).2.2
    simp only [↓reduceIte] at hraw
    exact hraw
  choose e_seq he_law he_align using hSam_ex
  -- For every `i, n`, `Z x i n = ((e_seq i x).exitPath (exhauster ⊤ n)).map (translate (z i))` `P`-a.e.!
  have hZ_eq_e : ∀ i n, ∀ᵐ x ∂P,
      (Z x i n).map (translate (-z i)) = (e_seq i x).exitPath (exhauster ⊤ n) := by
    intro i n
    filter_upwards [he_align i] with x ⟨m_i, _, hγeq⟩
    have hcode : Ray.code (around ⊤ (z i)) (γ x i) n = (e_seq i x).exitPath (exhauster ⊤ n) := by
      have har : around ⊤ (z i) = ⊤ := by simp [around]
      rw [har]
      unfold Ray.code
      rw [hγeq]
      change (((e_seq i x).addIndex m_i).exitRay (exhauster ⊤ n)).exitPath (exhauster ⊤ n) =
        (e_seq i x).exitPath (exhauster ⊤ n)
      unfold PlaneRay.exitPath PlaneRay.exitRay
      rw [N26_1.addIndex_exitTime, N26_1.addIndex_absolute, N26_1.prefixTo_addIndex]
      -- `((e.absolute t).prefixTo t) = e.prefixTo t`!
      unfold PlaneRay.prefixTo PlaneRay.absolute
      congr 1; funext u
      split_ifs with hu
      · rfl
      · have hle : (e_seq i x).exitTime (exhauster ⊤ n) + Real.log (u : ℝ) ≤ (e_seq i x).exitTime (exhauster ⊤ n) := by
          linarith [Real.log_nonpos u.2.1 u.2.2]
        simp [min_eq_right hle]
    change ((Ray.code (around ⊤ (z i)) (γ x i) n).map (translate (z i))).map (translate (-z i)) = _
    rw [map_translate_neg_cancel, hcode]
  -- `Z` is `AEMeasurable` w.r.t. `P`!
  have hZ_aem : AEMeasurable Z P := by
    refine aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun n => ?_
    have hEnt : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
    have hPL := N21_3.rayLaw_planeLaw p hp
    have hcont_J : ∀ᵐ q ∂entrance p, q.1 ∈ planeCont ∧ q.1.generated :=
      ae_of_ae_map measurable_fst.aemeasurable (hEnt.1.2.1.symm ▸
        (hPL.2.1.mono fun _ h => ⟨⟨N20_0.continuous_of_generated h.1, h.2.1⟩, h.1⟩))
    have hτ_aem : AEMeasurable (fun q : PlanePair p => q.1.exitTime (exhauster ⊤ n)) (entrance p) :=
      aemeasurable_exitTime measurable_fst (hcont_J.mono fun _ h => h.1) (exhauster ⊤ n)
    have hpath_J : AEMeasurable (fun q : PlanePair p => q.1.exitPath (exhauster ⊤ n)) (entrance p) := by
      have h1 : AEMeasurable (fun q : PlanePair p => prefixRead (q.1.exitTime (exhauster ⊤ n), q.1)) (entrance p) :=
        measurable_prefixRead.comp_aemeasurable (hτ_aem.prodMk measurable_fst.aemeasurable)
      refine h1.congr ?_
      filter_upwards [hcont_J] with q hq
      exact prefixRead_eq (prefixRegular_of_cont hq.1 (hq.2 0).1)
    have hpath_P : AEMeasurable (fun x => (e_seq i x).exitPath (exhauster ⊤ n)) P :=
      ((he_law i).2 ▸ hpath_J).comp_aemeasurable (he_law i).1
    have heq_map : (fun x => ((e_seq i x).exitPath (exhauster ⊤ n)).map (translate (z i))) =ᵐ[P] fun x => Z x i n := by
      filter_upwards [hZ_eq_e i n] with x hx
      rw [← hx]
      have := map_translate_neg_cancel (Z x i n) (-z i)
      simpa using this
    exact ((N61_1.measurable_cmap (N5_2.continuous_translate (z i))).comp_aemeasurable hpath_P).congr heq_map
  -- Step 1: Obtain `m_fn n : Curve → PlaneField` for every exhaustion level `n : ℕ` from `plane_exit_mean_estimator`!
  choose m_fn hm_fn_m hm_fn_zero hm_fn_res using fun n : ℕ => plane_exit_mean_estimator hp (hEx.1 n).1
  have hrep_m : Measurable (fun g : WPField p.r => g.rep) :=
    N21_2.measurable_rep_window hr_pos N21_2.mass_entrancePlaneAnchor
  have hEnt : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hPL := N21_3.rayLaw_planeLaw p hp
  have hcont_ent : ∀ᵐ q ∂entrance p, q.1 ∈ planeCont ∧ q.1.generated :=
    ae_of_ae_map measurable_fst.aemeasurable (hEnt.1.2.1.symm ▸
      (hPL.2.1.mono fun _ h => ⟨⟨N20_0.continuous_of_generated h.1, h.2.1⟩, h.1⟩))
  -- Step 2: Shared finite-partition mass-zero + outer-annulus building block for ANY `f : PlaneTest`!
  -- For ANY `f : PlaneTest` and `m : ℕ`, constructs:
  --  * `ρ_m` with support in `Ioo a_m (1 / (m + 1))`
  --  * finite Borel partition `C j` (`j ∈ F`) of `tsupport f`, cell tests `ψ j`, scalars `c j = mass (ψ j)`
  --  * outer annulus test `p_*` supported in `Ioo R_in R_out` (`R_in > max_{j ∈ F ∪ {0}} (‖z j‖ + 2) + 2`)
  --  * exhaustion index `N` covering `closedBall 0 (2 * R_out + max_{j ∈ F ∪ {0}} ‖z j‖ + 2)`
  --  * Borel estimator `S_m : (ℕ → OpenPath) → ℝ` approximating `h x (f * ρ_m - (mass f) • p_*)` in `L²` with variance `≤ (2 * ∫ |f|)^2 * M_var`
  --  * AND if `mass f = 2π / p.r`, Borel phase estimator `T_m : (ℕ → OpenPath) → ℝ` with `cis (T_m (Z x))` approximating `cis (h x ((mass f) • p_*))` in `L²` with error `≤ (mass f)^2 * M_var`!
  have hApprox_block : ∀ (f : PlaneTest) (m : ℕ),
      let r_m : ℝ := 1 / ((m : ℝ) + 1)
      ∃ (ρ : PlaneTest) (hρ0 : ∀ w, 0 ≤ ρ w) (hρM : ∫ w, ρ w = 1)
        (hρb : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) r_m)
        (p_out : PlaneTest) (hp_outM : mass p_out = 1)
        (S_est : (ℕ → OpenPath) → ℝ) (N_out : ℕ),
        Measurable S_est ∧
        Integrable (fun x => (S_est (Z x) - h x (convolveFullTest f ρ hρb (fun _ _ _ _ => mem_univ _) - (mass f) • p_out)) ^ 2) P ∧
        ∫ x, (S_est (Z x) - h x (convolveFullTest f ρ hρb (fun _ _ _ _ => mem_univ _) - (mass f) • p_out)) ^ 2 ∂P ≤
          (2 * ∫ x, |f x|) ^ 2 * ((2 * π) ^ 3 * (annulusC0 / ((m : ℝ) + 1))) ∧
        (resonant p.r ((mass f) • p_out) →
          let T_est : (ℕ → OpenPath) → ℝ := fun zpath =>
            m_fn N_out ((zpath 0 N_out).map (translate (-z 0)))
              (pullTranslateTest (z 0) rfl ((mass f) • p_out)) - (mass f) * (θ * p.σ)
          Integrable (fun x => ‖cis (h x ((mass f) • p_out)) - cis (T_est (Z x))‖ ^ 2) P ∧
          ∫ x, ‖cis (h x ((mass f) • p_out)) - cis (T_est (Z x))‖ ^ 2 ∂P ≤
            (mass f) ^ 2 * ((2 * π) ^ 3 * (annulusC0 / ((m : ℝ) + 1)))) := by
    intro f m
    let r_m : ℝ := 1 / ((m : ℝ) + 1)
    have hr_m : 0 < r_m := by dsimp [r_m]; positivity
    obtain ⟨a_m, ha_m, har_m, ρ, hρ_ann0, hρ0, hρM, hρQ0⟩ :=
      exists_normalized_annulus_test (U := ⊤) 0 (Nat.succ_pos m) hr_m (subset_univ _)
    have hρ_ann : tsupport (ρ : ℂ → ℝ) ⊆ {w : ℂ | ‖w‖ ∈ Ioo a_m r_m} := by simpa only [sub_zero] using hρ_ann0
    have hρb : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) r_m := fun w hw => by
      simpa [mem_ball, dist_zero_right] using (hρ_ann hw).2
    have hρQ : ∫ w, (ρ w * ‖w‖) ^ 2 ≤ annulusC0 / ((m : ℝ) + 1) := by
      simpa [annulusC0, Nat.cast_succ] using hρQ0
    -- Finite Borel partition of `tsupport f` by `ball (z j) (a_m / 2)`.
    have hcov : tsupport (f : ℂ → ℝ) ⊆ ⋃ j : ℕ, ball (z j) (a_m / 2) := by
      intro x _
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 (hd.2 (mem_univ x)) (a_m / 2) (half_pos ha_m)
      exact mem_iUnion.2 ⟨j, by simpa [mem_ball, dist_comm] using hj⟩
    obtain ⟨F₀, hF₀⟩ := f.hasCompactSupport.isCompact.elim_finite_subcover
      (fun j => ball (z j) (a_m / 2)) (fun _ => isOpen_ball) hcov
    let C : ℕ → Set ℂ := fun j =>
      (tsupport (f : ℂ → ℝ) ∩ ball (z j) (a_m / 2)) \ ⋃ i ∈ F₀.filter (· < j), ball (z i) (a_m / 2)
    let F : Finset ℕ := F₀.filter (fun j => (C j).Nonempty)
    have hCm : ∀ j ∈ F, MeasurableSet (C j) := fun j _ =>
      ((isClosed_tsupport _).measurableSet.inter measurableSet_ball).diff
        (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurableSet_ball)
    have hCsub : ∀ j ∈ F, C j ⊆ tsupport (f : ℂ → ℝ) := fun j _ _ hx => hx.1.1
    have hDisj : PairwiseDisjoint (F : Set ℕ) C := by
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hxj.2 (mem_biUnion (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, hlt⟩) hxi.1.2)
      · exact hxi.2 (mem_biUnion (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, hgt⟩) hxj.1.2)
    have hUnion : ⋃ j ∈ F, C j = tsupport (f : ℂ → ℝ) := by
      ext x; constructor
      · rintro hx; obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx; exact hxj.1.1
      · intro hx
        have hex : ∃ j : ℕ, j ∈ F₀ ∧ x ∈ ball (z j) (a_m / 2) := by
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hF₀ hx); exact ⟨j, hj, hxj⟩
        let j₀ := Nat.find hex
        have hj₀ := Nat.find_spec hex
        have hxj₀ : x ∈ C j₀ := by
          refine ⟨⟨hx, hj₀.2⟩, ?_⟩
          intro hmem
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hmem
          exact Nat.find_min hex (Finset.mem_filter.1 hi).2 ⟨(Finset.mem_filter.1 hi).1, hxi⟩
        exact mem_iUnion₂.2 ⟨j₀, Finset.mem_filter.2 ⟨hj₀.1, ⟨x, hxj₀⟩⟩, hxj₀⟩
    -- Choose outer annulus `p_out` with inner radius `R_in > max_{j ∈ F ∪ {0}} (‖z j‖ + 2) + 2`!
    let M_z : ℝ := (insert (0 : ℕ) F).sup' (Finset.insert_nonempty 0 F) (fun j => ‖z j‖) + 4
    have hM_z : 0 < M_z := by
      have : 0 ≤ (insert (0 : ℕ) F).sup' (Finset.insert_nonempty 0 F) (fun j => ‖z j‖) :=
        (norm_nonneg (z 0)).trans (Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_insert_self 0 F))
      dsimp [M_z]; linarith
    obtain ⟨R_in, R_out, hRin_gt, hRin_lt, p_out, hp_ann, hp0, hpM, hpQ⟩ :=
      exists_outer_annulus_test (Nat.succ_pos m) hM_z
    -- Pick exhaustion index `N_out` covering `closedBall 0 (2 * R_out + M_z)`.
    have hN_ex : ∃ N : ℕ, closedBall (0 : ℂ) (2 * R_out + M_z) ⊆ points (exhauster ⊤ N) := by
      have hcovN : closedBall (0 : ℂ) (2 * R_out + M_z) ⊆ ⋃ n : ℕ, points (exhauster ⊤ n) := by
        rw [hEx.2]; exact subset_univ _
      obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) (2 * R_out + M_z)).elim_finite_subcover
        (fun n => points (exhauster ⊤ n)) (fun n => (exhauster ⊤ n).isOpen) hcovN
      have hmono : Monotone (fun n => points (exhauster ⊤ n)) :=
        monotone_nat_of_le_succ fun n => subset_closure.trans (hEx.1 n).2.2
      refine ⟨t.sup id, fun u hu => ?_⟩
      obtain ⟨n, hn, hun⟩ := mem_iUnion₂.1 (ht hu)
      exact hmono (Finset.le_sup (f := id) hn) hun
    obtain ⟨N_out, hN_out⟩ := hN_ex
    -- Define cell tests `ψ j`, mass-zero differences `η j := ψ j - (mass (ψ j)) • p_out`, and `S_est`!
    let ψ : {j // j ∈ F} → PlaneTest := fun j =>
      convolveCellTest f ρ (hCm j.1 j.2) (hCsub j.1 j.2) hρb (fun _ _ _ _ => mem_univ _)
    let c_cell : {j // j ∈ F} → ℝ := fun j => ∫ x in C j.1, f x
    have hmass_ψ : ∀ j, mass (ψ j) = c_cell j := fun j =>
      convolveCellTest_mass f ρ hρM (hCm j.1 j.2) (hCsub j.1 j.2) hρb (fun _ _ _ _ => mem_univ _)
    let η : {j // j ∈ F} → PlaneTest := fun j => ψ j - (c_cell j) • p_out
    have hmass_η : ∀ j, mass (η j) = 0 := fun j => by
      unfold mass η
      have h1 : (∫ w, (ψ j - c_cell j • p_out) w) = (∫ w, ψ j w) - c_cell j * ∫ w, p_out w := by
        change ∫ w, (ψ j w - c_cell j * p_out w) = _
        rw [integral_sub ((ψ j).continuous.integrable_of_hasCompactSupport (ψ j).hasCompactSupport)
          ((p_out.continuous.integrable_of_hasCompactSupport p_out.hasCompactSupport).const_mul _),
          integral_const_mul]
      rw [h1]; change mass (ψ j) - c_cell j * mass p_out = 0
      rw [hmass_ψ j, show mass p_out = 1 from hpM]; ring
    let η_sh : {j // j ∈ F} → PlaneTest := fun j => pullTranslateTest (z j.1) rfl (η j)
    have hmass_η_sh : ∀ j, mass (η_sh j) = 0 := fun j => by
      unfold mass η_sh pullTranslateTest
      change ∫ w, η j (w + z j.1) = 0
      rw [integral_add_right_eq_self]; exact hmass_η j
    let S_est : (ℕ → OpenPath) → ℝ := fun zpath =>
      ∑ j ∈ F.attach, m_fn N_out ((zpath j.1 N_out).map (translate (-z j.1))) (η_sh j)
    have hS_est_m : Measurable S_est :=
      Finset.measurable_sum _ fun j _ =>
        (measurable_distOn_apply (η_sh j)).comp
          ((hm_fn_m N_out).comp ((N61_1.measurable_cmap (N5_2.continuous_translate (-z j.1))).comp
            ((measurable_pi_apply N_out).comp (measurable_pi_apply j.1))))
    let M_var : ℝ := (2 * π) ^ 3 * (annulusC0 / ((m : ℝ) + 1))
    have hM_var : 0 ≤ M_var := mul_nonneg (by positivity) (div_nonneg annulusC0_nonneg (by positivity))
    -- Helper: for any `j ∈ insert 0 F` and generated continuous ray `e`, `e.trace (exitTime (exhauster ⊤ N_out))`
    -- crosses the outer annulus around `-z j`!
    have hOuter_cross : ∀ (j : ℕ), j ∈ insert 0 F → ∀ (e : PlaneRay), e ∈ planeCont → e.generated →
        ∀ s ∈ Ioo R_in R_out, ∃ w ∈ sphere (-z j) s, w ∈ e.trace (e.exitTime (exhauster ⊤ N_out)) := by
      intro j hj e hce hge s hs
      set tN := e.exitTime (exhauster ⊤ N_out)
      have hhit := generated_has_exit hge (hEx.1 N_out).1.1 ((hEx.1 N_out).1.2.2.1.isBounded.subset subset_closure)
      obtain ⟨_, hstop⟩ := exitRay_stopped_of_hit (hEx.1 N_out).1.1 hce.1.2 (hge 0).1 hhit
      have hη_out : e.η tN ∉ closedBall (0 : ℂ) (2 * R_out + M_z) := fun hmem => by
        have := hstop.1
        change (e.exitRay (exhauster ⊤ N_out)).η ((e.exitRay (exhauster ⊤ N_out)).exitTime (exhauster ⊤ N_out)) ∉ _ at this
        have ht_eq : (e.exitRay (exhauster ⊤ N_out)).exitTime (exhauster ⊤ N_out) = tN :=
          (exitRay_stopped_of_hit (hEx.1 N_out).1.1 hce.1.2 (hge 0).1 hhit).1
        rw [ht_eq] at this
        exact this (by simpa [PlaneRay.exitRay, PlaneRay.absolute] using hN_out hmem)
      have hη_gt : 2 * R_out + M_z < ‖e.η tN‖ := by simpa [mem_closedBall, dist_zero_right] using hη_out
      have hzj_le : ‖z j‖ ≤ M_z - 4 := by
        have := Finset.le_sup' (fun i => ‖z i‖) hj; dsimp [M_z]; linarith
      have hpc_tr : IsPreconnected (e.trace tN) := by
        have hraw_img := range_prefixRaw e.η 0 tN (hge tN).2.2.1 (hge tN).1
        have himg : (prefixParam e.η 0 tN) '' univ = e.trace tN := by
          rw [image_univ]; ext q
          have := congrArg (fun S : Set Sph => pt q ∈ S) hraw_img
          simpa [OnePoint.coe_injective.mem_set_image, prefixRaw] using this
        rw [← himg]
        exact isPreconnected_univ.image _
          ((N30_1PrefixParts.continuousOn_prefixParam (hge tN).2.2.1 (hge tN).1).comp_continuous
            continuous_subtype_val (fun u => u.2)).continuousOn
      have himg_ord := (hpc_tr.image (fun w : ℂ => dist w (-z j)) (continuous_id.dist continuous_const).continuousOn).ordConnected
      have hm1 : dist (0 : ℂ) (-z j) ∈ (fun w : ℂ => dist w (-z j)) '' e.trace tN := ⟨0, Or.inl rfl, rfl⟩
      have hm2 : dist (e.η tN) (-z j) ∈ (fun w : ℂ => dist w (-z j)) '' e.trace tN :=
        ⟨e.η tN, Or.inr ⟨tN, le_rfl, rfl⟩, rfl⟩
      have hd1 : dist (0 : ℂ) (-z j) ≤ s := by
        rw [dist_zero_left, norm_neg]; linarith [hRin_gt, hs.1]
      have hd2 : s ≤ dist (e.η tN) (-z j) := by
        rw [dist_eq_norm, sub_neg_eq_add]
        have htri := norm_sub_norm_le (e.η tN) (-z j)
        rw [sub_neg_eq_add, norm_neg] at htri
        linarith [hs.2, hRin_lt, hRin_gt, hM_z]
      obtain ⟨w, hwK, hws⟩ := himg_ord.out hm1 hm2 ⟨hd1, hd2⟩
      exact ⟨w, mem_sphere.2 hws, hwK⟩
    -- Per-cell `L²` bound for `j ∈ F.attach`!
    have hCell_L2 : ∀ j ∈ F.attach,
        Integrable (fun x => (h x (η j) - m_fn N_out ((Z x j.1 N_out).map (translate (-z j.1))) (η_sh j)) ^ 2) P ∧
        ∫ x, (h x (η j) - m_fn N_out ((Z x j.1 N_out).map (translate (-z j.1))) (η_sh j)) ^ 2 ∂P ≤
          ((2 * ∫ x in C j.1, |f x|) * Real.sqrt M_var) ^ 2 := by
      intro j _
      -- Bound `greenCov (q.1.outside tN) (η_sh j) (η_sh j) ≤ (2 * ∫_{C j} |f|)^2 * M_var` `(entrance p)`-a.e.!
      have hcov_ent : ∀ᵐ q ∂entrance p,
          greenCov (q.1.outside (q.1.exitTime (exhauster ⊤ N_out))) (η_sh j) (η_sh j) ≤
            ((2 * ∫ x in C j.1, |f x|) * Real.sqrt M_var) ^ 2 := by
        filter_upwards [hcont_ent] with q ⟨hcq, hgq⟩
        set tN := q.1.exitTime (exhauster ⊤ N_out)
        let ψ_sh : PlaneTest := pullTranslateTest (z j.1) rfl (ψ j)
        let p_sh : PlaneTest := pullTranslateTest (z j.1) rfl p_out
        -- Decompose `η_sh j = ψ_sh - c_cell j • p_sh`, use Hilbert triangle inequality on `covVec`!
        have hlin : covVec (q.1.outside tN) (η_sh j) =
            covVec (q.1.outside tN) ψ_sh + (-c_cell j) • covVec (q.1.outside tN) p_sh := by
          have := plane_covVec_linear hgq tN p_sh ψ_sh (η_sh j) (-c_cell j) (fun w => by
            change (ψ j (w + z j.1) - c_cell j * p_out (w + z j.1)) =
              (-c_cell j) * p_out (w + z j.1) + ψ j (w + z j.1); ring)
          rw [add_comm] at this; exact this
        -- Bound `‖covVec ψ_sh‖ ≤ (∫_{C j} |f|) * √M_var` via `plane_greenCov_convolveCell_le`!
        let f_sh : PlaneTest := pullTranslateTest (z j.1) rfl f
        let C_sh : Set ℂ := (· + z j.1) ⁻¹' C j.1
        have hCsh_m : MeasurableSet C_sh := (measurable_add_const (z j.1)) (hCm j.1 j.2)
        have hCsh_sub : C_sh ⊆ tsupport (f_sh : ℂ → ℝ) := by
          change (· + z j.1) ⁻¹' C j.1 ⊆ tsupport (fun u => f (u + z j.1))
          rw [tsupport_comp_add_right]; exact preimage_mono (hCsub j.1 j.2)
        have hψsh_eq : ψ_sh = convolveCellTest f_sh ρ hCsh_m hCsh_sub hρb (fun _ _ _ _ => mem_univ _) := by
          ext w
          change ∫ u in C j.1, f u * ρ (w + z j.1 - u) = ∫ v in C_sh, f (v + z j.1) * ρ (w - v)
          rw [← integral_indicator (hCm j.1 j.2), ← integral_indicator hCsh_m]
          have hind : C_sh.indicator (fun v => f (v + z j.1) * ρ (w - v)) =
              fun v => (C j.1).indicator (fun u => f u * ρ (w + z j.1 - u)) (v + z j.1) := by
            funext v; simp only [Set.indicator_apply, C_sh, mem_preimage]; split_ifs <;> [congr 2; rfl]; ring
          rw [hind, integral_add_right_eq_self]
        have hIn_cross : ∀ u ∈ C_sh, ∀ s ∈ Ioo a_m r_m, ∃ w ∈ sphere u s, w ∈ q.1.trace tN := by
          intro u hu s hs
          have hu_norm : ‖u‖ < a_m / 2 := by
            have h1 : u + z j.1 ∈ ball (z j.1) (a_m / 2) := hu.1.2
            simpa [mem_ball, dist_eq_norm] using h1
          have hhit := generated_has_exit hgq (hEx.1 N_out).1.1 ((hEx.1 N_out).1.2.2.1.isBounded.subset subset_closure)
          obtain ⟨ht_eq, hstop⟩ := exitRay_stopped_of_hit (hEx.1 N_out).1.1 hcq.1.2 (hgq 0).1 hhit
          have hη_gt : 2 * R_out + M_z < ‖q.1.η tN‖ := by
            have hnot : q.1.η tN ∉ closedBall (0 : ℂ) (2 * R_out + M_z) := fun hmem => by
              have := hstop.1
              rw [ht_eq] at this
              exact this (by simpa [PlaneRay.exitRay, PlaneRay.absolute] using hN_out hmem)
            simpa [mem_closedBall, dist_zero_right] using hnot
          have hpc_tr : IsPreconnected (q.1.trace tN) := by
            have hraw_img := range_prefixRaw q.1.η 0 tN (hgq tN).2.2.1 (hgq tN).1
            have himg : (prefixParam q.1.η 0 tN) '' univ = q.1.trace tN := by
              rw [image_univ]; ext q'
              have := congrArg (fun S : Set Sph => pt q' ∈ S) hraw_img
              simpa [OnePoint.coe_injective.mem_set_image, prefixRaw] using this
            rw [← himg]
            exact isPreconnected_univ.image _
              ((N30_1PrefixParts.continuousOn_prefixParam (hgq tN).2.2.1 (hgq tN).1).comp_continuous
                continuous_subtype_val (fun u => u.2)).continuousOn
          have himg_ord := (hpc_tr.image (fun w : ℂ => dist w u) (continuous_id.dist continuous_const).continuousOn).ordConnected
          have hm1 : dist (0 : ℂ) u ∈ (fun w : ℂ => dist w u) '' q.1.trace tN := ⟨0, Or.inl rfl, rfl⟩
          have hm2 : dist (q.1.η tN) u ∈ (fun w : ℂ => dist w u) '' q.1.trace tN :=
            ⟨q.1.η tN, Or.inr ⟨tN, le_rfl, rfl⟩, rfl⟩
          have hd1 : dist (0 : ℂ) u ≤ s := by rw [dist_zero_left]; linarith [hs.1, ha_m]
          have hd2 : s ≤ dist (q.1.η tN) u := by
            rw [dist_eq_norm]
            have htri := norm_sub_norm_le (q.1.η tN) u
            have hr_le1 : r_m ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
            linarith [hs.2, har_m, ha_m, hRin_gt, hRin_lt, hM_z]
          obtain ⟨w, hwK, hws⟩ := himg_ord.out hm1 hm2 ⟨hd1, hd2⟩
          exact ⟨w, mem_sphere.2 hws, hwK⟩
        have hcov1 : ‖covVec (q.1.outside tN) ψ_sh‖ ≤ (∫ x in C j.1, |f x|) * Real.sqrt M_var := by
          have h1 := plane_greenCov_convolveCell_le hgq tN f_sh ρ hCsh_m hCsh_sub ha_m hρ_ann hIn_cross
          rw [← hψsh_eq, plane_greenCov_inner hgq tN ψ_sh ψ_sh, real_inner_self_eq_norm_sq] at h1
          have hint_eq : ∫ u in C_sh, |f_sh u| = ∫ u in C j.1, |f u| := by
            rw [← integral_indicator hCsh_m, ← integral_indicator (hCm j.1 j.2)]
            have hind : C_sh.indicator (fun u => |f_sh u|) = fun u => (C j.1).indicator (fun v => |f v|) (u + z j.1) := by
              funext u; simp [Set.indicator_apply, C_sh, f_sh, pullTranslateTest]
            rw [hind, integral_add_right_eq_self]
          rw [hint_eq] at h1
          have hle_sq : ‖covVec (q.1.outside tN) ψ_sh‖ ^ 2 ≤ ((∫ x in C j.1, |f x|) * Real.sqrt M_var) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hM_var]
            exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρQ (by positivity)) (sq_nonneg _))
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.sqrt_nonneg _))).1 hle_sq
        -- Bound `‖covVec p_sh‖ ≤ √M_var` via `plane_greenCov_annulus_le`!
        have hp_sh_ann : tsupport (p_sh : ℂ → ℝ) ⊆ {w : ℂ | ‖w - (-z j.1)‖ ∈ Ioo R_in R_out} := by
          change tsupport (fun u : ℂ => p_out (u + z j.1)) ⊆ _
          rw [tsupport_comp_add_right]
          intro w hw; simpa [sub_neg_eq_add] using hp_ann hw
        have hcov2 : ‖covVec (q.1.outside tN) p_sh‖ ≤ Real.sqrt M_var := by
          have h2 := plane_greenCov_annulus_le hgq tN p_sh (hM_z.trans hRin_gt) hp_sh_ann
            (hOuter_cross j.1 (Finset.mem_insert_of_mem j.2) q.1 hcq hgq)
          have heq_w : ∫ w, (p_sh w * ‖w - (-z j.1)‖) ^ 2 = ∫ w, (p_out w * ‖w‖) ^ 2 := by
            change ∫ w, (p_out (w + z j.1) * ‖w - (-z j.1)‖) ^ 2 = _
            simp only [sub_neg_eq_add]
            exact integral_add_right_eq_self (fun w => (p_out w * ‖w‖) ^ 2) (z j.1)
          rw [heq_w, plane_greenCov_inner hgq tN p_sh p_sh, real_inner_self_eq_norm_sq] at h2
          exact Real.le_sqrt_of_sq_le (h2.trans (mul_le_mul_of_nonneg_left (by simpa [Nat.cast_succ] using hpQ) (by positivity)))
        have hc_le : |c_cell j| ≤ ∫ x in C j.1, |f x| := by
          dsimp [c_cell]; simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm _
        rw [plane_greenCov_inner hgq tN (η_sh j) (η_sh j), real_inner_self_eq_norm_sq, hlin]
        have htri : ‖covVec (q.1.outside tN) ψ_sh + (-c_cell j) • covVec (q.1.outside tN) p_sh‖ ≤
            (2 * ∫ x in C j.1, |f x|) * Real.sqrt M_var := by
          calc ‖covVec (q.1.outside tN) ψ_sh + (-c_cell j) • covVec (q.1.outside tN) p_sh‖
              ≤ ‖covVec (q.1.outside tN) ψ_sh‖ + ‖(-c_cell j) • covVec (q.1.outside tN) p_sh‖ := norm_add_le _ _
            _ = ‖covVec (q.1.outside tN) ψ_sh‖ + |c_cell j| * ‖covVec (q.1.outside tN) p_sh‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_neg]
            _ ≤ (∫ x in C j.1, |f x|) * Real.sqrt M_var + (∫ x in C j.1, |f x|) * Real.sqrt M_var :=
                add_le_add hcov1 (mul_le_mul hc_le hcov2 (norm_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
            _ = (2 * ∫ x in C j.1, |f x|) * Real.sqrt M_var := by ring
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      -- Apply `hm_fn_zero N_out` on `entrance p`, then pull back to `P` via `he_law j.1`!
      have hL2_ent := hm_fn_zero N_out (η_sh j) _ (hmass_η_sh j) (sq_nonneg _) hcov_ent
      -- On `P`, `(reduceField p.r (moveField ⊤ (z j) (θ*p.σ) (h x))).rep (η_sh j) = h x (η j)` because `mass (η_sh j) = 0`!
      have heval_eq : ∀ x : Ω,
          (reduceField p.r (moveField ⊤ (z j.1) (θ * p.σ) (h x))).rep (η_sh j) = h x (η j) := fun x => by
        rw [N21_2.rep_reduce_window hr_pos N21_2.mass_entrancePlaneAnchor, N21_2.anchorField,
          N21_2.shift_apply_window, hmass_η_sh j, mul_zero, add_zero]
        have hmv := eval_eq_moveField_sub (z j.1) (θ * p.σ) (rfl : points (⊤ : Window) = (· + z j.1) ⁻¹' points (⊤ : Window)) (h x) (η j)
        rw [hmass_η j, mul_zero, sub_zero] at hmv
        exact hmv.symm
      -- Pull back the `L²` integral from `entrance p` to `P` via `he_law j.1`!
      have hpath_ent_aem : AEMeasurable (fun q : PlanePair p => q.1.exitPath (exhauster ⊤ N_out)) (entrance p) := by
        have hτ_aem := aemeasurable_exitTime measurable_fst (hcont_ent.mono fun _ h => h.1) (exhauster ⊤ N_out)
        refine (measurable_prefixRead.comp_aemeasurable (hτ_aem.prodMk measurable_fst.aemeasurable)).congr ?_
        filter_upwards [hcont_ent] with q hq
        exact prefixRead_eq (prefixRegular_of_cont hq.1 (hq.2 0).1)
      let F_ent : PlanePair p → ℝ := fun q =>
        (q.2.rep (η_sh j) - m_fn N_out (hpath_ent_aem.mk _ q) (η_sh j)) ^ 2
      have hF_ent_m : Measurable F_ent :=
        (((measurable_distOn_apply (η_sh j)).comp (hrep_m.comp measurable_snd)).sub
          ((measurable_distOn_apply (η_sh j)).comp ((hm_fn_m N_out).comp hpath_ent_aem.measurable_mk))).pow_const 2
      have hF_ent_ae : (fun q : PlanePair p => (q.2.rep (η_sh j) - m_fn N_out (q.1.exitPath (exhauster ⊤ N_out)) (η_sh j)) ^ 2) =ᵐ[entrance p] F_ent := by
        filter_upwards [hpath_ent_aem.ae_eq_mk] with q hq; dsimp [F_ent]; rw [← hq]
      have hF_ent_int : Integrable F_ent (entrance p) := hL2_ent.1.congr hF_ent_ae
      have hF_ent_le : ∫ q, F_ent q ∂entrance p ≤ ((2 * ∫ x in C j.1, |f x|) * Real.sqrt M_var) ^ 2 := by
        rw [← integral_congr_ae hF_ent_ae]; exact hL2_ent.2
      let Φ_j : Ω → PlanePair p := fun x => (e_seq j.1 x, reduceField p.r (moveField ⊤ (z j.1) (θ * p.σ) (h x)))
      have hF_P_int : Integrable (F_ent ∘ Φ_j) P :=
        (integrable_map_measure hF_ent_m.aestronglyMeasurable (he_law j.1).1).1 ((he_law j.1).2.symm ▸ hF_ent_int)
      have hF_P_eq : ∫ x, F_ent (Φ_j x) ∂P = ∫ q, F_ent q ∂entrance p := by
        rw [← (he_law j.1).2, integral_map (he_law j.1).1 hF_ent_m.aestronglyMeasurable]
      have hF_P_ae : (F_ent ∘ Φ_j) =ᵐ[P] fun x =>
          (h x (η j) - m_fn N_out ((Z x j.1 N_out).map (translate (-z j.1))) (η_sh j)) ^ 2 := by
        have hmk_P := ae_of_ae_map (he_law j.1).1 ((he_law j.1).2.symm ▸ hpath_ent_aem.ae_eq_mk)
        filter_upwards [hmk_P, hZ_eq_e j.1 N_out] with x hmk hZe
        dsimp only [Function.comp_apply, F_ent, Φ_j]
        rw [← hmk, ← hZe, heval_eq x]
      exact ⟨hF_P_int.congr hF_P_ae, by rw [← integral_congr_ae hF_P_ae, hF_P_eq]; exact hF_ent_le⟩
    -- Sum `hCell_L2` over `j ∈ F.attach`!
    have hSum_c : ∑ j ∈ F.attach, c_cell j = mass f := by
      rw [Finset.sum_attach F (fun j => ∫ x in C j, f x)]
      have hint_f : ∀ j ∈ F, IntegrableOn (f : ℂ → ℝ) (C j) := fun j _ =>
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).integrableOn
      rw [← integral_biUnion_finset F hCm hDisj hint_f, hUnion,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport hx]
      rfl
    have hSum_η : ∑ j ∈ F.attach, η j = convolveFullTest f ρ hρb (fun _ _ _ _ => mem_univ _) - (mass f) • p_out := by
      dsimp only [η]
      rw [Finset.sum_sub_distrib,
        sum_convolveCellTest_eq_full f ρ hρb (fun _ _ _ _ => mem_univ _) hCm hCsub hDisj hUnion,
        ← Finset.sum_smul, hSum_c]
    have hDiff_sum : ∀ x : Ω, S_est (Z x) - h x (convolveFullTest f ρ hρb (fun _ _ _ _ => mem_univ _) - (mass f) • p_out) =
        ∑ j ∈ F.attach, (-(h x (η j) - m_fn N_out ((Z x j.1 N_out).map (translate (-z j.1))) (η_sh j))) := by
      intro x
      rw [← hSum_η, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hSum_L2 := l2_finset_sum_le (s := F.attach)
      (g := fun j x => -(h x (η j) - m_fn N_out ((Z x j.1 N_out).map (translate (-z j.1))) (η_sh j)))
      (b := fun j => (2 * ∫ x in C j.1, |f x|) * Real.sqrt M_var)
      (fun j _ => mul_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ => abs_nonneg _)) (Real.sqrt_nonneg _))
      (fun j _ => by
        have hm1 : AEMeasurable (fun x => h x (η j)) P := (measurable_distOn_apply (η j)).comp_aemeasurable hs.2.2.2.1.1
        have hm2 : AEMeasurable (fun x => m_fn N_out ((Z x j.1 N_out).map (translate (-z j.1))) (η_sh j)) P :=
          ((measurable_distOn_apply (η_sh j)).comp ((hm_fn_m N_out).comp
            ((N61_1.measurable_cmap (N5_2.continuous_translate (-z j.1))).comp
              ((measurable_pi_apply N_out).comp (measurable_pi_apply j.1))))).comp_aemeasurable hZ_aem
        exact (hm1.sub hm2).neg.aestronglyMeasurable)
      (fun j hj => by simpa only [neg_sq] using hCell_L2 j hj)
    have hB_sum : ∑ j ∈ F.attach, (2 * ∫ x in C j.1, |f x|) * Real.sqrt M_var = (2 * ∫ x, |f x|) * Real.sqrt M_var := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_attach F (fun j => ∫ x in C j, |f x|)]
      have hint_abs : ∀ j ∈ F, IntegrableOn (fun x => |f x|) (C j) := fun j _ =>
        (f.continuous.abs.integrable_of_hasCompactSupport f.hasCompactSupport.abs).integrableOn
      rw [← integral_biUnion_finset F hCm hDisj hint_abs, hUnion,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]]
    refine ⟨ρ, hρ0, hρM, hρb, p_out, hpM, S_est, N_out, hS_est_m,
      by simpa only [← hDiff_sum] using hSum_L2.1, ?_, ?_⟩
    · have hle := hSum_L2.2
      rw [hB_sum, mul_pow, Real.sq_sqrt hM_var] at hle
      simpa only [← hDiff_sum] using hle
    · -- Reference ray `j = 0` circular `L²` bound when `resonant p.r ((mass f) • p_out)`!
      intro hres
      let φ_out : PlaneTest := (mass f) • p_out
      let φ_sh : PlaneTest := pullTranslateTest (z 0) rfl φ_out
      have hres_sh : resonant p.r φ_sh := by
        have hm_eq : mass φ_sh = mass φ_out := by
          unfold mass φ_sh pullTranslateTest; exact integral_add_right_eq_self _ (z 0)
        simpa [resonant, hm_eq] using hres
      have hcov_ent0 : ∀ᵐ q ∂entrance p,
          greenCov (q.1.outside (q.1.exitTime (exhauster ⊤ N_out))) φ_sh φ_sh ≤ (mass f) ^ 2 * M_var := by
        filter_upwards [hcont_ent] with q ⟨hcq, hgq⟩
        set tN := q.1.exitTime (exhauster ⊤ N_out)
        have hφ_ann : tsupport (φ_sh : ℂ → ℝ) ⊆ {w : ℂ | ‖w - (-z 0)‖ ∈ Ioo R_in R_out} := by
          change tsupport (fun u : ℂ => mass f * p_out (u + z 0)) ⊆ _
          refine (tsupport_smul_subset_right _ _).trans ?_
          rw [tsupport_comp_add_right]
          intro w hw; simpa [sub_neg_eq_add] using hp_ann hw
        have hcov0 := plane_greenCov_annulus_le hgq tN φ_sh (hM_z.trans hRin_gt) hφ_ann
          (hOuter_cross 0 (Finset.mem_insert_self 0 F) q.1 hcq hgq)
        have heq_w : ∫ w, (φ_sh w * ‖w - (-z 0)‖) ^ 2 = (mass f) ^ 2 * ∫ w, (p_out w * ‖w‖) ^ 2 := by
          have h1 : (fun w : ℂ => (φ_sh w * ‖w - (-z 0)‖) ^ 2) =
              fun w => (mass f) ^ 2 * (p_out (w + z 0) * ‖w + z 0‖) ^ 2 := by
            funext w; change (mass f * p_out (w + z 0) * ‖w - (-z 0)‖) ^ 2 = _; rw [sub_neg_eq_add]; ring
          rw [h1, integral_const_mul, integral_add_right_eq_self]
        rw [heq_w] at hcov0
        refine hcov0.trans ?_
        dsimp [M_var]
        have h1 := mul_le_mul_of_nonneg_left (by simpa [Nat.cast_succ] using hpQ) (by positivity : 0 ≤ (2 * π) ^ 3 * (mass f) ^ 2)
        linarith
      have hcirc_ent := hm_fn_res N_out φ_sh ((mass f) ^ 2 * M_var) hres_sh (mul_nonneg (sq_nonneg _) hM_var) hcov_ent0
      -- Pull back along `he_law 0`! Notice `(reduceField p.r (moveField ⊤ (z 0) (θ * p.σ) (h x))).character φ_sh = cis (h x φ_out + mass f * (θ * p.σ))`!
      have hchar_eq : ∀ x : Ω,
          ‖cis (h x φ_out) - cis (m_fn N_out ((e_seq 0 x).exitPath (exhauster ⊤ N_out)) φ_sh - mass f * (θ * p.σ))‖ =
          ‖(reduceField p.r (moveField ⊤ (z 0) (θ * p.σ) (h x))).character φ_sh -
            cis (m_fn N_out ((e_seq 0 x).exitPath (exhauster ⊤ N_out)) φ_sh)‖ := fun x => by
        rw [N21_2.character_reduce_window hr_pos N21_2.mass_entrancePlaneAnchor hres_sh]
        have hmv := eval_eq_moveField_sub (z 0) (θ * p.σ)
          (rfl : points (⊤ : Window) = (· + z 0) ⁻¹' points (⊤ : Window)) (h x) φ_out
        have hmass_φ : mass φ_out = mass f := by
          unfold mass φ_out; change ∫ w, mass f * p_out w = mass f
          rw [integral_const_mul, show ∫ w, p_out w = 1 from hpM, mul_one]
        rw [hmass_φ] at hmv
        have h1 : moveField ⊤ (z 0) (θ * p.σ) (h x) φ_sh = h x φ_out + θ * p.σ * mass f := by linarith
        rw [h1]
        have hfac : cis (h x φ_out + θ * p.σ * mass f) - cis (m_fn N_out ((e_seq 0 x).exitPath (exhauster ⊤ N_out)) φ_sh) =
            cis (mass f * (θ * p.σ)) * (cis (h x φ_out) -
              cis (m_fn N_out ((e_seq 0 x).exitPath (exhauster ⊤ N_out)) φ_sh - mass f * (θ * p.σ))) := by
          rw [mul_sub, ← N21_2.cis_add, ← N21_2.cis_add]
          congr 2 <;> ring
        rw [hfac, norm_mul, norm_cis, one_mul]
      have hpath_ent_aem : AEMeasurable (fun q : PlanePair p => q.1.exitPath (exhauster ⊤ N_out)) (entrance p) := by
        have hτ_aem := aemeasurable_exitTime measurable_fst (hcont_ent.mono fun _ h => h.1) (exhauster ⊤ N_out)
        refine (measurable_prefixRead.comp_aemeasurable (hτ_aem.prodMk measurable_fst.aemeasurable)).congr ?_
        filter_upwards [hcont_ent] with q hq
        exact prefixRead_eq (prefixRegular_of_cont hq.1 (hq.2 0).1)
      let G_ent : PlanePair p → ℝ := fun q =>
        ‖q.2.character φ_sh - cis (m_fn N_out (hpath_ent_aem.mk _ q) φ_sh)‖ ^ 2
      have hG_ent_m : Measurable G_ent :=
        (((N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply φ_sh).comp (hrep_m.comp measurable_snd))).sub
          (N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply φ_sh).comp ((hm_fn_m N_out).comp hpath_ent_aem.measurable_mk)))).norm.pow_const 2)
      have hG_ent_ae : (fun q : PlanePair p => ‖q.2.character φ_sh - cis (m_fn N_out (q.1.exitPath (exhauster ⊤ N_out)) φ_sh)‖ ^ 2) =ᵐ[entrance p] G_ent := by
        filter_upwards [hpath_ent_aem.ae_eq_mk] with q hq; dsimp [G_ent]; rw [← hq]
      let Φ_0 : Ω → PlanePair p := fun x => (e_seq 0 x, reduceField p.r (moveField ⊤ (z 0) (θ * p.σ) (h x)))
      have hG_P_int : Integrable (G_ent ∘ Φ_0) P :=
        (integrable_map_measure hG_ent_m.aestronglyMeasurable (he_law 0).1).1 ((he_law 0).2.symm ▸ hcirc_ent.1.congr hG_ent_ae)
      have hG_P_eq : ∫ x, G_ent (Φ_0 x) ∂P = ∫ q, G_ent q ∂entrance p := by
        rw [← (he_law 0).2, integral_map (he_law 0).1 hG_ent_m.aestronglyMeasurable]
      have hG_P_ae : (G_ent ∘ Φ_0) =ᵐ[P] fun x =>
          ‖cis (h x φ_out) - cis (m_fn N_out ((Z x 0 N_out).map (translate (-z 0))) φ_sh - mass f * (θ * p.σ))‖ ^ 2 := by
        have hmk_P := ae_of_ae_map (he_law 0).1 ((he_law 0).2.symm ▸ hpath_ent_aem.ae_eq_mk)
        filter_upwards [hmk_P, hZ_eq_e 0 N_out] with x hmk hZe
        dsimp only [Function.comp_apply, G_ent, Φ_0]
        rw [← hmk, hZe, ← hchar_eq x]
      exact ⟨hG_P_int.congr hG_P_ae, by rw [← integral_congr_ae hG_P_ae, hG_P_eq, ← integral_congr_ae hG_ent_ae]; exact hcirc_ent.2⟩
  -- Step 3: Recover `h x f` for every mass-zero `f : PlaneTest`!
  have hRec_zero : ∀ f : PlaneTest, mass f = 0 → Recovers P Z (fun x => h x f) := by
    intro f hmf
    choose ρ hρ0 hρM hρb p_out _ S_est _ hSm hSint hSle _ using fun m => hApprox_block f m
    have hsub0 : ∀ m, convolveFullTest f (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _) - (mass f) • p_out m =
        convolveFullTest f (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _) := fun m => by rw [hmf, zero_smul, sub_zero]
    simp_rw [hsub0] at hSint hSle
    have hr_lim : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine recovers_real_of_l2_approx_tendsto hZ_aem
      (fun m => (measurable_distOn_apply _).comp_aemeasurable hs.2.2.2.1.1)
      (ae_of_all _ fun x => tendsto_convolveFull_eval f one_pos (fun _ _ _ _ => mem_univ _) ρ hρ0 hρM
        (fun m => 1 / ((m : ℝ) + 1)) (fun m => div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
        hr_lim hρb (h x))
      S_est hSm hSint ?_
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hSle ?_
    have h1 : Tendsto (fun m : ℕ => ((2 * ∫ x, |f x|) ^ 2 * (2 * π) ^ 3 * annulusC0) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1) |>.congr fun m => by push_cast; rfl
    exact h1.congr fun m => by ring
  -- Step 4: Recover `h x (unitTest ⊤)` via `f_unit := (2 * π / p.r) • unitTest ⊤` and `phaseInv p.r`!
  have hmass_u0 : mass (unitTest ⊤) = 1 :=
    N21_2.unitTest_mass_of_exists N21_2.entrancePlaneAnchor N21_2.mass_entrancePlaneAnchor
  let f_unit : PlaneTest := (2 * π / p.r) • unitTest ⊤
  have hmass_fu : mass f_unit = 2 * π / p.r := by
    unfold mass f_unit; change ∫ w, (2 * π / p.r) * unitTest ⊤ w = 2 * π / p.r
    rw [integral_const_mul, show ∫ w, unitTest ⊤ w = 1 from hmass_u0, mul_one]
  have hRec_u0 : Recovers P Z (fun x => h x (unitTest ⊤)) := by
    choose ρ hρ0 hρM hρb p_out hpM S_est N_out hSm hSint hSle hRes_block using fun m => hApprox_block f_unit m
    let T_est : ℕ → (ℕ → OpenPath) → ℝ := fun m zpath =>
      m_fn (N_out m) ((zpath 0 (N_out m)).map (translate (-z 0)))
        (pullTranslateTest (z 0) rfl ((mass f_unit) • p_out m)) - (mass f_unit) * (θ * p.σ)
    have hTm : ∀ m, Measurable (T_est m) := fun m =>
      ((measurable_distOn_apply _).comp ((hm_fn_m (N_out m)).comp
        ((N61_1.measurable_cmap (N5_2.continuous_translate (-z 0))).comp
          ((measurable_pi_apply (N_out m)).comp (measurable_pi_apply 0))))).sub measurable_const
    let C_est : ℕ → (ℕ → OpenPath) → ℂ := fun m zpath => cis (S_est m zpath + T_est m zpath)
    have hCm : ∀ m, Measurable (C_est m) := fun m =>
      N21_2.continuous_cis.measurable.comp ((hSm m).add (hTm m))
    have hres_out : ∀ m, resonant p.r ((mass f_unit) • p_out m) := fun m =>
      ⟨1, by
        unfold mass; change p.r * ∫ w, mass f_unit * p_out m w = 2 * π * (1 : ℤ)
        rw [integral_const_mul, show ∫ w, p_out m w = 1 from hpM m, mul_one, hmass_fu]
        field_simp [hr_pos.ne']⟩
    -- Bound `∫ ‖C_est m (Z x) - cis (h x (f_unit * ρ m))‖^2 ∂P ≤ C_tot / (m + 1) → 0`!
    have hC_L2 : ∀ m, Integrable (fun x => ‖C_est m (Z x) - cis (h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _)))‖ ^ 2) P ∧
        ∫ x, ‖C_est m (Z x) - cis (h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _)))‖ ^ 2 ∂P ≤
          (2 * (2 * ∫ x, |f_unit x|) ^ 2 + 2 * (mass f_unit) ^ 2) * ((2 * π) ^ 3 * (annulusC0 / ((m : ℝ) + 1))) := by
      intro m
      obtain ⟨hTint, hTle⟩ := hRes_block m (hres_out m)
      have hpt : ∀ x : Ω,
          ‖C_est m (Z x) - cis (h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _)))‖ ^ 2 ≤
          2 * (S_est m (Z x) - h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _) - (mass f_unit) • p_out m)) ^ 2 +
          2 * ‖cis (h x ((mass f_unit) • p_out m)) - cis (T_est m (Z x))‖ ^ 2 := by
        intro x
        set a := S_est m (Z x)
        set b_t := T_est m (Z x)
        set a' := h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _) - (mass f_unit) • p_out m)
        set b' := h x ((mass f_unit) • p_out m)
        have hsum_ab : a' + b' = h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _)) := by
          dsimp [a', b']; rw [← map_add, sub_add_cancel]
        rw [← hsum_ab]
        change ‖cis (a + b_t) - cis (a' + b')‖ ^ 2 ≤ 2 * (a - a') ^ 2 + 2 * ‖cis b' - cis b_t‖ ^ 2
        have htri : ‖cis (a + b_t) - cis (a' + b')‖ ≤ ‖cis a - cis a'‖ + ‖cis b' - cis b_t‖ := by
          have h1 : cis (a + b_t) - cis (a' + b') = (cis a - cis a') * cis b_t + cis a' * (cis b_t - cis b') := by
            rw [N21_2.cis_add, N21_2.cis_add]; ring
          rw [h1]
          calc ‖(cis a - cis a') * cis b_t + cis a' * (cis b_t - cis b')‖
              ≤ ‖(cis a - cis a') * cis b_t‖ + ‖cis a' * (cis b_t - cis b')‖ := norm_add_le _ _
            _ = ‖cis a - cis a'‖ + ‖cis b' - cis b_t‖ := by
                rw [norm_mul, norm_cis, mul_one, norm_mul, norm_cis, one_mul, norm_sub_rev]
        have hcis_lip : ‖cis a - cis a'‖ ≤ |a - a'| := by
          have h1 : cis a - cis a' = cis a' * (cis (a - a') - 1) := by
            rw [mul_sub, mul_one, ← N21_2.cis_add]; congr 2; ring
          rw [h1, norm_mul, norm_cis, one_mul]
          -- `‖exp (i θ) - 1‖ ≤ |θ|` via mean value theorem on `t ↦ cis t` (`‖deriv cis‖ = 1`)!
          have hmv : ‖cis (a - a') - cis 0‖ ≤ 1 * ‖(a - a') - 0‖ := by
            refine Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => ?_) (fun t _ => ?_) convex_univ (mem_univ _) (mem_univ _)
            · exact ((hasDerivAt_id t).ofReal_comp.mul_const I).cexp.differentiableAt
            · have hd : deriv cis t = cis t * I := by
                have := ((hasDerivAt_id t).ofReal_comp.mul_const I).cexp
                simpa only [one_mul] using this.deriv
              rw [hd, norm_mul, norm_cis, Complex.norm_I, mul_one]
          simpa [cis] using hmv
        have hle2 : ‖cis (a + b_t) - cis (a' + b')‖ ≤ |a - a'| + ‖cis b' - cis b_t‖ :=
          htri.trans (add_le_add_right hcis_lip _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle2 2
        nlinarith [sq_nonneg (|a - a'| - ‖cis b' - cis b_t‖), sq_abs (a - a')]
      have hInt_C : Integrable (fun x => ‖C_est m (Z x) - cis (h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _)))‖ ^ 2) P :=
        Integrable.of_bound
          ((((hCm m).comp_aemeasurable hZ_aem).sub
            (N21_2.continuous_cis.measurable.comp_aemeasurable
              ((measurable_distOn_apply _).comp_aemeasurable hs.2.2.2.1.1))).norm.pow_const 2).aestronglyMeasurable
          4 (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h2 : ‖C_est m (Z x) - cis (h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _)))‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by rw [show ‖C_est m (Z x)‖ = 1 from norm_cis _, norm_cis]; norm_num)
            nlinarith [norm_nonneg (C_est m (Z x) - cis (h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _))))])
      refine ⟨hInt_C, ?_⟩
      have hdom_int := (hSint m |>.const_mul 2).add (hTint.const_mul 2)
      calc ∫ x, ‖C_est m (Z x) - cis (h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _)))‖ ^ 2 ∂P
          ≤ ∫ x, (2 * (S_est m (Z x) - h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _) - (mass f_unit) • p_out m)) ^ 2 +
              2 * ‖cis (h x ((mass f_unit) • p_out m)) - cis (T_est m (Z x))‖ ^ 2) ∂P :=
            integral_mono hInt_C hdom_int hpt
        _ = 2 * ∫ x, (S_est m (Z x) - h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _) - (mass f_unit) • p_out m)) ^ 2 ∂P +
              2 * ∫ x, ‖cis (h x ((mass f_unit) • p_out m)) - cis (T_est m (Z x))‖ ^ 2 ∂P := by
            rw [integral_add (hSint m |>.const_mul 2) (hTint.const_mul 2), integral_const_mul, integral_const_mul]
        _ ≤ _ := by linarith [hSle m, hTle]
    -- Apply real/imaginary `recovers_real_of_l2_approx_tendsto` to recover `cis (h x f_unit)`!
    have hr_lim : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcis_lim : ∀ x : Ω, Tendsto (fun m => cis (h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _))))
        atTop (𝓝 (cis (h x f_unit))) := fun x =>
      N21_2.continuous_cis.continuousAt.tendsto.comp
        (tendsto_convolveFull_eval f_unit one_pos (fun _ _ _ _ => mem_univ _) ρ hρ0 hρM
          (fun m => 1 / ((m : ℝ) + 1)) (fun m => div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
          hr_lim hρb (h x))
    have hL2_zero : Tendsto (fun m => ∫ x, ‖C_est m (Z x) - cis (h x (convolveFullTest f_unit (ρ m) (hρb m) (fun _ _ _ _ => mem_univ _)))‖ ^ 2 ∂P) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m => (hC_L2 m).2) ?_
      have h1 : Tendsto (fun m : ℕ => ((2 * (2 * ∫ x, |f_unit x|) ^ 2 + 2 * (mass f_unit) ^ 2) * (2 * π) ^ 3 * annulusC0) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1) |>.congr fun m => by push_cast; rfl
      exact h1.congr fun m => by ring
    have hRec_Re : Recovers P Z (fun x => (cis (h x f_unit)).re) :=
      recovers_real_of_l2_approx_tendsto hZ_aem
        (fun m => Complex.continuous_re.measurable.comp_aemeasurable
          (N21_2.continuous_cis.measurable.comp_aemeasurable ((measurable_distOn_apply _).comp_aemeasurable hs.2.2.2.1.1)))
        (ae_of_all _ fun x => (Complex.continuous_re.tendsto _).comp (hcis_lim x))
        (fun m zpath => (C_est m zpath).re) (fun m => Complex.continuous_re.measurable.comp (hCm m))
        (fun m => (hC_L2 m).1.mono'
          (((Complex.continuous_re.measurable.comp (hCm m)).comp_aemeasurable hZ_aem |>.sub
            (Complex.continuous_re.measurable.comp_aemeasurable
              (N21_2.continuous_cis.measurable.comp_aemeasurable ((measurable_distOn_apply _).comp_aemeasurable hs.2.2.2.1.1)))).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.sub_re]
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2))
        (squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m =>
          integral_mono ((hC_L2 m).1.mono'
            (((Complex.continuous_re.measurable.comp (hCm m)).comp_aemeasurable hZ_aem |>.sub
              (Complex.continuous_re.measurable.comp_aemeasurable
                (N21_2.continuous_cis.measurable.comp_aemeasurable ((measurable_distOn_apply _).comp_aemeasurable hs.2.2.2.1.1)))).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.sub_re]
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2))
            (hC_L2 m).1 fun x => by
              rw [← Complex.sub_re]
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) hL2_zero)
    have hRec_Im : Recovers P Z (fun x => (cis (h x f_unit)).im) :=
      recovers_real_of_l2_approx_tendsto hZ_aem
        (fun m => Complex.continuous_im.measurable.comp_aemeasurable
          (N21_2.continuous_cis.measurable.comp_aemeasurable ((measurable_distOn_apply _).comp_aemeasurable hs.2.2.2.1.1)))
        (ae_of_all _ fun x => (Complex.continuous_im.tendsto _).comp (hcis_lim x))
        (fun m zpath => (C_est m zpath).im) (fun m => Complex.continuous_im.measurable.comp (hCm m))
        (fun m => (hC_L2 m).1.mono'
          (((Complex.continuous_im.measurable.comp (hCm m)).comp_aemeasurable hZ_aem |>.sub
            (Complex.continuous_im.measurable.comp_aemeasurable
              (N21_2.continuous_cis.measurable.comp_aemeasurable ((measurable_distOn_apply _).comp_aemeasurable hs.2.2.2.1.1)))).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.sub_im]
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2))
        (squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m =>
          integral_mono ((hC_L2 m).1.mono'
            (((Complex.continuous_im.measurable.comp (hCm m)).comp_aemeasurable hZ_aem |>.sub
              (Complex.continuous_im.measurable.comp_aemeasurable
                (N21_2.continuous_cis.measurable.comp_aemeasurable ((measurable_distOn_apply _).comp_aemeasurable hs.2.2.2.1.1)))).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.sub_im]
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2))
            (hC_L2 m).1 fun x => by
              rw [← Complex.sub_im]
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2) hL2_zero)
    obtain ⟨_, gR, hgRm, hgRae⟩ := hRec_Re
    obtain ⟨_, gI, hgIm, hgIae⟩ := hRec_Im
    -- Since `HasLawOn P h (b.gauge.planeLaw ⊤)`, `h x (unitTest ⊤) ∈ Ico 0 p.r` `P`-a.e.!
    have hu0_range : ∀ᵐ x ∂P, h x (unitTest ⊤) ∈ Ico 0 p.r := by
      have hlaw_h := hs.2.2.2.1
      have hlaw_eq : b.law = (wpField p.r).map (fun g => (reduceField p.r (restrictField ⊤ g.rep)).rep) := by
        unfold Background.law Gauge.planeLaw Gauge.localize Gauge.pin
        simp [hgauge]
      have hmem_wp : ∀ᵐ g ∂wpField p.r,
          ((reduceField p.r (restrictField ⊤ g.rep)).rep) (unitTest ⊤) ∈ Ico 0 p.r :=
        ae_of_all _ fun g => (N21_2.rep_spec_window hr_pos N21_2.mass_entrancePlaneAnchor _).2
      have hmeas_loc : Measurable (fun g : WPField p.r => (reduceField p.r (restrictField ⊤ g.rep)).rep) := by
        have hEq_id : (fun g : WPField p.r => (reduceField p.r (restrictField ⊤ g.rep)).rep) = fun g => g.rep := by
          funext g
          have hr_top : restrictField ⊤ g.rep = g.rep := by
            ext φ
            rw [N2_3R.restrictField_apply le_rfl, N2_3R.asTest_eq le_rfl]
            congr 1; ext z; simp [N2_3R.incl, TestFunction.monoCLM_apply]
          rw [hr_top, (N21_2.rep_spec_window hr_pos N21_2.mass_entrancePlaneAnchor g).1]
        rw [hEq_id]; exact hrep_m
      have hmem_law : ∀ᵐ f_fld ∂b.law, f_fld (unitTest ⊤) ∈ Ico 0 p.r := by
        rw [hlaw_eq]
        exact (ae_map_iff hmeas_loc.aemeasurable
          (measurableSet_Ico.preimage (measurable_distOn_apply (unitTest ⊤)))).2 hmem_wp
      exact ae_of_ae_map hlaw_h.1 (hlaw_h.2.symm ▸ hmem_law)
    let g_u0 : (ℕ → OpenPath) → ℝ := fun zpath => phaseInv p.r ⟨gR zpath, gI zpath⟩
    have hg_u0_m : Measurable g_u0 :=
      (measurable_phaseInv p.r).comp
        (((Complex.measurable_ofReal.comp hgRm).add ((Complex.measurable_ofReal.comp hgIm).mul_const I)) |> fun hm => by
          convert hm using 1; funext zpath; exact (Complex.re_add_im ⟨gR zpath, gI zpath⟩).symm)
    refine ⟨hZ_aem, g_u0, hg_u0_m, ?_⟩
    filter_upwards [hgRae, hgIae, hu0_range] with x h1 h2 h3
    dsimp only [g_u0]
    have hcmpx : (⟨gR (Z x), gI (Z x)⟩ : ℂ) = cis ((2 * π / p.r) * h x (unitTest ⊤)) := by
      have hfu : h x f_unit = (2 * π / p.r) * h x (unitTest ⊤) := by
        change h x ((2 * π / p.r) • unitTest ⊤) = _; rw [map_smul, smul_eq_mul]
      rw [← hfu]
      exact Complex.ext h1 h2
    rw [hcmpx]
    exact phaseInv_cis hr_pos h3
  -- Step 5: Assemble `comb ⊤ c = (comb ⊤ c - mass (comb ⊤ c) • unitTest ⊤) + mass (comb ⊤ c) • unitTest ⊤`
  -- across all `c : CoordJ` via `LQGMetric.pairJInv ⊤`!
  obtain ⟨_, g_u0, hg_u0_m, hg_u0_ae⟩ := hRec_u0
  have hRec_c : ∀ c : CoordJ, Recovers P Z (fun x => h x (LQGMetric.comb ⊤ c)) := by
    intro c
    let φ₀ : PlaneTest := LQGMetric.comb ⊤ c - (mass (LQGMetric.comb ⊤ c)) • unitTest ⊤
    have hmass0 : mass φ₀ = 0 := by
      unfold mass φ₀
      change ∫ w, (LQGMetric.comb ⊤ c w - mass (LQGMetric.comb ⊤ c) * unitTest ⊤ w) = 0
      rw [integral_sub ((LQGMetric.comb ⊤ c).continuous.integrable_of_hasCompactSupport (LQGMetric.comb ⊤ c).hasCompactSupport)
        (((unitTest ⊤).continuous.integrable_of_hasCompactSupport (unitTest ⊤).hasCompactSupport).const_mul _),
        integral_const_mul]
      change mass (LQGMetric.comb ⊤ c) - mass (LQGMetric.comb ⊤ c) * mass (unitTest ⊤) = 0
      rw [hmass_u0]; ring
    obtain ⟨_, g0, hg0m, hg0ae⟩ := hRec_zero φ₀ hmass0
    refine ⟨hZ_aem, fun zpath => g0 zpath + mass (LQGMetric.comb ⊤ c) * g_u0 zpath,
      hg0m.add (measurable_const.mul hg_u0_m), ?_⟩
    filter_upwards [hg0ae, hg_u0_ae] with x h1 h2
    rw [h1, h2]
    dsimp only [φ₀]
    rw [map_sub, map_smul, smul_eq_mul]; ring
  choose _ R_c hR_c_m hR_c_ae using hRec_c
  let R : (ℕ → OpenPath) → PlaneField := fun zpath => LQGMetric.pairJInv ⊤ (fun c => R_c c zpath)
  have hR_m : Measurable R :=
    (LQGMetric.measurable_pairJInv ⊤).comp (measurable_pi_lambda _ hR_c_m)
  refine ⟨hZ_aem, R, hR_m, ?_⟩
  filter_upwards [ae_all_iff.2 hR_c_ae] with x hx
  dsimp only [R]
  have hfun : (fun c => R_c c (Z x)) = LQGMetric.pairJ ⊤ (h x) := funext hx
  rw [hfun, LQGMetric.pairJInv_pairJ]

end IGBlueprint.Lib.N26_3
