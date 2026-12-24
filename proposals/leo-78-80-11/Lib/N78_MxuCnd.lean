import IGBlueprint.Lib.N78_MxuStp
import IGBlueprint.Lib.N78_KmvGau

/-!
# Node 78.1, `StopStep`: the conditional law of the field at a head

`Halt`: the curve `Z` is the path stopped at a finite time where the stops end, or the whole path. `ball_head`, `green_head`, `far_head`: the statements
`cond_ball`, `cond_green`, `cond_far` of the prefix `N78_Kmv` for such a curve in place of the path stopped at a closed set. The proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mxu

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 InteractingSLE.WangWu IGBlueprint.Lib.N78_Kmi IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5CompactMeanLimit IGBlueprint.Lib.N4_5MeanAtTime
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N18_1Fin (toClose MeanConv exists_compact_mean_limit)

local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- `Z` is the path stopped at a finite time, the end of the stops, or the whole path. -/
def Halt (X : Ω → Stage) (Z : Ω → Curve) (R τ : ℕ → Ω → ℝ≥0∞) (ω : Ω) : Prop :=
  (∃ T : ℝ≥0, (T : ℝ≥0∞) < (X ω).life ∧ Z ω = (RootData.stopped (X ω) T).path ∧ ∀ᶠ n in atTop, τ n ω = T) ∨
    (Z ω = (X ω).path ∧ ∀ n, τ n ω = R n ω)

/-- **The conditional mean given the head**, on compact connected sets off it: the proof of `N78_Kmv.cond_ball`. -/
theorem ball_head (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h) (hfa : ∀ᵐ ω ∂P, Facts w (X ω))
    (hrun : ∀ᵐ ω ∂P, IsRunOf w (X ω).path (X ω)) (hM : ∀ᵐ ω ∂P, MeanConv k w (X ω)) (r : RecordedDrive w X)
    {Z : Ω → Curve} {R τ : ℕ → Ω → ℝ≥0∞}
    (hR : ∀ n, IsStoppingTime (driveInfo P w X r) (R n)) (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hRm : ∀ n, R n ≤ R (n + 1)) (hτm : ∀ n, τ n ≤ τ (n + 1)) (hle : τ ≤ R)
    (hRl : ∀ n, ∀ᵐ ω ∂P, R n ω < (X ω).life) (hRt : ∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life))
    (hcase : ∀ᵐ ω ∂P, Halt X Z R τ ω)
    (Φ : HTest) {K : Set ℂ} (hKc : IsCompact K) (hKp : IsPreconnected K) (hKH : K ⊆ QH) {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    (hΦ : tsupport Φ ⊆ K) : ∀ᵐ ω ∂P, K ⊆ offTr (Z ω) →
      P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace] ω = ∫ z, flowMean k w (Z ω) z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  have hτl : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life := fun n => (hRl n).mono fun ω hω => (hle n ω).trans_lt hω
  filter_upwards [hfa, hrun, hM, ae_all_iff.2 hRl, hcase, no_visit hC hR hτ hRm hτm hle Φ,
    swallowed hk hw hC hfa r hR hτ hRm hτm hle hRl hRt Φ hKc hKp hKH hz₀ hΦ,
    ball_end hk hw hC hfa hrun hM r hR hRm hRl hRt Φ hKc hKp hKH hz₀ hΦ,
    ae_all_iff.2 fun n => N4_5ZN.condExp_stop hC hk hw.1 r (hτ n) (hτl n) Φ,
    tendsto_ae_condExp (μ := P) (ℱ := stopFilt hτ hτm) (fun ω => h ω Φ)]
    with ω hF hr hM hRl hcase hno hsw hend hst hlim hKT
  rcases hcase with ⟨T, hT, he, hev⟩ | ⟨he, hfree⟩
  · rw [he] at hKT ⊢
    have hKo : K ⊆ offAt (X ω) T := hKT.trans (trace_stop hF hT).subset
    by_cases h₀ : z₀ ∈ QuantumZipper.fwdHull (drv (X ω)) T
    · obtain ⟨N, hN⟩ := hev.exists
      have h1 := hsw N (by rw [hN]; exact hKo) (by rw [hN, ENNReal.toNNReal_coe]; exact h₀)
      rw [h1, hend (off_whole hF hT hKp hKo hz₀ h₀)]
      exact pair_congr hΦ fun z hz => (flow_same hF hr hM hT (hKo hz) (conn_closed hF hT hKp hKo hz₀ h₀ hz)).symm
    · have hop : ∀ z ∈ K, z ∉ QuantumZipper.fwdHull (drv (X ω)) T := fun z hz => conn_open hF hT hKp hKo hz₀ h₀ hz
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev] with n hn
      have h1 := hst n
      rw [hn, ENNReal.toNNReal_coe] at h1
      refine Eq.trans ?_ (h1 (Set.disjoint_left.2 fun z hz => hop z (hΦ hz))).symm
      exact pair_congr hΦ fun z hz => flowMean_open hF hr hT (hKH hz) (hop z hz)
  · rw [he] at hKT ⊢
    rw [hno hfree, hend hKT]

/-- **Given the past up to the visit the field is Gaussian** with the variance of the complement of the head: the proof of `N78_Kmv.cond_green`. -/
theorem green_head (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h) (hfa : ∀ᵐ ω ∂P, Facts w (X ω))
    (r : RecordedDrive w X) {Z : Ω → Curve} {R τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n)) (hRm : Monotone R) (hτm : ∀ n, τ n ≤ τ (n + 1)) (hle : τ ≤ R)
    (hRl : ∀ n, ∀ᵐ ω ∂P, R n ω < (X ω).life) (hRt : ∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life))
    (hcase : ∀ᵐ ω ∂P, Halt X Z R τ ω) (hh : Measurable h) (Φ : HTest) :
    P[fun ω => cis (h ω Φ) | ⨆ n, (hτ n).measurableSpace] =ᵐ[P]
      fun ω => charGaussian ((P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace]) ω)
        (greenCov (offTr (Z ω)) Φ Φ) := by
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
      ae_all_iff.2 fun n => N4_5T.condExp_master hC (hτ n) (hτl n) (hM n) (hc n) Φ, hfa, ae_all_iff.2 hRl, hRt, hcase]
      with ω a b hF hRl hRt hcase
    refine ⟨a.congr b, ?_⟩
    rcases hcase with ⟨T, hT, he, hev⟩ | ⟨he, hfree⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      rw [hn, he, trace_stop hF hT]
    · rw [he]
      refine (N4_5Q.traceCov (X ω) hF.gen (fun n => R n ω) (fun m n hmn => hRm hmn ω) hRl hRt Φ).congr fun n => ?_
      rw [hfree n]

/-- **Tests off the head**, with cells only (the proof of `N78_Kmv.cond_far`): the conditional mean given the past up to the visit is the mean under the law given the path. -/
theorem far_head (hk : 0 < k) (hw : w.ready) {G : MeasurableSpace Ω} {Z : Ω → Curve}
    {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ]
    (hlaw : μ.map Prod.fst = @Measure.map _ _ mΩ _ Z P) (hZ : @AEMeasurable _ _ _ mΩ Z P)
    (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (hi : ∀ ψ : HTest, @Integrable _ _ _ _ mΩ (fun ω => h ω ψ) P)
    (hball : ∀ (Φ : HTest) (K : Set ℂ), IsCompact K → IsPreconnected K → K ⊆ points hWin → K.Nonempty → tsupport Φ ⊆ K →
      ∀ᵐ ω ∂P, K ⊆ (offTr (Z ω) : Set ℂ) → (P[fun ω => h ω Φ | G]) ω = ∫ z, flowMean k w (Z ω) z * Φ z)
    (hoff : ∀ (Φ : HTest) (K : Set ℂ), IsCompact K → IsPreconnected K → K ⊆ points hWin → K.Nonempty → tsupport Φ ⊆ K →
      ∀ᵐ c ∂μ.map Prod.fst, K ⊆ (offTr c : Set ℂ) → testMean μ Φ c = ∫ z, flowMean k w c z * Φ z)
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
    by_cases hne : (tsupport (pouTest ψ n j)).Nonempty
    · by_cases hH : pouCell n j ⊆ points hWin
      · have hs : tsupport (pouTest ψ n j) ⊆ pouCell n j := (tsupport_pouTest_subset ψ n j).trans inter_subset_right
        have ho := hoff (pouTest ψ n j) (pouCell n j) (cell_compact n j) (cell_convex n j).isPreconnected hH (hne.mono hs) hs
        rw [hlaw] at ho
        have ho' := ae_of_ae_map hZ ho
        filter_upwards [hball (pouTest ψ n j) (pouCell n j) (cell_compact n j) (cell_convex n j).isPreconnected hH (hne.mono hs) hs, ho']
          with ω a b hω
        rw [a (hω hne), b (hω hne)]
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

end IGBlueprint.Lib.N78_Mxu
