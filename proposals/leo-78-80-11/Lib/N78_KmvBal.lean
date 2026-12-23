import IGBlueprint.Lib.N78_KmvCnd

/-!
# Node 78.1, `flowMean`: `cond_ball`

On the event that a closed ball is off the stopped path `Z`, the conditional mean of a test in the ball, given the past up to the
visit, is the integral of the test against `flowMean k w Z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5CompactMeanLimit IGBlueprint.Lib.N4_5MeanAtTime
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N18_1Fin (toClose MeanConv exists_compact_mean_limit)

local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **At the end of the whole path**: `N18_1Fin.mean_ball` with any lifetime. -/
theorem ball_end (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h) (hfa : ∀ᵐ ω ∂P, Facts w (X ω))
    (hrun : ∀ᵐ ω ∂P, IsRunOf w (X ω).path (X ω)) (hM : ∀ᵐ ω ∂P, MeanConv k w (X ω)) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n)) (hmono : ∀ n, S n ≤ S (n + 1))
    (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life) (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    (Φ : HTest) {K : Set ℂ} (hKc : IsCompact K) (hKp : IsPreconnected K) (hK : K ⊆ QH) {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    (hΦ : tsupport Φ ⊆ K) : ∀ᵐ ω ∂P, K ⊆ offTr (X ω).path →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω = ∫ z, flowMean k w (X ω).path z * Φ z := by
  obtain ⟨τ, -, hτ, hlim⟩ := exists_compact_mean_limit hk hw hC
    (hfa.mono fun ω h => ⟨h.frozen, h.gen⟩) r hS hmono hSl hSt Φ hKc hKp hK hz₀ hΦ
  filter_upwards [hfa, hrun, hM, hτ, hlim, ae_all_iff.2 hSl, hSt] with ω hf hr hM hτ hlim hSl hSt hKT
  have hl : 0 < (X ω).life := bot_le.trans_lt (hSl 0)
  let u : ℕ → ℝ≥0∞ := fun n => if closing (X ω) z₀ < (X ω).life then τ n ω else S n ω
  have hu : (∀ n, u n < closing (X ω) z₀) ∧ Tendsto u atTop (𝓝 (closing (X ω) z₀)) := by
    by_cases hc : closing (X ω) z₀ < (X ω).life
    · simp only [u, hc, ite_true]
      exact hτ
    · have he : closing (X ω) z₀ = (X ω).life := le_antisymm (min_le_left _ _) (not_lt.1 hc)
      simp only [u, hc, ite_false]
      rw [he]
      exact ⟨hSl, hSt⟩
  have hcoe (n : ℕ) : ((u n).toNNReal : ℝ≥0∞) = u n := ENNReal.coe_toNNReal (ne_top_of_lt (hu.1 n))
  have hut : Tendsto (fun n => (u n).toNNReal) atTop (toClose (X ω) z₀) := by
    refine tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
    · simpa only [Function.comp_def, hcoe] using hu.2
    · show ((u n).toNNReal : ℝ≥0∞) < _
      rw [hcoe]
      exact hu.1 n
  refine tendsto_nhds_unique (hlim hKT) (((conv_pair hf hr hl hM hKc hKp hKT hz₀ Φ hΦ).comp hut).congr fun n => ?_)
  have hn : ((u n).toNNReal : ℝ≥0∞) < closing (X ω) z₀ := by rw [hcoe]; exact hu.1 n
  exact (pairAtTime_eq hf.frozen hf.trans (hn.trans_le (min_le_left _ _)) Φ
    ((disjoint_hull hf.gen hKp hKT hz₀ hn).mono_left hΦ)).symm

theorem pair_congr {f g : ℂ → ℝ} {Φ : HTest} {K : Set ℂ} (hΦ : tsupport Φ ⊆ K) (h : ∀ z ∈ K, f z = g z) :
    ∫ z, f z * Φ z = ∫ z, g z * Φ z := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport Φ
  · simp only [h z (hΦ hz)]
  · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- **The conditional mean given the stopped path**, on compact connected sets off this path. -/
theorem cond_ball (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h) (hfa : ∀ᵐ ω ∂P, Facts w (X ω))
    (hrun : ∀ᵐ ω ∂P, IsRunOf w (X ω).path (X ω)) (hM : ∀ᵐ ω ∂P, MeanConv k w (X ω)) (r : RecordedDrive w X)
    {S : Set Sph} (hS : IsClosed S) {R τ : ℕ → Ω → ℝ≥0∞}
    (hR : ∀ n, IsStoppingTime (driveInfo P w X r) (R n)) (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hRm : ∀ n, R n ≤ R (n + 1)) (hτm : ∀ n, τ n ≤ τ (n + 1)) (hle : τ ≤ R)
    (hRl : ∀ n, ∀ᵐ ω ∂P, R n ω < (X ω).life) (hRt : ∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life))
    (hfree : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → pt ((X ω).η t) ∉ S) → ∀ n, τ n ω = R n ω)
    (hvis : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : ℝ≥0∞) < (X ω).life → (∀ t < T, pt ((X ω).η t) ∉ S) → pt ((X ω).η T) ∈ S →
      ∀ᶠ n in atTop, τ n ω = T)
    (Φ : HTest) {K : Set ℂ} (hKc : IsCompact K) (hKp : IsPreconnected K) (hKH : K ⊆ QH) {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    (hΦ : tsupport Φ ⊆ K) : ∀ᵐ ω ∂P, K ⊆ offTr ((X ω).path.through S) →
      P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace] ω = ∫ z, flowMean k w ((X ω).path.through S) z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  have hτl : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life := fun n => (hRl n).mono fun ω hω => (hle n ω).trans_lt hω
  filter_upwards [hfa, hrun, hM, ae_all_iff.2 hRl, hfree, hvis, no_visit hC hR hτ hRm hτm hle Φ,
    swallowed hk hw hC hfa r hR hτ hRm hτm hle hRl hRt Φ hKc hKp hKH hz₀ hΦ,
    ball_end hk hw hC hfa hrun hM r hR hRm hRl hRt Φ hKc hKp hKH hz₀ hΦ,
    ae_all_iff.2 fun n => N4_5ZN.condExp_stop hC hk hw.1 r (hτ n) (hτl n) Φ,
    tendsto_ae_condExp (μ := P) (ℱ := stopFilt hτ hτm) (fun ω => h ω Φ)]
    with ω hF hr hM hRl hfree hvis hno hsw hend hst hlim hKT
  rcases visit_cases' hF hS with ⟨T, hT, hb, hTS, he⟩ | ⟨hb, he⟩
  · rw [he] at hKT ⊢
    have hKo : K ⊆ offAt (X ω) T := hKT.trans (trace_stop hF hT).subset
    have hev := hvis T hT hb hTS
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
    rw [hno (hfree hb), hend hKT]

end IGBlueprint.Lib.N78_Kmv
