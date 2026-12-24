import IGBlueprint.Lib.N78_KmvPth
import IGBlueprint.Lib.N78_KmvStp
import IGBlueprint.Lib.N18_1FinChrLim

/-!
# Node 78.1, the named mean: the conditional mean given the stopped path

`cond_ball`: in a coupling with a legal word, let `Z` be the path stopped at the first visit of the closed set `S`. On the
event that a closed ball is off `Z`, the conditional mean of a test in the ball, given the past up to the visit, is the
integral of the test against `obsMean k w Z`. Three cases: no visit (`no_visit`, the conditional mean at the end of the
whole path); the ball is still open at the visit (the mean at the visit); the ball was swallowed before (`swallowed`, the
conditional mean does not change any more, so it is that at the end of the whole path).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5ZP
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_3Fin (Facts)

local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- Where the smaller stops agree with the larger ones, so do the conditional means at the end. -/
theorem no_visit (hC : SignedCoupling k w P F X B h) {r : RecordedDrive w X} {R τ : ℕ → Ω → ℝ≥0∞}
    (hR : ∀ n, IsStoppingTime (driveInfo P w X r) (R n)) (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hRm : ∀ n, R n ≤ R (n + 1)) (hτm : ∀ n, τ n ≤ τ (n + 1)) (hle : τ ≤ R) (Φ : HTest) :
    ∀ᵐ ω ∂P, (∀ n, τ n ω = R n ω) → P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace] ω =
      P[fun ω => h ω Φ | ⨆ n, (hR n).measurableSpace] ω := by
  have : IsProbabilityMeasure P := hC.1
  have h1 : ∀ n, ∀ᵐ ω ∂P, R n ω ≤ τ n ω → P[fun ω => h ω Φ | (hτ n).measurableSpace] ω =
      P[fun ω => h ω Φ | (hR n).measurableSpace] ω := fun n => by
    have e := condExp_min_stopping_time_ae_eq_restrict_le (μ := P) (f := fun ω => h ω Φ) (hR n) (hτ n)
    have hm : MeasurableSet {ω | R n ω ≤ τ n ω} :=
      (hR n).measurableSpace_le _ ((hR n).measurableSet_le_stopping_time (hτ n))
    have e2 : (fun ω => min (R n ω) (τ n ω)) = τ n := funext fun ω => min_eq_right (hle n ω)
    have e3 : ((hR n).min (hτ n)).measurableSpace = (hτ n).measurableSpace := by
      congr 1
    rw [e3] at e
    exact (ae_restrict_iff' hm).1 e
  filter_upwards [ae_all_iff.2 h1, tendsto_ae_condExp (μ := P) (ℱ := stopFilt hτ hτm) (fun ω => h ω Φ),
    tendsto_ae_condExp (μ := P) (ℱ := stopFilt hR hRm) (fun ω => h ω Φ)] with ω a b c hω
  exact tendsto_nhds_unique (b.congr fun n => a n (hω n).ge) c

/-- **A swallowed ball**: the conditional mean at the end of the smaller stops is that at the end of the larger ones, if the
smaller ones reach a time at which the compact connected set is swallowed and off the path. -/
theorem swallowed (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h)
    (hfa : ∀ᵐ ω ∂P, Facts w (X ω)) (r : RecordedDrive w X) {R τ : ℕ → Ω → ℝ≥0∞}
    (hR : ∀ n, IsStoppingTime (driveInfo P w X r) (R n)) (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hRm : ∀ n, R n ≤ R (n + 1)) (hτm : ∀ n, τ n ≤ τ (n + 1)) (hle : τ ≤ R)
    (hRl : ∀ n, ∀ᵐ ω ∂P, R n ω < (X ω).life) (hRt : ∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life))
    (Φ : HTest) {K : Set ℂ} (hK : IsCompact K) (hKp : IsPreconnected K) (hKH : K ⊆ QH) {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    (hΦ : tsupport Φ ⊆ K) :
    ∀ᵐ ω ∂P, ∀ m, K ⊆ offAt (X ω) (τ m ω) → z₀ ∈ QuantumZipper.fwdHull (drv (X ω)) ((τ m ω).toNNReal : ℝ) →
      P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace] ω = P[fun ω => h ω Φ | ⨆ n, (hR n).measurableSpace] ω := by
  have : IsProbabilityMeasure P := hC.1
  have hτl : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life := fun n => (hRl n).mono fun ω hω => (hle n ω).trans_lt hω
  obtain ⟨_, _, _, σ, hσ, _, _, hσae⟩ :=
    exists_close_stop hC (hfa.mono fun _ h => ⟨h.frozen, h.gen⟩) r hR hRm hRl hRt (hKH hz₀)
  choose A hAm hAe using fun m => exists_avoid_event hC r (hτ m) (hτl m) hK hKH
  let E : ℕ → Set Ω := fun m => {ω | σ ω ≤ τ m ω} ∩ A m
  have hE : ∀ m, MeasurableSet[(hτ m).measurableSpace] (E m) := fun m =>
    (hσ.measurableSet_stopping_time_le (hτ m)).inter (hAm m)
  have hgeo : ∀ m (t : Ω → ℝ≥0∞), (∀ᵐ ω ∂P, t ω < (X ω).life) → ∀ᵐ ω ∂P, ω ∈ E m → ∃ C : Set ℂ, IsOpen C ∧
      C ⊆ offAt (X ω) (t ω) ∧ closure C ∩ offAt (X ω) (τ m ω) ⊆ C ∧ tsupport Φ ⊆ C := fun m t ht => by
    filter_upwards [hAe m, hσae, hfa, hτl m, ht] with ω hA hσω hf hlm hlt hω
    have hdis := hA.1 hω.2
    have hKs : K ⊆ offAt (X ω) (τ m ω) := fun z hz => ⟨hKH hz, fun h' => Set.disjoint_left.1 hdis hz h'⟩
    have hzK : z₀ ∈ QuantumZipper.fwdHull (drv (X ω)) ((τ m ω).toNNReal : ℝ) := by
      refine ⟨hKH hz₀, ?_⟩
      have h1 : σ ω ≤ τ m ω := hω.1
      rw [hσω.1] at h1
      have h1 := (min_le_iff.1 h1).resolve_left (not_le.2 hlm)
      rwa [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt hlm)]
    obtain ⟨C, hCo, hCs, hCc, hKC⟩ := geo_comp hf.gen hf.frozen.1 hf.zero hlm hlt hKp hKs hz₀ hzK
    exact ⟨C, hCo, hCs, hCc, hΦ.trans hKC⟩
  have h1 : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace] ω =
      P[fun ω => h ω Φ | (hτ m).measurableSpace] ω := fun m =>
    N4_5T.condExp_end_frozen hC hk hw.1 r hτ hτm hτl Φ m (hE m) fun n _ => hgeo m _ (hτl n)
  have h2 : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → P[fun ω => h ω Φ | ⨆ n, (hR n).measurableSpace] ω =
      P[fun ω => h ω Φ | (hR m).measurableSpace] ω := fun m =>
    N4_5T.condExp_end_frozen hC hk hw.1 r hR hRm hRl Φ m ((hτ m).measurableSpace_mono (hR m) (hle m) _ (hE m))
      fun n _ => by
        filter_upwards [hgeo m _ (hRl n), hRl m] with ω hg hlm hω
        obtain ⟨C, hCo, hCs, hCc, hΦ⟩ := hg hω
        exact ⟨C, hCo, hCs, fun z hz => hCc ⟨hz.1, N4_5ZO.offAt_anti (hle m ω) (ne_top_of_lt hlm) hz.2⟩, hΦ⟩
  have h3 : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → P[fun ω => h ω Φ | (hR m).measurableSpace] ω =
      P[fun ω => h ω Φ | (hτ m).measurableSpace] ω := fun m => by
    obtain ⟨M, hM, hc⟩ := N4_5T.master_green hC hk hw.1 r (hτ m) (hτl m)
    obtain ⟨M', hM', hc'⟩ := N4_5T.master_green hC hk hw.1 r (hR m) (hRl m)
    filter_upwards [N4_5T.freeze_stop hC r (hτ m) (hR m) (hle m) (hτl m) (hRl m) hM hM' hc hc' Φ (hE m) (hgeo m _ (hRl m)),
      N4_5T.condExp_master hC (hτ m) (hτl m) hM hc Φ, N4_5T.condExp_master hC (hR m) (hRl m) hM' hc' Φ] with ω a b c hω
    rw [b, c, a hω]
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, ae_all_iff.2 h3, ae_all_iff.2 hAe, hσae, ae_all_iff.2 hτl]
    with ω a b c d e g m hKo hz
  have hm : ω ∈ E m := by
    refine ⟨?_, (d m).2 (Set.disjoint_left.2 fun z hz h' => (hKo hz).2 h')⟩
    show σ ω ≤ τ m ω
    rw [e.1]
    refine (min_le_right _ _).trans ?_
    have h1 := hz.2
    rwa [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt (g m))] at h1
  rw [a m hm, b m hm, c m hm]

end IGBlueprint.Lib.N78_Kmv
