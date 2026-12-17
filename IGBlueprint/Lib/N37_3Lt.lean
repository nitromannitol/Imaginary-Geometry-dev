import IGBlueprint.Lib.N37_3Record

/-!
# Node 37.3, item 3 at a general stop, on the event `{τ < ζ}`

IG I's frozen clause is stated at stopping times `τ < ζ` almost surely. A record stop need not end
before the lifetime. With an announcing sequence `Rₙ` of `ζ` (node 2.2), the stops `τ ∧ Rₙ` end
before `ζ`, agree with `τ` on `{τ ≤ Rₙ}`, and these events increase to `{τ < ζ}`:
* `markMean`, `markMean_spec`: the bounded harmonic mean of the centred marks at a time;
* **`setIntegral_cexp_active_lt`**: for every `E ∈ 𝓕_τ`,
  `∫_{E ∩ {τ<ζ}} exp(i active(φ)) dP = ∫_{E ∩ {τ<ζ}} exp(i ∫ u_τ φ − ½ ‖φ‖²_H) dP`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (zeroGFFTestCov)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

section Lt

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- The bounded harmonic mean of the marks centred at the driver, at time `t`. -/
def markMean (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ → ℝ :=
  Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension
    (InteractingSLE.forceBoundaryData κ ρL ρR (fun i => VL i t ω - W t ω) (fun i => VR i t ω - W t ω))
    (InteractingSLE.forceJumpSet (fun i => VL i t ω - W t ω) (fun i => VR i t ω - W t ω)))

theorem markMean_spec (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData κ ρL ρR (fun i => VL i t ω - W t ω)
        (fun i => VR i t ω - W t ω))
      (InteractingSLE.forceJumpSet (fun i => VL i t ω - W t ω) (fun i => VR i t ω - W t ω))
      (markMean κ ρL ρR VL VR W t ω) := by
  obtain ⟨u, hu, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData κ
    ρL ρR (fun i => VL i t ω - W t ω) (fun i => VR i t ω - W t ω)
  exact Classical.epsilon_spec ⟨u, hu⟩

theorem norm_cexp_I_mul (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem norm_cexp_I_mul_sub (x c : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) - (c : ℂ))‖ = Real.exp (-c) := by
  rw [Complex.norm_exp]
  simp

/-- **Item 3 at a general stop, on `{τ < ζ}`.** -/
theorem setIntegral_cexp_active_lt
    (hC : InteractingSLE.IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR B ζ h)
    (hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ)
    {R : ℕ → Ω → WithTop ℝ≥0}
    (hR : ∀ n, IsStoppingTime (InteractingSLE.drivingFiltration P hX) (R n))
    (hRζ : ∀ᵐ ω ∂P, (∀ n, (R n ω : ℝ≥0∞) < ζ ω) ∧
      Tendsto (fun n => (R n ω : ℝ≥0∞)) atTop (𝓝 (ζ ω)))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    {A : Ω → Stage} (hA : ∀ ω, Continuous (A ω).toDrive.realDriver) (hA0 : ∀ ω, (A ω).W 0 = 0)
    (hAm : ∀ t, Measurable fun ω => (A ω).W t) (hAW : ∀ᵐ ω ∂P, ∀ t, (A ω).W t = W t ω)
    {u : ℝ≥0 → Ω → ℂ → ℝ}
    (hu : ∀ t ω, InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData κ ρL ρR (fun i => VL i t ω - W t ω)
        (fun i => VR i t ω - W t ω))
      (InteractingSLE.forceJumpSet (fun i => VL i t ω - W t ω) (fun i => VR i t ω - W t ω))
      (u t ω))
    (φ : HTest) {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) :
    ∫ ω in E ∩ {ω | (τ ω : ℝ≥0∞) < ζ ω},
        Complex.exp (Complex.I * ((A ω).active κ (h ω) ((τ ω).untopD 0) φ : ℂ)) ∂P =
      ∫ ω in E ∩ {ω | (τ ω : ℝ≥0∞) < ζ ω},
        Complex.exp (Complex.I * ((∫ w, u ((τ ω).untopD 0) ω w * φ w : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * zeroGFFTestCov QuantumZipper.H φ φ : ℝ) : ℂ)) ∂P := by
  set c : ℝ := (1 / 2 : ℝ) * zeroGFFTestCov QuantumZipper.H φ φ
  set f : Ω → WithTop ℝ≥0 → ℂ := fun ω s =>
    Complex.exp (Complex.I * ((A ω).active κ (h ω) (s.untopD 0) φ : ℂ)) with hfdef
  set g : Ω → WithTop ℝ≥0 → ℂ := fun ω s =>
    Complex.exp (Complex.I * ((∫ w, u (s.untopD 0) ω w * φ w : ℝ) : ℂ) - (c : ℂ)) with hgdef
  set τn : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (τ ω) (R n ω) with hτndef
  have hτn : ∀ n, IsStoppingTime (InteractingSLE.drivingFiltration P hX) (τn n) :=
    fun n => hτ.min (hR n)
  have hτnζ : ∀ n, ∀ᵐ ω ∂P, (τn n ω : ℝ≥0∞) < ζ ω := fun n => by
    filter_upwards [hRζ] with ω hω
    exact lt_of_le_of_lt (min_le_right (τ ω) (R n ω)) (hω.1 n)
  have key : ∀ n, P[fun ω => f ω (τn n ω) | (hτn n).measurableSpace] =ᵐ[P]
      fun ω => g ω (τn n ω) := fun n =>
    condExp_cexp_active_stop_ae hC hX (hτn n) (hτnζ n) hA hA0 hAm hAW (fun ω => hu _ ω) φ
  have hm : ∀ n, (hτn n).measurableSpace ≤ mΩ := fun n => (hτn n).measurableSpace_le
  have hint : ∀ n, Integrable (fun ω => f ω (τn n ω)) P := fun n => by
    by_contra hni
    have h0 := condExp_of_not_integrable (m := (hτn n).measurableSpace) hni
    obtain ⟨ω, hω⟩ := (key n).exists
    rw [h0] at hω
    exact Complex.exp_ne_zero _ hω.symm
  have hgm : ∀ n, AEStronglyMeasurable (fun ω => g ω (τn n ω)) P := fun n =>
    AEStronglyMeasurable.congr (stronglyMeasurable_condExp.mono (hm n)).aestronglyMeasurable
      (key n)
  set En : ℕ → Set Ω := fun n => E ∩ {ω | τ ω ≤ R n ω} with hEndef
  have hEn : ∀ n, MeasurableSet[(hτn n).measurableSpace] (En n) := fun n =>
    hτ.measurableSet_inter_le (hR n) E hE
  have hEnm : ∀ n, MeasurableSet (En n) := fun n => hm n _ (hEn n)
  have hτeq : ∀ n, ∀ ω ∈ En n, τn n ω = τ ω := fun n ω hω => min_eq_left hω.2
  have hEq : ∀ n, ∫ ω in En n, f ω (τ ω) ∂P = ∫ ω in En n, g ω (τ ω) ∂P := fun n => by
    calc ∫ ω in En n, f ω (τ ω) ∂P = ∫ ω in En n, f ω (τn n ω) ∂P :=
          setIntegral_congr_fun (hEnm n) fun ω hω => by simp only [hτeq n ω hω]
      _ = ∫ ω in En n, P[fun ω => f ω (τn n ω) | (hτn n).measurableSpace] ω ∂P :=
          (setIntegral_condExp (hm n) (hint n) (hEn n)).symm
      _ = ∫ ω in En n, g ω (τn n ω) ∂P := setIntegral_congr_ae (hEnm n)
          ((key n).mono fun ω hω _ => hω)
      _ = ∫ ω in En n, g ω (τ ω) ∂P :=
          setIntegral_congr_fun (hEnm n) fun ω hω => by simp only [hτeq n ω hω]
  set S := ⋃ n, En n with hSdef
  have hSm : MeasurableSet S := MeasurableSet.iUnion hEnm
  have hSS : (E ∩ {ω | (τ ω : ℝ≥0∞) < ζ ω} : Set Ω) =ᵐ[P] S := by
    filter_upwards [hRζ] with ω hω
    refine propext ⟨fun hS => ?_, fun hS => ?_⟩
    · obtain ⟨hωE, hlt⟩ := hS
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hω.2).1 _ hlt).exists
      exact mem_iUnion.2 ⟨n, hωE, le_of_lt hn⟩
    · obtain ⟨n, hωE, hle⟩ := mem_iUnion.1 hS
      exact ⟨hωE, lt_of_le_of_lt (show (τ ω : ℝ≥0∞) ≤ (R n ω : ℝ≥0∞) from hle) (hω.1 n)⟩
  have hlim : ∀ F : Ω → ℂ, (∀ ω, ‖F ω‖ ≤ max 1 (Real.exp (-c))) →
      (∀ n, AEStronglyMeasurable ((En n).indicator F) P) →
      Tendsto (fun n => ∫ ω in En n, F ω ∂P) atTop (𝓝 (∫ ω in S, F ω ∂P)) := by
    intro F hFb hFm
    simp only [← integral_indicator (hEnm _), ← integral_indicator hSm]
    refine tendsto_integral_of_dominated_convergence (fun _ => max 1 (Real.exp (-c))) hFm
      (integrable_const _) (fun n => Eventually.of_forall fun ω =>
        (norm_indicator_le_norm_self _ _).trans (hFb ω)) ?_
    filter_upwards [hRζ] with ω hω
    by_cases hωS : ω ∈ S
    · obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hωS
      have hev : ∀ᶠ n in atTop, ω ∈ En n := by
        have hlt : (τ ω : ℝ≥0∞) < ζ ω :=
          lt_of_le_of_lt (show (τ ω : ℝ≥0∞) ≤ (R n₀ ω : ℝ≥0∞) from hn₀.2) (hω.1 n₀)
        filter_upwards [(tendsto_order.1 hω.2).1 _ hlt] with n hn
        exact ⟨hn₀.1, le_of_lt hn⟩
      rw [indicator_of_mem hωS]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (indicator_of_mem hn F).symm)
    · have hn : ∀ n, ω ∉ En n := fun n hn => hωS (mem_iUnion.2 ⟨n, hn⟩)
      simp only [indicator_of_notMem hωS, indicator_of_notMem (hn _)]
      exact tendsto_const_nhds
  have hfb : ∀ ω, ‖f ω (τ ω)‖ ≤ max 1 (Real.exp (-c)) := fun ω => by
    rw [hfdef]
    simp only
    rw [norm_cexp_I_mul]
    exact le_max_left _ _
  have hgb : ∀ ω, ‖g ω (τ ω)‖ ≤ max 1 (Real.exp (-c)) := fun ω => by
    rw [hgdef]
    simp only
    rw [norm_cexp_I_mul_sub]
    exact le_max_right _ _
  have hfm : ∀ n, AEStronglyMeasurable ((En n).indicator fun ω => f ω (τ ω)) P := fun n => by
    have e : ((En n).indicator fun ω => f ω (τ ω)) = (En n).indicator fun ω => f ω (τn n ω) :=
      indicator_congr fun ω hω => by simp only [hτeq n ω hω]
    rw [e]
    exact (hint n).aestronglyMeasurable.indicator (hEnm n)
  have hgm' : ∀ n, AEStronglyMeasurable ((En n).indicator fun ω => g ω (τ ω)) P := fun n => by
    have e : ((En n).indicator fun ω => g ω (τ ω)) = (En n).indicator fun ω => g ω (τn n ω) :=
      indicator_congr fun ω hω => by simp only [hτeq n ω hω]
    rw [e]
    exact (hgm n).indicator (hEnm n)
  have h1 := hlim _ hfb hfm
  have h2 := hlim _ hgb hgm'
  simp only [hEq] at h1
  rw [setIntegral_congr_set hSS, setIntegral_congr_set hSS]
  exact tendsto_nhds_unique h1 h2

end Lt

end IGBlueprint.Lib.N37_3
