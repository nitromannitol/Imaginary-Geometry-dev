import IGBlueprint.Lib.N37_3StopMeas

/-!
# Node 37.3, item 3 at the stop for a stage that is continuous for every sample

IG I's coupling gives a driver `W` with continuous paths only almost surely. The active field is
read on a stage `A` whose driver is continuous for every sample and agrees with `W` almost surely
(for instance the stage graph of the field, card 081):
* `measurable_stopped_of_ae`: a measurable `g` that is a.s. the driver stopped at `τ` is
  `𝓕_τ`-measurable;
* `hcond_of_coupling_ae`: the frozen clause with continuity only almost surely;
* **`condExp_cexp_active_stop_ae`**: the conditional characteristic function of the active field
  of `A` at a stop of the driving filtration of `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (zeroGFFTestCov)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

section Hist

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {nL nR : ℕ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ} {τ : Ω → WithTop ℝ≥0}

/-- **A measurable reading that is a.s. the stopped driver is `𝓕_τ`-measurable.** -/
theorem measurable_stopped_of_ae (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    (t : ℝ≥0) {g : Ω → ℝ} (hg : Measurable g)
    (hgW : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω ∧ Continuous (fun t => W t ω) ∧
      g ω = W (min t ((τ ω).untopD 0)) ω) :
    Measurable[hτ.measurableSpace] g := by
  set N : Set Ω := toMeasurable P {ω | ¬ ((τ ω : ℝ≥0∞) < ζ ω ∧ Continuous (fun t => W t ω) ∧
      g ω = W (min t ((τ ω).untopD 0)) ω)} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hgW
  have heq : ∀ ω ∉ N, g ω = InteractingSLE.Sec4.histPath (histThrough W VL VR ζ τ ω) t := by
    intro ω hω
    have hω' : (τ ω : ℝ≥0∞) < ζ ω ∧ Continuous (fun t => W t ω) ∧
        g ω = W (min t ((τ ω).untopD 0)) ω := by
      by_contra hc
      exact hω (subset_toMeasurable _ _ hc)
    obtain ⟨hlt, hWc, hgω⟩ := hω'
    have hne : τ ω ≠ ⊤ := fun h => by rw [h] at hlt; exact not_top_lt hlt
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hne
    have hsx : (τ ω).untopD 0 = x := by
      show WithTop.untopD 0 (τ ω) = x
      rw [← hx]
      rfl
    have hlt' : ((fun _ : InteractingSLE.LawUnique.HistorySpace nL nR => (τ ω).untopD 0)
        (InteractingSLE.LawUnique.killedHistory W VL VR ζ ω) : ℝ≥0∞) < ζ ω := by
      show (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) < ζ ω
      rw [hsx]
      rw [← hx] at hlt
      exact hlt
    have hH : histThrough W VL VR ζ τ ω = InteractingSLE.Sec4.stopHistory (fun _ => (τ ω).untopD 0)
        (InteractingSLE.LawUnique.killedHistory W VL VR ζ ω) := by
      unfold histThrough InteractingSLE.Sec4.stopHistory
      refine Prod.ext rfl (funext fun p => ?_)
      simp only [← hx, WithTop.untopD_coe, WithTop.coe_le_coe]
    rw [hH, InteractingSLE.Sec4.histPath_stopHistory hlt' hWc.continuousOn t, hgω]
  intro B hB
  have e : g ⁻¹' B =
      (Nᶜ ∩ (fun ω => InteractingSLE.Sec4.histPath (histThrough W VL VR ζ τ ω) t) ⁻¹' B) ∪
        (N ∩ g ⁻¹' B) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hω, not_true_eq_false,
        false_and, true_and, false_or]
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hω, not_false_eq_true,
        true_and, false_and, or_false, heq ω hω]
  rw [e]
  refine MeasurableSet.union ?_ ?_
  · exact (measurableSet_stopped_of_null hτ hNm hN0).compl.inter
      (((InteractingSLE.Sec4.measurable_histPath_apply t).comp (measurable_histThrough hτ)) hB)
  · exact measurableSet_stopped_of_null hτ (hNm.inter (hg hB))
      (measure_mono_null inter_subset_left hN0)

end Hist

section Coupling

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- **IG I's frozen clause at a stop**, with path continuity only almost surely. -/
theorem hcond_of_coupling_ae
    (hC : InteractingSLE.IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR B ζ h)
    (hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun s : ℝ => W s.toNNReal ω) ∧ W 0 ω = 0)
    {u : Ω → ℂ → ℝ}
    (hu : ∀ ω, InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData κ ρL ρR
        (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
      (InteractingSLE.forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
      (u ω))
    (ψ : HTest) :
    ∀ᵐ ω ∂P, tsupport ψ ⊆ (lchart (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)).dom →
      P[fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ)) | hτ.measurableSpace] ω =
        Complex.exp (Complex.I * ((∫ z, InteractingSLE.couplingMean κ (fun s : ℝ => W s.toNNReal ω)
            ((τ ω).untopD 0 : ℝ≥0) (u ω) z * ψ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * zeroGFFTestCov ((lchart (fun s : ℝ => W s.toNNReal ω)
            ((τ ω).untopD 0 : ℝ≥0)).dom : Set ℂ) ψ ψ : ℝ) : ℂ)) := by
  obtain ⟨-, -, -, hX', hfr⟩ := hC
  have key := (hfr τ hτ hτζ).2 u hu ψ
  filter_upwards [key, hWc] with ω hω hWω hψ
  have ht : (0 : ℝ) ≤ ((τ ω).untopD 0 : ℝ≥0) := NNReal.coe_nonneg _
  rw [hω (disjoint_hull_of_dom hWω.1 (by simp [hWω.2]) ht hψ),
    cov_dom_eq_energy hWω.1 (by simp [hWω.2]) ht ψ hψ]

/-- **Item 3 at the stop, for a stage continuous for every sample.** The coupling is read on
processes `W, VL, VR` with continuous paths almost surely; the active field is read on a stage `A`
whose driver is continuous for every sample, starts at `0`, and agrees with `W` almost surely. -/
theorem condExp_cexp_active_stop_ae
    (hC : InteractingSLE.IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR B ζ h)
    (hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω)
    {A : Ω → Stage} (hA : ∀ ω, Continuous (A ω).toDrive.realDriver) (hA0 : ∀ ω, (A ω).W 0 = 0)
    (hAm : ∀ t, Measurable fun ω => (A ω).W t) (hAW : ∀ᵐ ω ∂P, ∀ t, (A ω).W t = W t ω)
    {u : Ω → ℂ → ℝ}
    (hu : ∀ ω, InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData κ ρL ρR
        (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
      (InteractingSLE.forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
      (u ω))
    (φ : HTest) :
    P[fun ω => Complex.exp (Complex.I * ((A ω).active κ (h ω) ((τ ω).untopD 0) φ : ℂ)) |
        hτ.measurableSpace] =ᵐ[P]
      fun ω => Complex.exp (Complex.I * ((∫ w, u ω w * φ w : ℝ) : ℂ) -
        (((1 / 2 : ℝ) * zeroGFFTestCov QuantumZipper.H φ φ : ℝ) : ℂ)) := by
  have hhm : Measurable h := hC.2.1
  have hAc : ∀ ω, Continuous fun t : ℝ≥0 => (A ω).W t := fun ω => continuous_W_of_realDriver (hA ω)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun s : ℝ => W s.toNNReal ω) ∧ W 0 ω = 0 := by
    filter_upwards [hAW] with ω hω
    have e : (fun s : ℝ => W s.toNNReal ω) = (A ω).toDrive.realDriver := by
      funext s
      show W s.toNNReal ω = (A ω).W s.toNNReal
      rw [hω]
    refine ⟨e ▸ hA ω, ?_⟩
    rw [← hω, hA0]
  have hs := measurable_untopD_stop hτ
  have hjoint : Measurable (Function.uncurry fun (t : ℝ≥0) ω => (A ω).W t) :=
    measurable_uncurry_of_continuous_of_measurable hAc hAm
  have hWs : ∀ t, Measurable[hτ.measurableSpace] fun ω => (A ω).W (min t ((τ ω).untopD 0)) := by
    intro t
    refine measurable_stopped_of_ae hτ t
      (hjoint.comp ((measurable_const.min (hs.mono hτ.measurableSpace_le le_rfl)).prodMk
        measurable_id)) ?_
    filter_upwards [hτζ, hAW] with ω h1 h2
    refine ⟨h1, ?_, h2 _⟩
    have e : (fun t => W t ω) = fun t => (A ω).W t := funext fun t => (h2 t).symm
    rw [e]
    exact hAc ω
  have hcond := hcond_of_coupling_ae hC hX hτ hτζ hWc hu
  have hcond' : ∀ ψ : HTest, ∀ᵐ ω ∂P,
      tsupport ψ ⊆ (lchart (A ω).toDrive.realDriver (((τ ω).untopD 0 : ℝ≥0) : ℝ)).dom →
      P[fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ)) | hτ.measurableSpace] ω =
        Complex.exp (Complex.I * ((∫ z, InteractingSLE.couplingMean κ (A ω).toDrive.realDriver
            ((τ ω).untopD 0 : ℝ≥0) (u ω) z * ψ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * zeroGFFTestCov ((lchart (A ω).toDrive.realDriver
            (((τ ω).untopD 0 : ℝ≥0) : ℝ)).dom : Set ℂ) ψ ψ : ℝ) : ℂ)) := by
    intro ψ
    filter_upwards [hcond ψ, hAW] with ω h1 h2
    have e : (A ω).toDrive.realDriver = fun s : ℝ => W s.toNNReal ω := by
      funext s
      show (A ω).W s.toNNReal = W s.toNNReal ω
      rw [h2]
    rw [e]
    exact h1
  exact condExp_cexp_active_meas hτ.measurableSpace_le hA hA0 hs hWs hhm κ
    (fun ω => fun z hz => ((hu ω).1 z hz).1.continuousAt.continuousWithinAt) hcond' φ

end Coupling

end IGBlueprint.Lib.N37_3
