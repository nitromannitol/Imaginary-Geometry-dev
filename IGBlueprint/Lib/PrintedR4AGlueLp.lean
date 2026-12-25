import IGBlueprint.Lib.PrintedR4ADrift
import InteractingSLE.Spec.Coupling.MartMeans2Lemma71

/-!
# The pairings of the field of a singular line are square integrable

At time `0` the coupling clause says that `(h', φ)` is Gaussian with a deterministic mean and
variance, when the lifetime is positive and the force points start at deterministic places.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open QuantumZipper (fwdHull fwdMap)
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling InteractingSLE.Coupling.MartMeans

variable {nL nR : ℕ}

/-- `quotLog` depends only on the hull and on the map off it. -/
theorem quotLog_congr {V V' : ℝ → ℝ} {t : ℝ} {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (hK : fwdHull V t = fwdHull V' t)
    (hf : ∀ y ∈ QuantumZipper.H, fwdMap V t y = fwdMap V' t y) :
    quotLog V t z = quotLog V' t z := by
  unfold quotLog
  congr 1
  funext L
  apply propext
  rw [hK]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun w hw => ?_))
  rw [hf w hw.1, hf z hz]

/-- At time `0` the singular mean does not depend on the driver started at `0`. -/
theorem singularMean_time_zero (κ α β : ℝ) {w : ℝ → ℝ} (hw0 : w 0 = 0) (hK : fwdHull w 0 = ∅)
    (u : ℂ → ℝ) {z y : ℂ} (hz : z ∈ QuantumZipper.H) (hy : y ∈ QuantumZipper.H) :
    singularMean κ α β w 0 u z y = singularMean κ α β (fun _ => 0) 0 u z y := by
  have hne : ∀ v ∈ QuantumZipper.H, v ≠ (0 : ℂ) := by
    intro v hv h0
    rw [h0] at hv
    exact lt_irrefl _ (show (0 : ℂ).im > 0 from hv)
  have hfix : ∀ (V : ℝ → ℝ), V 0 = 0 → ∀ v ∈ QuantumZipper.H, fwdMap V 0 v = v := by
    intro V hV v hv
    have h0 : v ≠ (V 0 : ℂ) := by
      rw [hV, Complex.ofReal_zero]; exact hne v hv
    rw [QuantumZipper.B5.fwdMap_zero_time V h0, hV, Complex.ofReal_zero, sub_zero]
  have hK0 : fwdHull (fun _ : ℝ => (0 : ℝ)) 0 = ∅ :=
    QuantumZipper.RS.fwdHull_zero_eq_empty continuous_const
  have hq : quotLog w 0 z = quotLog (fun _ => 0) 0 z :=
    quotLog_congr hz (by rw [hK, hK0]) fun v hv => by
      rw [hfix w hw0 v hv, hfix (fun _ => 0) rfl v hv]
  unfold singularMean
  rw [hq, MartMeans2.couplingMean_zero κ hw0 u (hne y hy),
    MartMeans2.couplingMean_zero κ (w := fun _ => 0) rfl u (hne y hy), hfix w hw0 y hy,
    hfix w hw0 z hz, hfix (fun _ => 0) rfl y hy, hfix (fun _ => 0) rfl z hz]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {κ α β : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}

/-- The harmonic extension of the data at time `t`, in its explicit form. -/
def meanAt (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) : Ω → ℝ≥0 → ℂ → ℝ :=
  fun ω t => MartChar.meanExt κ ρL ρR (W t ω) (fun i => VL i t ω) (fun i => VR i t ω)

theorem isBoundedHarmonicExtension_meanAt (ω : Ω) (t : ℝ≥0) :
    IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR (fun i => VL i t ω - W t ω) (fun i => VR i t ω - W t ω))
      (forceJumpSet (fun i => VL i t ω - W t ω) (fun i => VR i t ω - W t ω))
      (meanAt κ ρL ρR W VL VR ω t) :=
  MartChar.isBoundedHarmonicExtension_meanExt κ ρL ρR _ _ _

/-- **The pairings are square integrable** when the lifetime is positive almost surely. -/
theorem memLp_two_apply_of_singular [IsProbabilityMeasure P] {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {zs : ℂ} (hzs : 0 < zs.im)
    (h0 : ∀ᵐ ω ∂P, 0 < ζ ω ∧ ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} ∧ W 0 ω = 0 ∧
      (∀ i, VL i 0 ω = xL i) ∧ ∀ i, VR i 0 ω = xR i)
    (hcf : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓖 τ),
      (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) → ∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P,
        Disjoint (tsupport φ) (fwdHull (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0)) →
          condExp hτ.measurableSpace P (fun ω' => cexp (I * (h ω' φ : ℂ))) ω =
            cexp (I * ((∫ w, singularMean κ α β (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0)
                (meanAt κ ρL ρR W VL VR ω ((τ ω).untopD 0)) zs w * φ w : ℝ) : ℂ) -
              (((1 / 2 : ℝ) * loewnerGreenEnergy (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0) φ : ℝ)
                : ℂ)))
    (φ : LQGMetric.TestOn upperHalfPlaneOpens) (hφm : Measurable fun ω => h ω φ) :
    MemLp (fun ω => h ω φ) 2 P := by
  set u0 : ℂ → ℝ := MartChar.meanExt κ ρL ρR 0 xL xR with hu0
  set M₀ : ℝ := ∫ w, singularMean κ α β (fun _ => 0) 0 u0 zs w * φ w with hM₀
  set E₀ : ℝ := loewnerGreenEnergy (fun _ => 0) 0 φ with hE₀
  have hE0 : 0 ≤ E₀ := MartMeans2.loewnerGreenEnergy_zero_nonneg φ
  have hτ : IsStoppingTime 𝓖 fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const 𝓖 0
  have hτm : hτ.measurableSpace = 𝓖 0 := IsStoppingTime.measurableSpace_const 𝓖 0
  have hlt : ∀ᵐ ω ∂P, ((((0 : ℝ≥0) : WithTop ℝ≥0)) : ℝ≥0∞) < ζ ω := by
    filter_upwards [h0] with ω hω
    exact hω.1
  have ht0 : (((((0 : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ) = 0 := by
    rw [WithTop.untopD_coe, NNReal.coe_zero]
  have hcond : ∀ θ : ℝ, P[fun ω => cexp (I * θ * (h ω φ : ℂ)) | 𝓖 0] =ᵐ[P]
      fun _ => cexp (I * θ * (M₀ : ℂ) - θ ^ 2 * (E₀ : ℂ) / 2) := by
    intro θ
    have hcl := hcf _ hτ hlt (θ • φ)
    rw [hτm] at hcl
    have e1 : (fun ω' => cexp (I * (h ω' (θ • φ) : ℂ))) =
        fun ω' => cexp (I * θ * (h ω' φ : ℂ)) := by
      funext ω'
      rw [map_smul, smul_eq_mul]
      push_cast
      ring_nf
    rw [e1] at hcl
    filter_upwards [hcl, h0] with ω hω hgω
    obtain ⟨hζ, hwc, hw0, hvl, hvr⟩ := hgω
    have hK : fwdHull (rpath (W · ω)) 0 = ∅ :=
      MartMeans2.fwdHull_rpath_zero (w := fun t => W t ω) hwc hζ
    have hr0 : rpath (W · ω) 0 = 0 := by
      simp only [rpath, Real.toNNReal_zero, hw0]
    rw [hω (by rw [ht0, hK]; exact disjoint_empty _), ht0]
    have huω : meanAt κ ρL ρR W VL VR ω ((((0 : ℝ≥0) : WithTop ℝ≥0)).untopD 0) = u0 := by
      rw [WithTop.untopD_coe, hu0]
      unfold meanAt
      rw [hw0, show (fun i => VL i 0 ω) = xL from funext hvl,
        show (fun i => VR i 0 ω) = xR from funext hvr]
    have hcoe : (⇑(θ • φ) : ℂ → ℝ) = θ • ⇑φ := by
      funext y
      simp
    have hmean : (∫ w, singularMean κ α β (rpath (W · ω)) 0 u0 zs w * (θ • φ) w) = θ * M₀ := by
      rw [hcoe, hM₀, ← MartMeans.integral_mul_smul (singularMean κ α β (fun _ => 0) 0 u0 zs) θ φ]
      congr 1
      funext w
      by_cases hw : (θ • ⇑φ) w = 0
      · simp only [hw, mul_zero]
      · have hwH : w ∈ QuantumZipper.H := φ.tsupport_subset (subset_tsupport _ fun h1 => hw (by
          simp only [Pi.smul_apply, smul_eq_mul, h1, mul_zero]))
        rw [singularMean_time_zero κ α β hr0 hK u0 hzs hwH]
    have hen : loewnerGreenEnergy (rpath (W · ω)) 0 ⇑(θ • φ) = θ ^ 2 * E₀ := by
      rw [hcoe, MartMeans.loewnerGreenEnergy_smul, MartMeans2.loewnerGreenEnergy_zero_eq hr0 φ]
    rw [huω, hmean, hen]
    congr 1
    push_cast
    ring
  have hmean : ∀ θ : ℝ, ∫ _ω, cexp (I * θ * (M₀ : ℂ) - θ ^ 2 * (E₀ : ℂ) / 2) ∂P =
      cexp (I * θ * (M₀ : ℂ) - θ ^ 2 * (((E₀.toNNReal : ℝ≥0) : ℝ) : ℂ) / 2) := by
    intro θ
    rw [integral_const, probReal_univ, one_smul, Real.coe_toNNReal _ hE0]
  have hmap : P.map (fun ω => h ω φ) = gaussianReal M₀ E₀.toNNReal :=
    map_eq_gaussianReal_of_condExp (𝓖.le 0) hφm (m := fun _ => M₀) (v := fun _ => E₀) hcond hmean
  have hg : MemLp id 2 (P.map fun ω => h ω φ) := by
    rw [hmap]
    simpa using memLp_id_gaussianReal (μ := M₀) (v := E₀.toNNReal) (2 : ℝ≥0)
  exact (memLp_map_measure_iff aestronglyMeasurable_id hφm.aemeasurable).1 hg

end IGBlueprint.PrintedIV
