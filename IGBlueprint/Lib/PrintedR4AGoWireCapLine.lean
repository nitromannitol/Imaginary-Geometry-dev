import IGBlueprint.Lib.PrintedR4AGoWire
import IGBlueprint.Lib.PrintedR4AGoSingCap

/-!
# The singular line with its field, at capped times

As `exists_line_with_kernel`; the characteristic function of the field is given at the localising times capped at an
arbitrary fixed time.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Sec7.RandRestart LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

namespace Before


/-- **The local set clause of the line**: at every stopping time of the drive before the lifetime
the hull is a local set of the field, and the field given the line has the mean `singularMean` and
the covariance of the zero boundary field off the hull. -/
def LineLocal {nL nR : ℕ} (κ α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) {Ω' : Type}
    [MeasurableSpace Ω'] (μ : Measure Ω') (h' : Ω' → DistOn upperHalfPlaneOpens)
    (W : ℝ≥0 → Ω' → ℝ) (WL : Fin nL → ℝ≥0 → Ω' → ℝ) (WR : Fin nR → ℝ≥0 → Ω' → ℝ)
    (ζ' : Ω' → ℝ≥0∞) : Prop :=
  ∃ hX : IsMeasurableKilledDriving W WL WR ζ',
    ∀ (τ : Ω' → WithTop ℝ≥0) (hτ : IsStoppingTime (drivingFiltration μ hX) τ),
      (∀ᵐ ω ∂μ, (τ ω : ℝ≥0∞) < ζ' ω) →
      IsLocalSet (fun ω => fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)) h' μ ∧
        ∀ u : Ω' → ℂ → ℝ,
          (∀ ω, IsBoundedHarmonicExtension
              (forceBoundaryData κ ρL ρR
                (fun i => WL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                (fun i => WR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
              (forceJumpSet (fun i => WL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                (fun i => WR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)) (u ω)) →
            ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂μ,
              Disjoint (tsupport φ)
                  (fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)) →
                condExp hτ.measurableSpace μ
                    (fun ω' => Complex.exp (Complex.I * (h' ω' φ : ℂ))) ω =
                  Complex.exp (Complex.I * ((∫ w, singularMean κ α β
                      (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u ω) z w
                        * φ w : ℝ) : ℂ) -
                    (((1 / 2 : ℝ) * loewnerGreenEnergy (fun s : ℝ => W s.toNNReal ω)
                      ((τ ω).untopD 0 : ℝ≥0) φ : ℝ) : ℂ))

/-- **The singular line, its field and the kernel at capped times.** -/
theorem exists_line_with_kernels {nL nR : ℕ} {κ α β : ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {z : ℂ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {Br : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} {a : ℝ≥0} {T : ℕ → Ω → ℝ≥0} {B : ℝ}
    (hO : OrdinaryDrive κ ρL ρR vL₀ vR₀ z P 𝓕 X VL VR Br ζ a T B) (hκ : 0 < κ)
    (hz : 0 < z.im) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (_ : IsProbabilityMeasure μ) (_ : StandardBorelSpace Ω')
      (h' : Ω' → DistOn upperHalfPlaneOpens) (W : ℝ≥0 → Ω' → ℝ) (WL : Fin nL → ℝ≥0 → Ω' → ℝ)
      (WR : Fin nR → ℝ≥0 → Ω' → ℝ) (ζ' : Ω' → ℝ≥0∞)
      (Z : ℕ → Ω' → C(ℝ≥0, DState nL nR)) (c : ℕ → Ω' → ℝ≥0)
      (Y : ℕ → Ω → C(ℝ≥0, DState nL nR)) (σ : ℕ → Ω → ℝ≥0),
      Measurable h' ∧
      IsZeroBoundaryGFF upperHalfPlaneOpens
        (fun ω => h' ω - smoothDist upperHalfPlaneOpens (qU₀ κ α β ρL ρR z vL₀ vR₀)) μ ∧
      LineLocal κ α β ρL ρR z μ h' W WL WR ζ' ∧
      DriveAC P X VL VR ζ μ W WL WR ζ' Z c Y σ ∧
      (∀ᵐ ω ∂μ, SingularPath vL₀ vR₀ ρL ρR z (fun t => W t ω) (fun i t => WL i t ω)
          (fun i t => WR i t ω) (ζ' ω) ∧
        traceFn (fun t => W t ω) 0 = 0 ∧
        ContinuousOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' ω →
          IsFilling (fwdHull (fun s : ℝ => W s.toNNReal ω) t)
            (traceFn (fun t => W t ω) '' Icc 0 t)) ∧
      (∃ e : ℕ → Win z a, σ = winSeq P X VL VR ζ vL₀ vR₀ T e) ∧
      ∀ (r : ℝ≥0) (n : ℕ) (φ : TestOn upperHalfPlaneOpens)
        (G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))),
        MeasurableSet G → (∀ s ∈ G, Disjoint (tsupport φ) (fwdHull (drvC s.1 (s.2 n)) (s.2 n))) →
        ∫ p in (fun p => (capC (Z n p) r, fun k => min (c (min k n) p) r)) ⁻¹' G,
            Complex.exp (Complex.I * (h' p φ : ℂ)) ∂μ
          = ∫ p in (fun p => (capC (Z n p) r, fun k => min (c (min k n) p) r)) ⁻¹' G,
              canonVal κ α β 1 ρL ρR z φ (capC (Z n p) r, min (c n p) r) ∂μ := by
  have := hO.facts.prob
  have : Countable (Win z a) := inferInstance
  have : Nonempty (Win z a) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (max (a : ℝ) (2 / z.im + 1))
    have h1 : 2 / z.im + 1 ≤ (m : ℝ) := (le_max_right _ _).trans hm
    have h2 : (1 : ℝ) ≤ m := le_trans (le_add_of_nonneg_left (by positivity)) h1
    have h3 : 2 / (m : ℝ) ≤ z.im := by
      rw [div_le_iff₀ (by linarith), mul_comm, ← div_le_iff₀ hz]
      linarith
    refine ⟨⟨([], m), ⟨by exact_mod_cast h2, fun k hk => ?_⟩, (le_max_left _ _).trans hm⟩⟩
    have hk0 : k = 0 := Nat.le_zero.1 hk
    subst hk0
    simpa [polyV] using h3
  obtain ⟨e, he⟩ := exists_surjective_nat (Win z a)
  obtain ⟨Q, Z, c, Y, hL⟩ := exists_limitDrive (α := α) (β := β) (e := e) hO.facts hO.drive
    hO.ext hO.seq he hz hO.norm_le hO.path hO.noise
  have hQ := hL.prob
  obtain ⟨hD', hF', hann, hpos⟩ := limit_drive_facts hO.facts hO.ext hO.drive hO.seq hz hL hO.path
  obtain ⟨μ, hC⟩ := exists_productCoupling hD' hF' hκ hann hpos
  obtain ⟨hstartL, hstartR, hform⟩ := limit_form (α := α) (β := β) hL hz hO.path
  obtain ⟨hXl, hlocal⟩ := productCoupling_line (α := α) (β := β) hC hκ hstartL hstartR hform
  have hμ := hC.prob
  have hfst : ∀ {p : SkelObs (DState nL nR) → Prop}, (∀ᵐ y ∂Q, p y) → ∀ᵐ q ∂μ, p q.1 := by
    intro p h
    rw [← hC.fst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hlt := LimitDrive.ae_lt_limLife hL hz (dens_zero_ae (α := α) (β := β) (a := a) hO.facts
    hO.ext hz) hO.path
  have h0 : ∀ᵐ y ∂Q, ∀ J, (Z J y 0).1 = 0 := by
    filter_upwards [hL.start] with y hy J
    rw [hy J]
  have hsp := limit_singularPath hL hz (dens_zero_ae (α := α) (β := β) (a := a) hO.facts hO.ext hz)
    hO.path
  have htr := ae_limit_traceSet hL rfl hO.trace
  have hgood : ∀ᵐ y ∂Q, SingularPath vL₀ vR₀ ρL ρR z (fun t => (limPath Z t y).1)
        (fun i t => (limPath Z t y).2.1 i) (fun i t => (limPath Z t y).2.2 i) (limLife c y) ∧
      traceFn (fun t => (limPath Z t y).1) 0 = 0 ∧
      ContinuousOn (traceFn fun t => (limPath Z t y).1)
        {t : ℝ≥0 | (t : ℝ≥0∞) < limLife c y} ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < limLife c y →
        IsFilling (fwdHull (fun s : ℝ => (limPath Z s.toNNReal y).1) t)
          (traceFn (fun t => (limPath Z t y).1) '' Icc 0 t) := by
    filter_upwards [hsp, htr] with y h1 h2
    have h3 := traceFn_generates (w := fun t => (limPath Z t y).1) h1.2.2.2.1 h1.1 h2
    exact ⟨h1, ite_eq_left rfl, h3.1, h3.2⟩
  have : StandardBorelSpace (DistOn upperHalfPlaneOpens) := LQGMetric.standardBorelSpace_distOn _
  refine ⟨_, inferInstance, μ, hμ, inferInstance, Prod.snd, fun t p => (limPath Z t p.1).1,
    fun i t p => (limPath Z t p.1).2.1 i, fun i t p => (limPath Z t p.1).2.2 i,
    fun p => limLife c p.1, fun n p => Z n p.1, fun n p => c n p.1, Y,
    winSeq P X VL VR ζ vL₀ vR₀ T e, measurable_snd, hC.gff, ⟨hXl, hlocal⟩, ?_, ?_, ⟨e, rfl⟩,
    fun r n φ G hG hGsub => ?_⟩
  rotate_left
  · have h := hgood
    rw [← hC.fst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  · exact setIntegral_canonVal_of_capped hL.mZ hL.mc hQ hL.consistent h0 hlt
      (hform.mono fun y h t ht => (h t ht).1) hD' hstartL hstartR hO.seq.gauge hC hκ r n φ G hG
      hGsub
  refine ⟨fun n => (hL.mZ n).comp measurable_fst, fun n => (hL.mc n).comp measurable_fst, hL.mY,
    hL.mσ, fun n => ?_, fun n => ?_, hL.lt, ?_, hfst hlt, fun _ => rfl⟩
  · have hg : Measurable fun y => (Z n y, fun k => c (min k n) y) :=
      (hL.mZ n).prodMk (measurable_pi_iff.2 fun k => hL.mc _)
    have hg' : Measurable fun o => (Y n o, fun k => winSeq P X VL VR ζ vL₀ vR₀ T e (min k n) o) :=
      (hL.mY n).prodMk (measurable_pi_iff.2 fun k => hL.mσ _)
    have e1 : μ.map (fun q => (Z n q.1, fun k => c (min k n) q.1))
        = Q.map (fun y => (Z n y, fun k => c (min k n) y)) := by
      rw [← hC.fst, Measure.map_map hg measurable_fst]
      rfl
    rw [e1, hL.law n]
    exact (doleans_absolutelyContinuous _).map hg'
  · filter_upwards [hL.stopped n, hL.lt] with o h1 h2 t
    rw [h1 t]
    have h3 : ((min t (winSeq P X VL VR ζ vL₀ vR₀ T e n o) : ℝ≥0) : ℝ≥0∞) < ζ o :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) (h2 n)
    exact if_pos h3
  · have h5 : ∀ᵐ y ∂Q, ∀ n t, t ≤ c n y →
        ((limPath Z t y).1, (fun i => (limPath Z t y).2.1 i), fun i => (limPath Z t y).2.2 i)
          = Z n y t := by
      filter_upwards [hL.consistent] with y hy n t ht
      exact limPath_eq hy ht
    exact hfst h5

end Before

end IGBlueprint.PrintedIV.R4A
