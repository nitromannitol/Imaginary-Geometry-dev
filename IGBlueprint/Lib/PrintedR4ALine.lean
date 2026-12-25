import IGBlueprint.Lib.PrintedR4AForm

/-!
# The singular line, from an ordinary drive

All hypotheses on the ordinary drive are the fields of one structure. The conclusion is a field
with a zero boundary part and a drive satisfying the pathwise conditions, the curve, and the local
set property and conditional law at stopping times.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Sec7.RandRestart LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

/-- **What is used of the ordinary drive** `(X, VL, VR)` with lifetime `ζ`, for the point `z`. -/
structure OrdinaryDrive {nL nR : ℕ} (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ) (z : ℂ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (Br : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (a : ℝ≥0)
    (T : ℕ → Ω → ℝ≥0) (B : ℝ) : Prop where
  drive : CfDrive P 𝓕 X VL VR ζ
  facts : CfFacts κ P 𝓕 X ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀)
  ext : ExtData κ ρL ρR P X VL VR ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀) vL₀ vR₀ B
  seq : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T
  norm_le : ‖z‖ ≤ a
  path : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
    (fun i t => VR i t o) (fun t => Br t o) (ζ o)
  noise : ∀ᵐ o ∂P, Continuous fun t => Br t o
  trace : ∀ᵐ o ∂P, ∀ r : ℝ≥0, (r : ℝ≥0∞) < ζ o → ((fun t => X t o), (r : ℝ≥0∞)) ∈ traceSet

/-- **The drive of the constructed coupling against the ordinary drive.** The paths `Z n` are the
drive of the new coupling stopped at the times `c n`, which increase to its lifetime. The paths
`Y n` are the ordinary drive stopped at the times `σ n` before the ordinary lifetime. The law of
each stopped new drive is absolutely continuous with respect to that of the stopped ordinary one. -/
structure DriveAC {nL nR : ℕ} {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (μ : Measure Ω') (W : ℝ≥0 → Ω' → ℝ) (WL : Fin nL → ℝ≥0 → Ω' → ℝ)
    (WR : Fin nR → ℝ≥0 → Ω' → ℝ) (ζ' : Ω' → ℝ≥0∞) (Z : ℕ → Ω' → C(ℝ≥0, DState nL nR))
    (c : ℕ → Ω' → ℝ≥0) (Y : ℕ → Ω → C(ℝ≥0, DState nL nR)) (σ : ℕ → Ω → ℝ≥0) : Prop where
  mZ : ∀ n, Measurable (Z n)
  mc : ∀ n, Measurable (c n)
  mY : ∀ n, Measurable (Y n)
  mσ : ∀ n, Measurable (σ n)
  ac : ∀ n, μ.map (fun y => (Z n y, fun k => c (min k n) y))
    ≪ P.map (fun o => (Y n o, fun k => σ (min k n) o))
  stopped : ∀ n, ∀ᵐ o ∂P, ∀ t, Y n o t
    = (X (min t (σ n o)) o, fun i => VL i (min t (σ n o)) o, fun i => VR i (min t (σ n o)) o)
  before : ∀ᵐ o ∂P, ∀ n, (σ n o : ℝ≥0∞) < ζ o
  eq : ∀ᵐ y ∂μ, ∀ n t, t ≤ c n y → (W t y, fun i => WL i t y, fun i => WR i t y) = Z n y t
  lt : ∀ᵐ y ∂μ, ∀ n, (c n y : ℝ≥0∞) < ζ' y
  life : ∀ y, ζ' y = ⨆ n, (c n y : ℝ≥0∞)

/-- **The singular line**, in the coordinates of the drive. -/
theorem exists_line_of_ordinaryDrive {nL nR : ℕ} {κ α β : ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {z : ℂ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {Br : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} {a : ℝ≥0} {T : ℕ → Ω → ℝ≥0} {B : ℝ}
    (hO : OrdinaryDrive κ ρL ρR vL₀ vR₀ z P 𝓕 X VL VR Br ζ a T B) (hκ : 0 < κ)
    (hz : 0 < z.im) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (_ : IsProbabilityMeasure μ)
      (h' : Ω' → DistOn upperHalfPlaneOpens) (W : ℝ≥0 → Ω' → ℝ) (WL : Fin nL → ℝ≥0 → Ω' → ℝ)
      (WR : Fin nR → ℝ≥0 → Ω' → ℝ) (ζ' : Ω' → ℝ≥0∞),
      Measurable h' ∧
      IsZeroBoundaryGFF upperHalfPlaneOpens
        (fun ω => h' ω - smoothDist upperHalfPlaneOpens (qU₀ κ α β ρL ρR z vL₀ vR₀)) μ ∧
      (∀ᵐ ω ∂μ, SingularPath vL₀ vR₀ ρL ρR z (fun t => W t ω) (fun i t => WL i t ω)
          (fun i t => WR i t ω) (ζ' ω) ∧
        traceFn (fun t => W t ω) 0 = 0 ∧
        ContinuousOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' ω →
          IsFilling (fwdHull (fun s : ℝ => W s.toNNReal ω) t)
            (traceFn (fun t => W t ω) '' Icc 0 t)) ∧
      (∃ (Z : ℕ → Ω' → C(ℝ≥0, DState nL nR)) (c : ℕ → Ω' → ℝ≥0)
          (Y : ℕ → Ω → C(ℝ≥0, DState nL nR)) (σ : ℕ → Ω → ℝ≥0),
        DriveAC P X VL VR ζ μ W WL WR ζ' Z c Y σ) ∧
      ∃ hX : IsMeasurableKilledDriving W WL WR ζ',
        ∀ (τ : Ω' → WithTop ℝ≥0) (hτ : IsStoppingTime (drivingFiltration μ hX) τ),
          (∀ᵐ ω ∂μ, (τ ω : ℝ≥0∞) < ζ' ω) →
          IsLocalSet (fun ω => fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0))
              h' μ ∧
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
                        ((τ ω).untopD 0 : ℝ≥0) φ : ℝ) : ℂ)) := by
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
  obtain ⟨hX, hloc⟩ := productCoupling_line (α := α) (β := β) hC hκ hstartL hstartR hform
  have hμ := hC.prob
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
  refine ⟨_, inferInstance, μ, hμ, Prod.snd, fun t p => (limPath Z t p.1).1,
    fun i t p => (limPath Z t p.1).2.1 i, fun i t p => (limPath Z t p.1).2.2 i,
    fun p => limLife c p.1, measurable_snd, hC.gff, ?_,
    ⟨fun n p => Z n p.1, fun n p => c n p.1, Y, winSeq P X VL VR ζ vL₀ vR₀ T e, ?_⟩, hX, hloc⟩
  · have h := hgood
    rw [← hC.fst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hfst : ∀ {p : SkelObs (DState nL nR) → Prop}, (∀ᵐ y ∂Q, p y) → ∀ᵐ q ∂μ, p q.1 := by
    intro p h
    rw [← hC.fst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hlt := LimitDrive.ae_lt_limLife hL hz (dens_zero_ae (α := α) (β := β) (a := a) hO.facts
    hO.ext hz) hO.path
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

end IGBlueprint.PrintedIV.R4A
