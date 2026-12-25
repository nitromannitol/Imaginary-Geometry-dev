import IGBlueprint.Lib.PrintedR4ALine
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N27_1RefTail
import InteractingSLE.Spec.Supplement.SB2DrvShift
import QuantumZipper.Proofs.Zipper.PStarAreaCoord

/-!
# Existence of the singular line, from the ordinary drive of the flow line

The line built in the coordinates of the drive is moved to its starting point, and its field is
identified in law. The hypothesis is that the ordinary drive with the force points and weights of
the flow line from `x`, seen from the point `z - x`, has the properties listed in `OrdinaryDrive`.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology Complex
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

theorem flowShift_zero_const (α β : ℝ) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    flowShift α β (fun _ => 0) 0 z w = 0 := by
  have hc : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have hK : fwdHull (fun _ => (0 : ℝ)) 0 = ∅ := QuantumZipper.RS.fwdHull_zero_eq_empty hc
  have hm : ∀ v ∈ H, fwdMap (fun _ => (0 : ℝ)) 0 v = v := fun v hv => by
    rw [InteractingSLE.Ito.fwdMap_zero_eq_sub _ (show 0 < v.im from hv)]; simp
  have hz' : z ∈ H \ fwdHull (fun _ => (0 : ℝ)) 0 := by rw [hK, sdiff_empty]; exact hz
  have hw' : w ∈ H \ fwdHull (fun _ => (0 : ℝ)) 0 := by rw [hK, sdiff_empty]; exact hw
  have hq : quotLog (fun _ => (0 : ℝ)) 0 z w = 0 := by
    rw [quotLog_eq hc rfl le_rfl hz' hw', intervalIntegral.integral_same, neg_zero]
  simp only [flowShift, hq, hm z hz, hm w hw, zero_im, zero_re]
  ring

theorem qU₀_apply {nL nR : ℕ} (κ α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (vL₀ : Fin nL → ℝ)
    (vR₀ : Fin nR → ℝ) {z v : ℂ} (hz : 0 < z.im) (hv : v ∈ H) :
    qU₀ κ α β ρL ρR z vL₀ vR₀ v
      = stateExt κ ρL ρR (0, vL₀, vR₀) v + mirrorPart α β z v := by
  unfold qU₀ singU
  rw [QuantumZipper.E6.fwdMapInv_zero_eq_self continuous_const rfl hv,
    flowShift_zero_const α β (show z ∈ H from hz) hv, zero_add]

theorem mirrorPart_sub_real (α β x : ℝ) (z y : ℂ) :
    mirrorPart α β (z - x) (y - x) = mirrorPart α β z y := by
  have e : y - (x : ℂ) - conj (z - (x : ℂ)) = y - conj z := by
    rw [map_sub, conj_ofReal]; ring
  unfold mirrorPart
  rw [e]

theorem continuousOn_mirrorPart (α β : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ContinuousOn (mirrorPart α β z) H := by
  intro w hw
  have him : 0 < (w - conj z).im := by
    rw [sub_im, conj_im, sub_neg_eq_add]
    exact add_pos hw hz
  have hsub : ContinuousAt (fun w : ℂ => w - conj z) w := continuousAt_id.sub continuousAt_const
  have harg : ContinuousAt (fun w : ℂ => (w - conj z).arg) w :=
    ContinuousAt.comp (g := arg) (continuousAt_arg (Or.inr him.ne')) hsub
  have hne : w - conj z ≠ 0 := fun h => by rw [h] at him; exact lt_irrefl _ him
  have hlog : ContinuousAt (fun w : ℂ => Real.log ‖w - conj z‖) w :=
    hsub.norm.log (norm_ne_zero_iff.2 hne)
  exact ((continuousAt_const.mul harg).add (continuousAt_const.mul hlog)).continuousWithinAt

theorem flowField_translate_back (x c : ℝ) (g : DistOn upperHalfPlaneOpens) :
    Exist.flowField x c (Exist.flowField (-x) (-c) g) = g := by
  ext φ
  have e : Chart.pushTest (Exist.isConformal_shiftChart (-x))
      (Chart.pushTest (Exist.isConformal_shiftChart x) φ) = φ := by
    ext w
    rw [Exist.pushTest_shiftChart_apply, Exist.pushTest_shiftChart_apply]
    congr 1
    push_cast
    ring
  have hi : ∫ w, Chart.pushTest (Exist.isConformal_shiftChart x) φ w = ∫ w, φ w := by
    rw [show (⇑(Chart.pushTest (Exist.isConformal_shiftChart x) φ)) = fun w => φ (w - x) from
      funext (Exist.pushTest_shiftChart_apply x φ)]
    exact integral_sub_right_eq_self (fun w => φ w) (x : ℂ)
  rw [Exist.flowField_apply, Exist.flowField_apply, e, hi]
  ring

/-- `SingularLine` with its driving function `W` and force points `VL`, `VR` given (the definition of
the statement table of the drive law, repeated here). -/
def SingularDrive (κ α β : ℝ) (b : Steps) (x θ : ℝ) (z : ℂ) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ) : Prop :=
  let xL := InteractingSLE.flowLineXL b.value b.changes x
  let xR := InteractingSLE.flowLineXR b.value b.changes x
  let ρL := InteractingSLE.flowLineRhoL κ b.value b.changes x θ
  let ρR := InteractingSLE.flowLineRhoR κ b.value b.changes x θ
  ∃ h' : Ω → HField,
    (∀ ω, InteractingSLE.IsTranslateAddConst x (θ * QuantumZipper.chiC κ) (h ω) (h' ω)) ∧
    Measurable h' ∧
    (∀ᵐ ω ∂P,
      SingularPath xL xR ρL ρR (z - x) (fun t => W t ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (ζ ω) ∧
      η ω 0 = x ∧ ContinuousOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
        InteractingSLE.IsFilling (QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω) t)
          ((fun s => η ω s - x) '' Icc 0 t)) ∧
    ∃ hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ,
      ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ),
        (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) →
        InteractingSLE.IsLocalSet (fun ω => QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω)
            ((τ ω).untopD 0 : ℝ≥0)) h' P ∧
          ∀ u : Ω → ℂ → ℝ,
            (∀ ω, InteractingSLE.IsBoundedHarmonicExtension
                (InteractingSLE.forceBoundaryData κ ρL ρR
                  (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                  (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
                (InteractingSLE.forceJumpSet
                  (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                  (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
                (u ω)) →
            ∀ φ : LQGMetric.TestOn InteractingSLE.upperHalfPlaneOpens, ∀ᵐ ω ∂P,
              Disjoint (tsupport φ) (QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω)
                  ((τ ω).untopD 0 : ℝ≥0)) →
                condExp hτ.measurableSpace P
                    (fun ω' => Complex.exp (Complex.I * (h' ω' φ : ℂ))) ω =
                  Complex.exp (Complex.I * ((∫ w, singularMean κ α β
                      (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u ω) (z - x) w
                        * φ w : ℝ) : ℂ) -
                    (((1 / 2 : ℝ) * InteractingSLE.loewnerGreenEnergy (fun s : ℝ => W s.toNNReal ω)
                      ((τ ω).untopD 0 : ℝ≥0) φ : ℝ) : ℂ))

/-- **Existence of the singular line**, given the ordinary drive of the flow line. -/
theorem singular_line_exists_of_drive_full (k α β x θ : ℝ) (z : ℂ) (hk : flowing k)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {X Br : ℝ≥0 → Ω → ℝ}
    {VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {ζ₀ : Ω → ℝ≥0∞} {a : ℝ≥0} {T : ℕ → Ω → ℝ≥0} {B : ℝ}
    (hO : OrdinaryDrive k (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
      (InteractingSLE.flowLineRhoR k b.value b.changes x θ)
      (InteractingSLE.flowLineXL b.value b.changes x)
      (InteractingSLE.flowLineXR b.value b.changes x) (z - x) P 𝓕 X VL VR Br ζ₀ a T B) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (h : Ω' → HField) (η : Ω' → ℝ≥0 → ℂ) (ζ : Ω' → ℝ≥0∞) (W : ℝ≥0 → Ω' → ℝ)
      (WL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω' → ℝ)
      (WR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω' → ℝ)
      (Z : ℕ → Ω' → C(ℝ≥0, DState (InteractingSLE.flowLineNL b.value b.changes x)
        (InteractingSLE.flowLineNR b.value b.changes x)))
      (c : ℕ → Ω' → ℝ≥0)
      (Y : ℕ → Ω → C(ℝ≥0, DState (InteractingSLE.flowLineNL b.value b.changes x)
        (InteractingSLE.flowLineNR b.value b.changes x)))
      (σ : ℕ → Ω → ℝ≥0),
      Measurable h ∧ HasLawOn P' h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularDrive k α β b x θ z P' h η ζ W WL WR ∧
      DriveAC P X VL VR ζ₀ P' W WL WR ζ Z c Y σ := by
  have hzx : 0 < (z - (x : ℂ)).im := by simpa using hz
  obtain ⟨Ω', _, μ, hμ, h', W, WL, WR, ζ', hm, hgff, hpath, hac, hX, hloc⟩ :=
    exists_line_of_ordinaryDrive (α := α) (β := β) hO hk.1 hzx
  set c : ℝ := θ * QuantumZipper.chiC k with hc
  set m : ℂ → ℝ := mirrorMean b α β z with hmdef
  have hex : ∃ u, IsBoundedHarmonicExtension b.value b.changes u := by
    obtain ⟨u, hu, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
    exact ⟨u, hu⟩
  have hmean : IsBoundedHarmonicExtension b.value b.changes b.mean := Classical.epsilon_spec hex
  have hmcont : ContinuousOn m H := by
    refine ContinuousOn.add ?_ (continuousOn_mirrorPart α β hz)
    exact fun w hw => (hmean.1 w hw).1.continuousAt.continuousWithinAt
  have hmloc : LocallyIntegrableOn m (points hWin) :=
    hmcont.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hmeas : Measurable fun ω => Exist.flowField (-x) (-c) (h' ω) :=
    (Exist.measurable_flowField _ _).comp hm
  have hext : IsBoundedHarmonicExtension b.value b.changes b.mean := hmean
  have hst := extension_stateExt (κ := k) (ρL := InteractingSLE.flowLineRhoL k b.value b.changes x θ)
    (ρR := InteractingSLE.flowLineRhoR k b.value b.changes x θ)
    (0, InteractingSLE.flowLineXL b.value b.changes x,
      InteractingSLE.flowLineXR b.value b.changes x)
  simp only [sub_zero] at hst
  have heq := Exist.eqOn_flowLine_harmonicExtension hk.1 hb x θ hext hst
  have hmq : ∀ y ∈ H, qU₀ k α β (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
      (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
      (InteractingSLE.flowLineXL b.value b.changes x)
      (InteractingSLE.flowLineXR b.value b.changes x) (y - x) = m y + c := by
    intro y hy
    have hyx : y - (x : ℂ) ∈ H := by
      show 0 < (y - (x : ℂ)).im
      rw [sub_im, ofReal_im, sub_zero]
      exact hy
    have h1 : stateExt k (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
        (InteractingSLE.flowLineRhoR k b.value b.changes x θ)
        (0, InteractingSLE.flowLineXL b.value b.changes x,
          InteractingSLE.flowLineXR b.value b.changes x) (y - x) = b.mean y + c := by
      have h2 := heq hyx
      simp only [sub_add_cancel] at h2
      exact h2
    rw [qU₀_apply _ _ _ _ _ _ _ hzx hyx, h1, mirrorPart_sub_real, hmdef]
    show b.mean y + c + mirrorPart α β z y = b.mean y + mirrorPart α β z y + c
    ring
  have hzb : IsZeroBoundaryGFF hWin
      (fun ω => Exist.flowField (-x) (-c) (h' ω) - regular hWin m) μ := by
    have htr := InteractingSLE.Theorem14.SB.Lv.Shift.isZeroBoundaryGFF_translate hgff x
    have e : (fun ω => Exist.flowField (-x) (-c) (h' ω) - regular hWin m)
        = fun ω => Exist.flowField (-x) 0 (h' ω - smoothDist upperHalfPlaneOpens
          (qU₀ k α β (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
            (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
            (InteractingSLE.flowLineXL b.value b.changes x)
            (InteractingSLE.flowLineXR b.value b.changes x))) := by
      funext ω
      ext φ
      have hqc : ContinuousOn (qU₀ k α β (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
          (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
          (InteractingSLE.flowLineXL b.value b.changes x)
          (InteractingSLE.flowLineXR b.value b.changes x)) H := fun w hw =>
        (harmonicOnNhd_qU₀ hzx w hw).1.continuousAt.continuousWithinAt
      set ψ := Chart.pushTest (Exist.isConformal_shiftChart (-x)) φ with hψ
      have hψv : ∀ w, ψ w = φ (w + x) := fun w => by
        rw [hψ, Exist.pushTest_shiftChart_apply]
        congr 1
        push_cast
        ring
      have hsd : smoothDist upperHalfPlaneOpens
          (qU₀ k α β (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
            (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
            (InteractingSLE.flowLineXL b.value b.changes x)
            (InteractingSLE.flowLineXR b.value b.changes x)) ψ
          = (∫ y, m y * φ y) + c * ∫ y, φ y := by
        rw [SupercriticalConformalCovariance.GM24.smoothDist_apply
          (B := upperHalfPlaneOpens) hqc]
        have e1 : (fun w => ψ w * qU₀ k α β
              (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
              (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
              (InteractingSLE.flowLineXL b.value b.changes x)
              (InteractingSLE.flowLineXR b.value b.changes x) w)
            = fun w => (fun y => φ y * qU₀ k α β
              (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
              (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
              (InteractingSLE.flowLineXL b.value b.changes x)
              (InteractingSLE.flowLineXR b.value b.changes x) (y - x)) (w + x) := by
          funext w
          simp only [hψv, add_sub_cancel_right]
        rw [e1, integral_add_right_eq_self (fun y => φ y * qU₀ k α β
          (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
          (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
          (InteractingSLE.flowLineXL b.value b.changes x)
          (InteractingSLE.flowLineXR b.value b.changes x) (y - x)) (x : ℂ)]
        have e2 : (fun y => φ y * qU₀ k α β
              (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
              (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
              (InteractingSLE.flowLineXL b.value b.changes x)
              (InteractingSLE.flowLineXR b.value b.changes x) (y - x))
            = fun y => m y * φ y + c * φ y := by
          funext y
          by_cases hy : y ∈ H
          · rw [hmq y hy]; ring
          · have : φ y = 0 := image_eq_zero_of_notMem_tsupport
              (fun hs => hy (φ.tsupport_subset hs))
            rw [this]; ring
        have hmi : Integrable fun y => m y * φ y :=
          InteractingSLE.Coupling.MartMeans2.integrable_mul_test_of_continuousOn (S := H) hmcont φ φ.tsupport_subset
        have hφi : Integrable fun y => φ y :=
          φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
        rw [e2, integral_add hmi (hφi.const_mul c), integral_const_mul]
      rw [sub_apply, IGBlueprint.Lib.N25_2.regular_apply hmloc φ, Exist.flowField_apply, Exist.flowField_apply,
        sub_apply, ← hψ, hsd]
      ring
    rw [e]
    exact htr
  have hG : GFF μ (fun ω => Exist.flowField (-x) (-c) (h' ω)) m :=
    (IGBlueprint.Lib.N25_2.gff_iff hmloc).2 ⟨hμ, hmeas, hzb⟩
  obtain ⟨Zs, cs, Ys, σs, hac⟩ := hac
  refine ⟨Ω', inferInstance, μ, hμ, fun ω => Exist.flowField (-x) (-c) (h' ω),
    fun ω t => (x : ℂ) + traceFn (fun s => W s ω) t, ζ', W, WL, WR, Zs, cs, Ys, σs, hmeas,
    ⟨hmeas.aemeasurable,
      IGBlueprint.Lib.N27_1.map_eq_gffLaw_of IGBlueprint.Lib.N27_1.RefTail.hWin_adm hmloc hG⟩,
    ⟨h', fun ω => ?_, hm, ?_, hX, hloc⟩, hac⟩
  · have h1 := Exist.isTranslateAddConst_flowField x c (Exist.flowField (-x) (-c) (h' ω))
    rwa [flowField_translate_back] at h1
  · filter_upwards [hpath] with ω hω
    obtain ⟨h1, h2, h3, h4⟩ := hω
    refine ⟨h1, by simp [h2], continuousOn_const.add h3, fun t ht => ?_⟩
    have e : (fun s => (x : ℂ) + traceFn (fun s => W s ω) s - (x : ℂ))
        = traceFn (fun s => W s ω) := by
      funext s; ring
    rw [e]
    exact h4 t ht

/-- **Existence of the singular line**, given the ordinary drive of the flow line. -/
theorem singular_line_exists_of_drive (k α β x θ : ℝ) (z : ℂ) (hk : flowing k)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {X Br : ℝ≥0 → Ω → ℝ}
    {VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {ζ₀ : Ω → ℝ≥0∞} {a : ℝ≥0} {T : ℕ → Ω → ℝ≥0} {B : ℝ}
    (hO : OrdinaryDrive k (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
      (InteractingSLE.flowLineRhoR k b.value b.changes x θ)
      (InteractingSLE.flowLineXL b.value b.changes x)
      (InteractingSLE.flowLineXR b.value b.changes x) (z - x) P 𝓕 X VL VR Br ζ₀ a T B) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (h : Ω' → HField) (η : Ω' → ℝ≥0 → ℂ) (ζ : Ω' → ℝ≥0∞),
      Measurable h ∧ HasLawOn P' h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularLine k α β b x θ z P' h η ζ := by
  obtain ⟨Ω', _, μ, hμ, h, η, ζ, W, WL, WR, -, -, -, -, h1, h2, h3, -⟩ :=
    singular_line_exists_of_drive_full k α β x θ z hk hz b hb hO
  obtain ⟨h', h4, h5, h6⟩ := h3
  exact ⟨Ω', inferInstance, μ, hμ, h, η, ζ, h1, h2, h', W, WL, WR, h4, h5, h6⟩

end IGBlueprint.PrintedIV.R4A
