import IGBlueprint.Lib.N37_3Away
import IGBlueprint.Lib.N37_3Kern0
import IGBlueprint.Lib.N26_2L
import LQGMetric.Complex.HarmonicComp
import InteractingSLE.Spec.Sec7.SideHeightHull
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.RS.KoebeLoewnerTime

/-!
# Node 37.3, the energy clause: the point values of the transported mean

The energy clause of `carried` compares the kernel mean with
`hvalue (a.active k (regular hWin u) s)`. On `H` this point value is the transported mean
`transMean k W s u = u ∘ unzip + χ · Im log g_s' ∘ unzip` (`hvalue_active`): the active field of
the deterministic field `regular u` is represented on `H` by it (`active_apply`, change of
variables `Chart.integral_mul_pushTest`), and it is harmonic on `H` as
`(u − couplingMean k W s 0) ∘ unzip` (Leo's `harmonicOnNhd_couplingMean`,
`harmonicOnNhd_comp_holo`).

**`awayEnergy_of_smooth`**: the energy clause follows from a smooth function on `ℂ` vanishing on
`ℝ`, with finite energy and weighted mass on `H`, equal on `H` to
`(1 − ψ)(meanK − transMean)` for a plateau `ψ` of the span.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N37_3A

open IGBlueprint QuantumZipper
open InteractingSLE (Chart)

/-- **The transported mean**: `u ∘ unzip` plus the log-derivative term of the active field. -/
def transMean (k : ℝ) (W : ℝ → ℝ) (t : ℝ) (u : ℂ → ℝ) (w : ℂ) : ℝ :=
  u (fwdMapInv W t w) + chi k * N37_3.logTerm W t w

theorem transMean_eq (k : ℝ) (W : ℝ → ℝ) (t : ℝ) (u : ℂ → ℝ) :
    transMean k W t u =
      (fun z => u z - InteractingSLE.couplingMean k W t (fun _ => 0) z) ∘ fwdMapInv W t := by
  funext w
  simp only [transMean, Function.comp_apply, InteractingSLE.couplingMean, N37_3.logTerm, chi]
  ring

theorem harmonic_transMean {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) (k : ℝ) {u : ℂ → ℝ} (hu : Harmonic H u) : Harmonic H (transMean k W t u) := by
  rw [transMean_eq]
  have hO : IsOpen (H \ fwdHull W t) := QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW ht
  have hcm : InnerProductSpace.HarmonicOnNhd (InteractingSLE.couplingMean k W t (fun _ => 0))
      (H \ fwdHull W t) :=
    InteractingSLE.Sec7.SideHeight.harmonicOnNhd_couplingMean hW ht
      (fun z _ => InnerProductSpace.harmonicAt_const 0)
  have hd : InnerProductSpace.HarmonicOnNhd
      (fun z => u z - InteractingSLE.couplingMean k W t (fun _ => 0) z) (H \ fwdHull W t) :=
    fun z hz => (hu z hz.1).sub (hcm z hz)
  exact LQGMetric.harmonicOnNhd_comp_holo hO QuantumZipper.isOpen_H hd
    (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht)
    fun w hw => QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hw

theorem continuousOn_transMean {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) (k : ℝ) {u : ℂ → ℝ} (hu : Harmonic H u) :
    ContinuousOn (transMean k W t u) H := fun z hz =>
  ((harmonic_transMean hW hW0 ht k hu) z hz).1.continuousAt.continuousWithinAt

/-- **The active field of a deterministic field is represented on `H` by the transported mean.** -/
theorem represents_active (a : Stage) (hW : Continuous a.toDrive.realDriver)
    (hW0 : a.toDrive.realDriver 0 = 0) (k : ℝ) {u : ℂ → ℝ} (hu : Harmonic H u) (s : ℝ≥0) :
    Represents (a.active k (regular hWin u) s) H
      (transMean k a.toDrive.realDriver s u) := by
  intro φ _
  have hc := N37_3.isConformal_lchart hW hW0 s.2
  have hul : LocallyIntegrableOn u (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hu z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  rw [N37_3.active_apply a hW hW0 k _ s φ, N25_2.regular_apply hul,
    Chart.integral_mul_pushTest hc φ u]
  have hcu : ContinuousOn u H := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
  have hcomp : ContinuousOn (fun w => u (fwdMapInv a.toDrive.realDriver (s : ℝ) w)) H :=
    hcu.comp
      (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 s.2).continuousOn
      fun w hw => QuantumZipper.RS.fwdMapInv_mem_H hW hW0 s.2 hw
  have h1 := N37_3.integrable_mul_test hcomp φ
  have h2 : Integrable fun w => chi k * N37_3.logTerm a.toDrive.realDriver (s : ℝ) w * φ w := by
    have := (N37_3.integrable_mul_test (N37_3.continuousOn_logTerm hW hW0 s.2) φ).const_mul
      (chi k)
    refine this.congr (Eventually.of_forall fun w => ?_)
    show chi k * (N37_3.logTerm a.toDrive.realDriver (s : ℝ) w * φ w) =
      chi k * N37_3.logTerm a.toDrive.realDriver (s : ℝ) w * φ w
    ring
  show (∫ w, u (fwdMapInv a.toDrive.realDriver (s : ℝ) w) * φ w) +
      ∫ w, chi k * N37_3.logTerm a.toDrive.realDriver (s : ℝ) w * φ w =
    ∫ z, transMean k a.toDrive.realDriver (s : ℝ) u z * φ z
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show u (fwdMapInv a.toDrive.realDriver (s : ℝ) w) * φ w +
      chi k * N37_3.logTerm a.toDrive.realDriver (s : ℝ) w * φ w =
    (u (fwdMapInv a.toDrive.realDriver (s : ℝ) w) +
      chi k * N37_3.logTerm a.toDrive.realDriver (s : ℝ) w) * φ w
  ring

/-- **The point values of the active field of a deterministic field on `H`.** -/
theorem hvalue_active (a : Stage) (hW : Continuous a.toDrive.realDriver)
    (hW0 : a.toDrive.realDriver 0 = 0) (k : ℝ) {u : ℂ → ℝ} (hu : Harmonic H u) (s : ℝ≥0)
    {w : ℂ} (hw : w ∈ H) :
    hvalue (a.active k (regular hWin u) s) w = transMean k a.toDrive.realDriver s u w :=
  N26_2.hvalue_eq QuantumZipper.isOpen_H subset_rfl (harmonic_transMean hW hW0 s.2 k hu)
    (represents_active a hW hW0 k hu s) hw

/-- **The energy clause from a smooth function.** -/
theorem awayEnergy_of_smooth {A : Set ℝ} {M v : ℂ → ℝ} {ψ G : ℂ → ℝ}
    (hψ : plateau (Complex.ofReal '' A) ⊤ ψ 1) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hG0 : ∀ x : ℝ, G x = 0)
    (hE : IntegrableOn (fun z => ‖fderiv ℝ G z‖ ^ 2) (points hWin))
    (hD : IntegrableOn (fun z => G z ^ 2 / (1 + ‖z‖ ^ 2)) (points hWin))
    (hGv : ∀ z ∈ H, G z = (1 - ψ z) * (M z - v z)) : awayEnergy A (M - v) :=
  ⟨ψ, hψ, dirichletMember_of_smooth hG hG0 hE hD fun z hz => (hGv z hz).symm⟩

/-- **The energy clause of `carried` for the mean `u₀`, reduced to a smooth function.** For a
stage with continuous driver from `0`, it suffices to find a plateau `ψ` of the span and a smooth
`G` on `ℂ` vanishing on `ℝ`, with finite energy and weighted mass on `H`, equal on `H` to
`(1 − ψ)(meanK − transMean)`. -/
theorem awayEnergy_u0 {k : ℝ} {w : Word} {u : ℂ → ℝ} (hu : Harmonic H u) {a : Stage}
    (hW : Continuous a.toDrive.realDriver) (hW0 : a.toDrive.realDriver 0 = 0) {ψ G : ℂ → ℝ}
    (hψ : plateau (Complex.ofReal '' RootData.span a (N37_3K0.lifeT a)) ⊤ ψ 1)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hG0 : ∀ x : ℝ, G x = 0)
    (hE : IntegrableOn (fun z => ‖fderiv ℝ G z‖ ^ 2) (points hWin))
    (hD : IntegrableOn (fun z => G z ^ 2 / (1 + ‖z‖ ^ 2)) (points hWin))
    (hGv : ∀ z ∈ H, G z = (1 - ψ z) * (N37_3K0.meanK k w a z -
      transMean k a.toDrive.realDriver (N37_3K0.lifeT a) u z)) :
    awayEnergy (RootData.span a (N37_3K0.lifeT a)) (N37_3K0.meanK k w a -
      hvalue (a.active k (regular hWin u) (N37_3K0.lifeT a))) :=
  awayEnergy_of_smooth hψ hG hG0 hE hD fun z hz => by
    rw [hGv z hz, hvalue_active a hW hW0 k hu _ hz]

end IGBlueprint.Lib.N37_3A
