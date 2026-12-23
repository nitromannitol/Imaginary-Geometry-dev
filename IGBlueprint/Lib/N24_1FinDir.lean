import IGBlueprint.Lib.N24_1FinGau
import IGBlueprint.Lib.N24_3FinSrc
import IGBlueprint.Lib.N21_1SealedTest
import IGBlueprint.Lib.N2_2Proj

/-!
# Node 24.1: Dirichlet tests read through the opening chart

A half-plane function `f` of compact support is transported to the disk function `upD f = f ∘ f_o⁻¹`.
The Dirichlet energy is preserved, and the normalized Laplacian test of `f` is pushed to the
Dirichlet test of `upD f`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H dirichletEnergyOn zeroSpace)
open QuantumZipper.K3 (IsConformalOnto)
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.LocalSets (lapTest)

variable {o : Opening}

theorem D_eq : (dWin : Set ℂ) = D := coe_dWin

theorem f_inv_D (hz : 0 < o.z.im) {v : ℂ} (hv : v ∈ D) : o.f (o.inv v) = v ∧ o.inv v ∈ H := by
  obtain ⟨w, hw, hwv⟩ := (fbij hz).2.surjOn (show v ∈ (dWin : Set ℂ) by rw [D_eq]; exact hv)
  have hw' : 0 < w.im := hw
  rw [← hwv, inv_f hz hw'.le]
  exact ⟨rfl, hw⟩

theorem conf_f (hz : 0 < o.z.im) : IsConformalOnto o.f H D where
  isOpen := QuantumZipper.isOpen_H
  diffOn := (fbij hz).1
  injOn := (fbij hz).2.injOn
  image_eq := by rw [← D_eq]; exact (fbij hz).2.image_eq
  deriv_ne := fun z hz' =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H (fbij hz).1 (fbij hz).2.injOn hz'

theorem diffOn_inv (hz : 0 < o.z.im) : DifferentiableOn ℂ o.inv D := by
  intro v hv
  have hne : v ≠ o.poleImage := by
    intro h
    have h1 : ‖v‖ < 1 := by simpa [D] using hv
    rw [h, norm_pole hz] at h1
    exact lt_irrefl _ h1
  have e : o.inv = fun v => (v * star o.z - o.poleImage * o.z) / (v - o.poleImage) := rfl
  rw [e]
  have h1 : DifferentiableAt ℂ (fun v : ℂ => v * star o.z - o.poleImage * o.z) v :=
    (differentiableAt_fun_id.mul_const _).sub_const _
  have h2 : DifferentiableAt ℂ (fun v : ℂ => v - o.poleImage) v := differentiableAt_fun_id.sub_const _
  exact (h1.fun_div h2 (sub_ne_zero.2 hne)).differentiableWithinAt

theorem injOn_inv (hz : 0 < o.z.im) : InjOn o.inv D := fun v hv w hw h => by
  rw [← (f_inv_D hz hv).1, h, (f_inv_D hz hw).1]

theorem conf_inv (hz : 0 < o.z.im) : IsConformalOnto o.inv D H where
  isOpen := RadGen.isOpen_D
  diffOn := diffOn_inv hz
  injOn := injOn_inv hz
  image_eq := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (f_inv_D hz hv).2
    · intro hw
      have hw' : 0 < w.im := hw
      exact ⟨o.f w, f_mem_D hz hw', inv_f hz hw'.le⟩
  deriv_ne := fun _ hv =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn RadGen.isOpen_D (diffOn_inv hz) (injOn_inv hz) hv

theorem upD_mem (hz : 0 < o.z.im) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) :
    (fun v => if v ∈ D then f (o.inv v) else 0) ∈ zeroSpace D :=
  QuantumZipper.K3.precomp_mem_zeroSpace (conf_inv hz) (conf_f hz) (fun _ hv => (f_inv_D hz hv).1) hf

/-- The transport of a half-plane function of compact support to the disk. -/
def upD (hz : 0 < o.z.im) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) : DiskTest :=
  ⟨fun v => if v ∈ D then f (o.inv v) else 0, (upD_mem hz hf).1, (upD_mem hz hf).2.1, by
    rw [D_eq]; exact (upD_mem hz hf).2.2⟩

theorem upD_apply (hz : 0 < o.z.im) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) (v : ℂ) :
    upD hz hf v = if v ∈ D then f (o.inv v) else 0 := rfl

theorem upD_f (hz : 0 < o.z.im) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) {w : ℂ} (hw : w ∈ H) :
    upD hz hf (o.f w) = f w := by
  have hw' : 0 < w.im := hw
  rw [upD_apply, if_pos (f_mem_D hz hw'), inv_f hz hw'.le]

theorem tsupport_upD (hz : 0 < o.z.im) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) :
    tsupport (upD hz hf : ℂ → ℝ) ⊆ o.f '' tsupport f := by
  have hK : IsCompact (o.f '' tsupport f) :=
    hf.2.1.image_of_continuousOn ((fbij hz).1.continuousOn.mono hf.2.2)
  refine closure_minimal (fun v hv => ?_) hK.isClosed
  have hv' : upD hz hf v ≠ 0 := hv
  rw [upD_apply] at hv'
  have hvD : v ∈ D := by by_contra h; exact hv' (if_neg h)
  rw [if_pos hvD] at hv'
  exact ⟨o.inv v, subset_tsupport f hv', (f_inv_D hz hvD).1⟩

theorem energy_upD (hz : 0 < o.z.im) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) :
    dirichletEnergyOn D (upD hz hf) = dirichletEnergyOn H f :=
  QuantumZipper.K3.dirichletEnergyOn_eq_of_eqOn_comp (conf_inv hz) (upD_mem hz hf).1 hf.1
    fun v hv => if_pos hv

theorem negLap_of_mem {U : Window} (hU : (U : Set ℂ) ⊆ H) (f : zsSub (U : Set ℂ)) (z : ℂ) :
    lapTest U f z = negLap f.1 z := by
  rw [InteractingSLE.LocalSets.coe_lapTest (show U ≤ upperHalfPlaneOpens from hU),
    N2_2Integrand.negLap_eq (f.2.1.of_le (by norm_cast))]
  rfl

/-- **The Laplacian test of `f` is pushed to the Dirichlet test of the transported function.** -/
theorem dirTest_upD (hz : 0 < o.z.im) {U : Window} (hU : (U : Set ℂ) ⊆ H) (f : zsSub (U : Set ℂ))
    (hf : f.1 ∈ zeroSpace H) : dirTest (upD hz hf) = pushD hz (lapTest U f) := by
  ext v
  by_cases hv : v ∈ D
  · obtain ⟨h1, h2⟩ := f_inv_D hz hv
    have h3 := confPush_gen (fbij hz) (lapTest U f) (z := o.inv v) h2
    have hd0 := (conf_f hz).deriv_ne _ h2
    have hn : ‖deriv o.f (o.inv v)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd0)
    have h4 := N24_3Fin.negLap_comp (A := dWin) (V := H) QuantumZipper.isOpen_H
      (w := (upD hz hf : ℂ → ℝ)) (fun z _ => (upD_mem hz hf).1.contDiffAt) (g := o.f) (fbij hz).1 h2
      (show o.f (o.inv v) ∈ (dWin : Set ℂ) by rw [h1, D_eq]; exact hv)
    have h5 : negLap (fun x => upD hz hf (o.f x)) (o.inv v) = negLap f.1 (o.inv v) :=
      N22_1Fin.negLap_congr (by
        filter_upwards [QuantumZipper.isOpen_H.mem_nhds h2] with w hw
        exact upD_f hz hf hw)
    rw [h1] at h4
    rw [(N21_1Pair.disk_dirTest_spec _).1]
    have h6 : pushD hz (lapTest U f) v * ‖deriv o.f (o.inv v)‖ ^ 2 = negLap f.1 (o.inv v) := by
      have h7 : pushD hz (lapTest U f) (o.f (o.inv v)) * ‖deriv o.f (o.inv v)‖ ^ 2 =
        lapTest U f (o.inv v) := h3
      rw [h1] at h7
      rw [h7, negLap_of_mem hU]
    have h8 : ‖deriv o.f (o.inv v)‖ ^ 2 * negLap (upD hz hf) v =
        ‖deriv o.f (o.inv v)‖ ^ 2 * pushD hz (lapTest U f) v := by
      rw [← h4, h5, ← h6]; ring
    exact mul_left_cancel₀ hn h8
  · have h1 : ∀ φ : DiskTest, φ v = 0 := fun φ =>
      image_eq_zero_of_notMem_tsupport fun h => hv (D_eq ▸ φ.tsupport_subset h)
    rw [h1, h1]

theorem integral_upD (hz : 0 < o.z.im) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) (Ξ : HTest) :
    ∫ v, upD hz hf v * pushD hz Ξ v = ∫ w, f w * Ξ w := by
  rw [integral_pushD hz]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show upD hz hf (o.f w) * Ξ w = f w * Ξ w
  by_cases hw : w ∈ H
  · rw [upD_f hz hf hw]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hw (Ξ.tsupport_subset h), mul_zero, mul_zero]

theorem energy_smul' (U : Set ℂ) {f : ℂ → ℝ} (hf : Differentiable ℝ f) (s : ℝ) :
    dirichletEnergyOn U (s • f) = s ^ 2 * dirichletEnergyOn U f := by
  unfold QuantumZipper.dirichletEnergyOn
  have e : ∀ z, ‖fderiv ℝ (s • f) z‖ ^ 2 = s ^ 2 * ‖fderiv ℝ f z‖ ^ 2 := fun z => by
    rw [fderiv_const_smul (hf z), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [e]
  rw [integral_const_mul]; ring

/-- The normalized disk direction. -/
theorem dirPair_smul_upD (hz : 0 < o.z.im) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) (s : ℝ) :
    dirPair (points dWin) (s • upD hz hf : DiskTest) (s • upD hz hf : DiskTest) =
      s ^ 2 * dirichletEnergyOn H f := by
  have hd : Differentiable ℝ (upD hz hf : ℂ → ℝ) := (upD_mem hz hf).1.differentiable (by simp)
  have e1 : ((s • upD hz hf : DiskTest) : ℂ → ℝ) = s • (upD hz hf : ℂ → ℝ) := rfl
  have e2 : s • (upD hz hf : ℂ → ℝ) + s • (upD hz hf : ℂ → ℝ) = (2 * s) • (upD hz hf : ℂ → ℝ) := by
    rw [← add_smul]; congr 1; ring
  have e3 : points dWin = D := coe_dWin
  unfold dirPair
  rw [e1, e2, e3]
  show (dirichletEnergyOn D _ - dirichletEnergyOn D _ - dirichletEnergyOn D _) / 2 = _
  rw [energy_smul' D hd, energy_smul' D hd, energy_upD]
  ring

end IGBlueprint.Lib.N24_1Fin
