import IGBlueprint.Lib.N21_2FinPush
import MoT.S03A1AH
import MoT.S03F1G

/-!
# A1a, part O: the kernels of the text are of the class `Split`

The plane and the half-plane with a pin, the unit disk with a smooth pin, the zero boundary field on a disk, the mixed
field on a half-disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1
open QuantumZipper.K3 (discG)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

variable {U : Window} {K g : ℂ → ℂ → ℝ} {a : ℂ → ℝ}

/-- `Ker` follows from the rest. -/
theorem split_mk (hs : ∀ z w, K z w = K w z)
    (eq : ∀ z ∈ points U, ∀ w ∈ points U, K z w = -Real.log ‖z - w‖ + g z w - a z - a w)
    (harm : ∀ w ∈ points U, InnerProductSpace.HarmonicOnNhd (fun z => g z w) (points U))
    (gc : ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (points U ×ˢ points U)) (ac : ContinuousOn a (points U)) :
    Split U K g a := by
  refine ⟨⟨hs, fun φ ψ => ?_⟩, eq, harm, gc, ac⟩
  have h1 := (ker_kerC U).int φ ψ
  have h2 : Integrable (fun p : ℂ × ℂ => g p.1 p.2 * (φ p.1 * ψ p.2)) (volume.prod volume) := by
    have hK : IsCompact (tsupport φ ×ˢ tsupport ψ) := φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact
    have h3 : IntegrableOn (fun p : ℂ × ℂ => g p.1 p.2 * (φ p.1 * ψ p.2)) (tsupport φ ×ˢ tsupport ψ) (volume.prod volume) := by
      refine ContinuousOn.integrableOn_compact hK (ContinuousOn.mul (gc.mono (prod_mono φ.tsupport_subset ψ.tsupport_subset)) ?_)
      exact ((φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)).continuousOn
    refine h3.integrable_of_forall_notMem_eq_zero fun p hp => ?_
    rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp]; ring
    · rw [image_eq_zero_of_notMem_tsupport hp]; ring
  have h4 := (Lib.N4_6FieldCompose.integrable_mul_test ac φ).mul_prod (integrable_test ψ)
  have h5 := (integrable_test φ).mul_prod (Lib.N4_6FieldCompose.integrable_mul_test ac ψ)
  refine (((h1.add h2).sub h4).sub h5).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hz : p.1 ∈ points U
  · by_cases hw : p.2 ∈ points U
    · rw [eq _ hz _ hw]; unfold kerC; ring
    · rw [test_off ψ hw]; ring
  · rw [test_off φ hz]; ring

theorem harm_log {V : Set ℂ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ z ∈ V, f z ≠ 0) (c : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun z => -Real.log ‖f z‖ + c) V := fun z hz =>
  ((hf.analyticAt z).harmonicAt_log_norm (h z hz)).neg.add (InnerProductSpace.harmonicAt_const c)

theorem cont_log {X : Type*} [TopologicalSpace X] {V : Set X} {f : X → ℂ} (hf : Continuous f) (h : ∀ z ∈ V, f z ≠ 0) (c : ℝ) :
    ContinuousOn (fun z => -Real.log ‖f z‖ + c) V :=
  ((hf.norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (h z hz)).neg).add continuousOn_const

/-! ## Pins -/

theorem split_flat (hM : Flat U K) {σ : Measure ℂ} (hσ : IsPin U σ) : ∃ g, Split U (pinKer K σ) g (pot K σ) := by
  have hG := (good_of_pin hM hσ).cont
  set c := ∫ u, pot K σ u ∂σ with hc
  cases hM
  · refine ⟨fun _ _ => c, split_mk (fun z w => ?_) (fun z _ w _ => ?_) (fun w _ => ?_) continuousOn_const hG.continuousOn⟩
    · unfold pinKer; rw [kerC_symm]; ring
    · have e : kerC z w = -Real.log ‖z - w‖ := rfl
      unfold pinKer; rw [← hc, e]; ring
    · exact InnerProductSpace.harmonicOnNhd_const c
  · have h0 : ∀ z ∈ points hWin, ∀ w ∈ points hWin, z - star w ≠ 0 := by
      intro z hz w hw h
      have h1 : 0 < z.im := hz
      have h2 : 0 < w.im := hw
      have h3 := congrArg Complex.im h
      simp at h3; linarith
    refine ⟨fun z w => -Real.log ‖z - star w‖ + c, split_mk (fun z w => ?_) (fun z _ w _ => ?_) (fun w hw => ?_) ?_ hG.continuousOn⟩
    · unfold pinKer; rw [kerH_symm]; ring
    · unfold pinKer; rw [← hc]; unfold kerH; ring
    · exact harm_log (f := fun z => z - star w) (by fun_prop) (fun z hz => h0 z hz w hw) c
    · exact cont_log (f := fun p : ℂ × ℂ => p.1 - star p.2) (continuous_fst.sub (continuous_star.comp continuous_snd))
        (fun p hp => h0 _ hp.1 _ hp.2) c

theorem mem_dWin {z : ℂ} : z ∈ points dWin ↔ ‖z‖ < 1 := by
  change z ∈ interior IGBlueprint.D ↔ _
  rw [show IGBlueprint.D = Metric.ball (0 : ℂ) 1 from rfl, Metric.isOpen_ball.interior_eq]
  simp

theorem disk_ne {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : 1 - z * star w ≠ 0 := by
  intro h
  have h1 : ‖z * star w‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, norm_star] at h1
  nlinarith [norm_nonneg z, norm_nonneg w]

theorem potT_cont (ρ : Test dWin) : ContinuousOn (potT kerD ρ) (points dWin) := by
  have h1 : Continuous fun z => ∫ w, kerC z w * ρ w := by
    have h := ρ.hasCompactSupport.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous
      QuantumZipper.K3.locallyIntegrable_log_norm (μ := volume)
    refine h.neg.congr fun z => ?_
    unfold MeasureTheory.convolution
    rw [Pi.neg_apply, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, kerC]; ring
  have h2 : ContinuousOn (fun z => ∫ w, Real.log ‖1 - z * star w‖ * ρ w) (points dWin) := by
    refine continuousOn_integral_of_compact_support ρ.hasCompactSupport.isCompact ?_ fun z w _ hw => by
      rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    rintro ⟨z, w⟩ ⟨hz, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hw : w ∈ tsupport ρ
    · have h3 : (fun p : ℂ × ℂ => 1 - p.1 * star p.2) (z, w) ≠ 0 :=
        disk_ne (mem_dWin.1 hz) (mem_dWin.1 (ρ.tsupport_subset hw))
      refine ContinuousAt.mul (ContinuousAt.log ?_ (norm_ne_zero_iff.2 h3)) (ρ.continuous.comp continuous_snd).continuousAt
      exact (continuous_const.sub (continuous_fst.mul (continuous_star.comp continuous_snd))).norm.continuousAt
    · have h3 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), Real.log ‖1 - p.1 * star p.2‖ * ρ p.2 = 0 := by
        have : ∀ᶠ w' in 𝓝 w, w' ∉ tsupport ρ := (isClosed_tsupport ρ).isOpen_compl.mem_nhds hw
        filter_upwards [continuous_snd.continuousAt.eventually this] with p hp
        rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr (h3.mono fun p hp => hp.symm)
  refine (h1.continuousOn.sub h2).congr fun z hz => ?_
  change potT kerD ρ z = _ - _
  have hi : Integrable fun w => Real.log ‖1 - z * star w‖ * ρ w := by
    refine Lib.N4_6FieldCompose.integrable_mul_test (a := fun w => Real.log ‖1 - z * star w‖) ?_ ρ
    exact ContinuousOn.log (continuous_const.sub (continuous_const.mul continuous_star)).norm.continuousOn
      fun w hw => norm_ne_zero_iff.2 (disk_ne (mem_dWin.1 hz) (mem_dWin.1 hw))
  have hj : Integrable fun w => kerC z w * ρ w := by
    refine (integrable_kerC_one ρ.continuous ρ.hasCompactSupport z).congr (Eventually.of_forall fun w => ?_)
    simp only; rw [kerC_symm]
  unfold potT
  rw [← integral_sub hj hi]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [kerD, kerC]; ring

theorem split_disk (ρ : Test dWin) : ∃ g, Split dWin (pinT kerD ρ) g (potT kerD ρ) := by
  refine ⟨fun z w => -Real.log ‖1 - z * star w‖ + pair kerD ρ ρ, split_mk (fun z w => ?_) (fun z _ w _ => ?_) (fun w hw => ?_) ?_
    (potT_cont ρ)⟩
  · unfold pinT; rw [ker_kerD.symm]; ring
  · unfold pinT kerD; ring
  · exact harm_log (f := fun z => 1 - z * star w) (by fun_prop) (fun z hz => disk_ne (mem_dWin.1 hz) (mem_dWin.1 hw)) _
  · exact cont_log (f := fun p : ℂ × ℂ => 1 - p.1 * star p.2)
      (continuous_const.sub (continuous_fst.mul (continuous_star.comp continuous_snd)))
      (fun p hp => disk_ne (mem_dWin.1 hp.1) (mem_dWin.1 hp.2)) _

end MoT.S03A1A
