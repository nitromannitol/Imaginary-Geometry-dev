import IGBlueprint.Lib.N26_3_PlaneCost
import IGBlueprint.Lib.N26_3_RingTest
import IGBlueprint.Lib.N26_3_PlaneRing
import IGBlueprint.Lib.N21_2PlaneCovVec

/-! 26.3: in the plane the sum of two ring tests gives a phase which is nearly a reading. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric

theorem plane_rings {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {k θ : ℝ} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hk : flowing k)
    (hu : b.U = ⊤) (hs : RaySample b (.flow k 0 0) P z θ h γ)
    (φ : Test b.U) (hr : resonant (Seed.flow k 0 0).r φ)
    {a r A B d : ℝ} {F G : PlaneTest} (hd : 0 ≤ d)
    (hF : RingTest F 0 a r d) (hG : RingTest G 0 A B d) (hz : ‖z‖ ≤ A)
    (u v : ℝ) (he : ∀ w, φ w = u * F (w-z) + v * G w) :
    Cost P (fun x => Ray.geometry b.U z (γ x)) (fun x => cis (h x φ))
      (|u| * d + |v| * d) := by
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, Real.log (r + ‖(0 : ℂ)‖) < t ∧ Real.log (B + ‖-z‖) < t := by
    refine ⟨max (Real.log (r + ‖(0 : ℂ)‖)) (Real.log (B + ‖-z‖)) + 1, ?_, ?_⟩
    · linarith [le_max_left (Real.log (r + ‖(0 : ℂ)‖)) (Real.log (B + ‖-z‖))]
    · linarith [le_max_right (Real.log (r + ‖(0 : ℂ)‖)) (Real.log (B + ‖-z‖))]
  have hd0 : 0 ≤ |u| * d + |v| * d :=
    add_nonneg (mul_nonneg (abs_nonneg _) hd) (mul_nonneg (abs_nonneg _) hd)
  refine plane_cost hk hu hs φ hr t hd0 (fun ψ hψ e hgen => ?_)
  have hv0 : points (⊤ : Window) = (fun w : ℂ => w + z) ⁻¹' points (⊤ : Window) := by
    ext w
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  obtain ⟨G', hG', -, -⟩ := shift_test (U := ⊤) (V := ⊤) hv0 G
  have h1 := ring_shift hF 0 u
  have h2 := ring_shift hG z v
  rw [sub_zero] at h1
  rw [zero_sub] at h2
  have e1 : (fun w => u * F (w + 0)) = fun w => (u • F : PlaneTest) w := by
    funext w
    rw [add_zero]
    rfl
  have e2 : (fun w => v * G (w + z)) = fun w => (v • G' : PlaneTest) w := by
    funext w
    rw [← hG' w]
    rfl
  rw [e1] at h1
  rw [e2] at h2
  have b1 := plane_ring hgen t (mul_nonneg (abs_nonneg u) hd) h1 (by simpa using h1.1.le) ht1
  have b2 := plane_ring hgen t (mul_nonneg (abs_nonneg v) hd) h2 (by rwa [norm_neg]) ht2
  have hsum : ∀ w, ψ w = (1 : ℝ) * (u • F : PlaneTest) w + (v • G' : PlaneTest) w := by
    intro w
    show ψ w = 1 * (u * F w) + v * G' w
    rw [hψ, he, hG', add_sub_cancel_right, one_mul]
  have hlin := N21_2.plane_covVec_linear hgen t (u • F) (v • G') ψ 1 hsum
  rw [one_smul] at hlin
  have hn : ‖covVec (e.outside t) ψ‖ ≤ |u| * d + |v| * d := by
    rw [hlin]
    exact (norm_add_le _ _).trans (add_le_add b1 b2)
  rw [show greenCov (e.outside t) ψ ψ = _ from N21_2.plane_greenCov_inner hgen t ψ ψ,
    real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

end IGBlueprint.Lib.N26_3
