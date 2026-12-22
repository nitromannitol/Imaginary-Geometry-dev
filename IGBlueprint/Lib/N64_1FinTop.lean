import IGBlueprint.Lib.N64_1FinDefs
import IGBlueprint.Lib.N60_2FinSep
import IGBlueprint.Lib.N60_2FinTurn

/-!
# Node 64.1: two logarithms with a common free point (`LogStep`)

`far_of_open`: as `N60_2Fin.far_of_free`, for any connected set `U` in place of the domain of the target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (lift_const)
open IGBlueprint.Lib.N60_2Fin (log_of_far norm_cis)

/-- A set in the closed disc does not separate `0` from `2`, if `0` is joined off it to a point of the circle which is not on it. -/
theorem far_of_open {A U : Set ℂ} (hK : IsClosed A) (hKn : ∀ z ∈ A, ‖z‖ ≤ 1) (hU : IsPreconnected U) (hUA : U ⊆ D \ A)
    (h0 : (0 : ℂ) ∈ U) {x : ℝ} (hpA : cis x ∉ A) (h : cis x ∈ closure U) : (2 : ℂ) ∈ connectedComponentIn Aᶜ 0 := by
  obtain ⟨ρ, hρ, hρA⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hpA
  obtain ⟨a', ha'V, ha'⟩ := Metric.mem_closure_iff.1 h ρ hρ
  have h3 : a' ∈ connectedComponentIn Aᶜ 0 := hU.subset_connectedComponentIn h0 (fun z hz => (hUA hz).2) ha'V
  have hpn : ‖cis x‖ = 1 := norm_cis x
  set b' : ℂ := ((1 + ρ/2 : ℝ) : ℂ) * cis x with hb'
  have hb'n : ‖b'‖ = 1 + ρ/2 := by rw [hb', norm_mul, hpn, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h4 : b' ∈ connectedComponentIn Aᶜ a' := by
    refine (convex_ball (cis x) ρ).isPreconnected.subset_connectedComponentIn (by rw [mem_ball, dist_comm]; exact ha') hρA ?_
    rw [mem_ball, dist_eq_norm, show b' - cis x = ((ρ/2 : ℝ) : ℂ) * cis x by rw [hb']; push_cast; ring, norm_mul, hpn, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have h5 : (2 : ℂ) ∈ connectedComponentIn Aᶜ b' := by
    refine (N74_1Cross.isPreconnected_compl_closedBall 0 zero_le_one).subset_connectedComponentIn ?_ ?_ (by simp)
    · intro h; rw [mem_closedBall_zero_iff, hb'n] at h; linarith
    · exact fun z hz h => hz (mem_closedBall_zero_iff.2 (hKn z h))
  rw [connectedComponentIn_eq h3, connectedComponentIn_eq h4]
  exact h5

theorem logStep : LogStep := by
  intro P Q a c e x U ha hce hP hQ A hn hU hUA h0 hxA hx s hs s' hs' y hy y' hy' e1 e2
  have hK : IsCompact A := (isCompact_Icc.image_of_continuousOn (Complex.continuous_exp.comp_continuousOn hP)).union
    (isCompact_Icc.image_of_continuousOn (Complex.continuous_exp.comp_continuousOn hQ))
  obtain ⟨L, hL, hL'⟩ := log_of_far hK hn (far_of_open hK.isClosed hn hU hUA h0 hxA hx)
  have mP : MapsTo (fun s => Complex.exp (P s)) (Icc 0 a) A := fun s hs => Or.inl ⟨s, hs, rfl⟩
  have mQ : MapsTo (fun y => Complex.exp (Q y)) (Icc c e) A := fun y hy => Or.inr ⟨y, hy, rfl⟩
  have kP : ∀ s ∈ Icc 0 a, L (Complex.exp (P s)) - P s = L (Complex.exp (P 0)) - P 0 := fun s hs =>
    lift_const (θ := P) (θ' := fun s => L (Complex.exp (P s))) ha hP
      (hL.comp (Complex.continuous_exp.comp_continuousOn hP) mP) (fun r hr => (hL' _ (mP hr)).symm) hs
  have hm : MapsTo (fun r => c + r) (Icc 0 (e - c)) (Icc c e) := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hQ' : ContinuousOn (fun r => Q (c + r)) (Icc 0 (e - c)) := hQ.comp (by fun_prop) hm
  have kQ : ∀ y ∈ Icc c e, L (Complex.exp (Q y)) - Q y = L (Complex.exp (Q c)) - Q c := fun y hy => by
    have := lift_const (θ := fun r => Q (c + r)) (θ' := fun r => L (Complex.exp (Q (c + r)))) (sub_nonneg.2 hce) hQ'
      (hL.comp (Complex.continuous_exp.comp_continuousOn hQ') fun r hr => mQ (hm hr)) (fun r hr => (hL' _ (mQ (hm hr))).symm)
      (t := y - c) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simpa using this
  have h1 := kP s hs
  have h2 := kP s' hs'
  have h3 := kQ y hy
  have h4 := kQ y' hy'
  rw [e1] at h1; rw [e2] at h2
  linear_combination h1 - h2 - h3 + h4

end IGBlueprint.Lib.N64_1Fin
