import IGBlueprint.Lib.N24_3OldPointTransfer
import IGBlueprint.Lib.N24_3UniformOldArc
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A jointly continuous compact collar family preserves uniform
convergence of the genuine interior trajectories to the circular
boundary track, even when the two clocks differ. -/
theorem uniform_landing_of_compact_family {I : Set ℝ} {K : Set ℂ}
    (hI : IsCompact I) (hK : IsCompact K) {F : ℝ→ℂ→ℂ}
    (hF : ContinuousOn (fun x : ℝ × ℂ=>F x.1 x.2) (I×ˢK))
    {a : ℕ→ℝ→ℂ} {b : ℝ→ℂ}
    (ham : ∀ᶠ n in atTop,MapsTo (a n) I K) (hbm : MapsTo b I K)
    (ha : ∀ ε>0,∀ᶠ n in atTop,∀ u∈I,dist (a n u) (b u)<ε) :
    ∀ ε>0,∀ᶠ n in atTop,∀ u∈I,dist (F u (a n u)) (F u (b u))<ε := by
  intro ε hε
  have huc := (hI.prod hK).uniformContinuousOn_of_continuous hF
  obtain ⟨δ,hδ,hnear⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  filter_upwards [ham,ha δ hδ] with n hn hd u hu
  apply hnear (u,a n u) ⟨hu,hn hu⟩ (u,b u) ⟨hu,hbm hu⟩
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact hd u hu

/-- A uniform interior approximation of a separated circular
trajectory gives an automatically bounded radial field after a
single deterministic index shift. -/
theorem radial_uniform_bound_after_shift {W : Angle} {T : ℝ≥0}
    {θ : ℝ→ℝ} (hθ : ContinuousOn θ (Icc 0 (T:ℝ)))
    (hW : ContinuousOn (fun t : ℝ=>W t.toNNReal) (Icc 0 (T:ℝ)))
    (hsep : ∀ u∈Icc 0 (T:ℝ),0<Real.sin ((θ u-W u.toNNReal)/2))
    {Y : ℕ→ℝ→ℂ} (hY : ∀ n,MapsTo (Y n) (Icc 0 (T:ℝ)) D)
    (hlim : ∀ ε>0,∀ᶠ n in atTop,∀ u∈Icc 0 (T:ℝ),dist (Y n u) (cis (θ u))<ε) :
    ∃ N : ℕ,∃ M : ℝ,∀ n u,u∈Icc 0 (T:ℝ)→‖radField W u (Y (n+N) u)‖≤M := by
  let s := fun u=>Real.sin ((θ u-W u.toNNReal)/2)
  have hs : ContinuousOn s (Icc 0 (T:ℝ)) :=
    Real.continuous_sin.comp_continuousOn ((hθ.sub hW).div_const 2)
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 T.coe_nonneg) hs
  let m := s u
  have hm : 0< m := hsep _ hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim (m/2) (half_pos hm))
  refine ⟨N,2/m,fun n t ht=>?_⟩
  have hnear := hN (n+N) (Nat.le_add_left _ _) t ht
  rw [dist_eq_norm] at hnear
  have hσ : m≤ s t := hmin ht
  have hgap : m≤‖1-Y (n+N) t*cis (-W t.toNNReal)‖ := by
    have h := N20_2.le_norm_one_sub (hsep t ht).le (ζ:=Y (n+N) t)
      (show ‖Y (n+N) t-cis (θ t)‖≤Real.sin ((θ t-W t.toNNReal)/2)/2 by dsimp [s] at hσ; linarith)
    dsimp [s] at hσ
    linarith
  have hn : ‖Y (n+N) t‖<1 := mem_ball_zero_iff.1 (hY (n+N) ht)
  have hn' : ‖Y (n+N) t*cis (-W t.toNNReal)‖≤1 := by rw [norm_mul,norm_cis,mul_one];exact hn.le
  have hnum : ‖1+Y (n+N) t*cis (-W t.toNNReal)‖≤2 :=
    (norm_add_le _ _).trans (by rw [norm_one];linarith)
  unfold radField radQ
  rw [norm_mul,norm_div]
  have hdiv : ‖1+Y (n+N) t*cis (-W t.toNNReal)‖/‖1-Y (n+N) t*cis (-W t.toNNReal)‖≤2/m :=
    div_le_div₀ (by norm_num) hnum hm hgap
  apply (mul_le_of_le_one_left (by positivity) hn.le).trans
  exact hdiv

end IGBlueprint.Lib.N24_3
