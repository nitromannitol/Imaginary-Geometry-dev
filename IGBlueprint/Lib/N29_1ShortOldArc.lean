import IGBlueprint.Lib.ArcSurvive
import IGBlueprint.Marks
import IGBlueprint.Lib.N24_5H

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric ODE
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib

/-- A closed band of circle arguments separated from the driver survives
uniformly short intervals. The trajectory can be prescribed at any time
inside the interval, including either end. -/
theorem short_old_arc_from {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∃ τ > 0, ∀ (e : PlaneRay) (s t u₀ : ℝ), e.generated →
      s < t → u₀ ∈ Icc s t → t-s ≤ τ →
      (∀ u ∈ Icc s t, |e.U u-e.U u₀| ≤ ε/4) →
      ∀ x ∈ Icc ε (fullTurn-ε), ∃ g : ℝ → ℝ, g u₀+e.U u₀ = x ∧
        ∀ u ∈ Icc s t, |g u+e.U u-x| ≤ ε/2 ∧
          g u+e.U u ∈ Ioo 0 fullTurn ∧
          HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u := by
  let A := Icc (ε/2) (fullTurn-ε/2)
  have hA : A.Nonempty := ⟨π,by unfold A fullTurn; constructor <;> linarith⟩
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn hA
    (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
  let k := Real.sin (a/2)
  have hk : 0 < k := by
    have ha' : ε/2 ≤ a ∧ a ≤ fullTurn-ε/2 := ha
    unfold fullTurn at ha'
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ha'.1]) (by linarith [ha'.2])
  refine ⟨k*ε/4,by positivity,fun e s t u₀ he hst h₀ hτ hU x hx => ?_⟩
  let w := fun u : ℝ => -e.U u
  let z := x-e.U u₀-fullTurn
  have hW : ContinuousOn w (Icc s t) := (N24_5.continuous_U_of_generated he).neg.continuousOn
  have hL : 0 ≤ (1/k : ℝ) := by positivity
  have hPL : IsPicardLindelof (clampF w k) (⟨u₀,h₀⟩ : Icc s t) z
      ⟨1/k*(t-s),mul_nonneg hL (sub_nonneg.mpr hst.le)⟩ 0 ⟨1/k,hL⟩
      (Real.toNNReal (1/k+1/(k*k))) :=
    { lipschitzOnWith := fun u _ => (clampF_lipschitz w hk u).lipschitzOnWith
      continuousOn := fun _ _ => clampF_continuousOn hW hk _
      norm_le := fun u _ θ _ => by rw [Real.norm_eq_abs]; exact clampF_abs_le w hk u θ
      mul_max_le := by
        show 1/k*max (t-u₀) (u₀-s) ≤ 1/k*(t-s)-0
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith [h₀.1]) (by linarith [h₀.2])) hL }
  obtain ⟨θ,hθ0,hθball,hθd⟩ := pl_exists_mem hPL (mem_closedBall_self (by norm_num))
  let g := fun u => θ u+fullTurn
  refine ⟨g,by dsimp [g]; rw [hθ0]; dsimp [z]; ring,fun u hu => ?_⟩
  have hsmall : |θ u-z| ≤ ε/4 := by
    have h := mem_closedBall.1 (hθball u)
    rw [Real.dist_eq] at h
    refine h.trans ?_
    calc (1/k)*(t-s) ≤ (1/k)*(k*ε/4) := mul_le_mul_of_nonneg_left hτ hL
    _ = ε/4 := by field_simp
  have hgaps : |g u+e.U u-x| ≤ ε/2 := by
    rw [show g u+e.U u-x = (θ u-z)+(e.U u-e.U u₀) by dsimp [g,z]; ring]
    exact (abs_add_le _ _).trans (by linarith [hsmall,hU u hu])
  have hband : g u+e.U u ∈ A := by
    have h := abs_le.1 hgaps
    exact ⟨by linarith [hx.1,h.1],by linarith [hx.2,h.2]⟩
  have hk' := hmin hband
  have heq : (w u-θ u)/2 = π-(g u+e.U u)/2 := by dsimp [w,g,fullTurn]; ring
  have hs : k ≤ Real.sin ((w u-θ u)/2) := by rw [heq,Real.sin_pi_sub]; exact hk'
  have hd := (hθd u hu).congr_deriv (clampF_eq (w := w) hs)
  rw [heq,Real.cot_eq_cos_div_sin,Real.cos_pi_sub,Real.sin_pi_sub,neg_div,neg_neg] at hd
  refine ⟨hgaps,⟨by linarith [hband.1],by linarith [hband.2]⟩,?_⟩
  simpa only [Real.cot_eq_cos_div_sin] using hd.add_const fullTurn

theorem short_old_arc {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∃ τ > 0, ∀ (e : PlaneRay) (s t : ℝ), e.generated →
      s < t → t-s ≤ τ → (∀ u ∈ Icc s t, |e.U u-e.U s| ≤ ε/4) →
      ∀ x ∈ Icc ε (fullTurn-ε), ∃ y, e.oldPoint s t x y ∧ |y-x| ≤ ε/2 := by
  obtain ⟨τ,hτ,h⟩ := short_old_arc_from hε hεπ
  refine ⟨τ,hτ,fun e s t he hst ht hU x hx => ?_⟩
  obtain ⟨g,hg0,hg⟩ := h e s t s he hst ⟨le_rfl,hst.le⟩ ht hU x hx
  exact ⟨g t+e.U t,⟨g,hg0,rfl,fun u hu => (hg u hu).2⟩,(hg t ⟨hst.le,le_rfl⟩).1⟩

theorem short_old_arc_backward {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∃ τ > 0, ∀ (e : PlaneRay) (s t : ℝ), e.generated →
      s < t → t-s ≤ τ → (∀ u ∈ Icc s t, |e.U u-e.U t| ≤ ε/4) →
      ∀ y ∈ Icc ε (fullTurn-ε), ∃ x, e.oldPoint s t x y ∧ |x-y| ≤ ε/2 := by
  obtain ⟨τ,hτ,h⟩ := short_old_arc_from hε hεπ
  refine ⟨τ,hτ,fun e s t he hst ht hU y hy => ?_⟩
  obtain ⟨g,hg0,hg⟩ := h e s t t he hst ⟨hst.le,le_rfl⟩ ht hU y hy
  exact ⟨g s+e.U s,⟨g,rfl,hg0,fun u hu => (hg u hu).2⟩,(hg s ⟨le_rfl,hst.le⟩).1⟩

end IGBlueprint.Lib.N29_1
