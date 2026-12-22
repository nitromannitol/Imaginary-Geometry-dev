import IGBlueprint.Arrivals
import IGBlueprint.Traversals
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: the derivative angle of the composed chart at the target. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ChartDiagonal {x' : ℝ} (hx : x' ≠ 0) {q ψ : ℂ → ℂ}
    (hq : ContinuousOn q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H))) (hq0 : q 0 = 0)
    (hqi : InjOn q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (hqm : MapsTo q (insert (x' : ℂ) IGBlueprint.H) {w : ℂ | 0 < w.re})
    (hp : ContinuousOn ψ (insert (0 : ℂ) {w : ℂ | 0 < w.re}))
    {A B : ℂ × ℂ → ℝ} (ha : ContinuousOn A ((insert (0 : ℂ) {w : ℂ | 0 < w.re}) ×ˢ {w : ℂ | 0 < w.re}) ∧
      ∀ z ∈ (insert (0 : ℂ) {w : ℂ | 0 < w.re}), ∀ w ∈ {w : ℂ | 0 < w.re}, ArgOf (A (z,w)) (dd ψ z w))
    (hb : ContinuousOn B ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H))) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ArgOf (B (z,w)) (dd q z w))
    {α β : ℂ → ℝ} (hα : Lift {w : ℂ | 0 < w.re} ψ α)
    (hβ : Lift (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) q β) {R : ℝ} (hR : 0 < R)
    (haR : A (R,R) = α R) (hb0 : B (0,0) = β 0) :
    B (x',x') + A (q x',q x') = β x' + α (q x') := by
  have hDc : Convex ℝ {w : ℂ | 0 < w.re} := convex_halfSpace_re_gt 0
  have hRD : (R : ℂ) ∈ {w : ℂ | 0 < w.re} := by simpa using hR
  have hA1 : ContinuousOn (fun w : ℂ => A (w, w)) {w : ℂ | 0 < w.re} :=
    ha.1.comp (continuousOn_id.prodMk continuousOn_id) fun w hw => ⟨Or.inr hw, hw⟩
  have hA2 : ∀ w ∈ {w : ℂ | 0 < w.re}, ArgOf (A (w, w)) (deriv ψ w) := by
    intro w hw
    have h := ha.2 w (Or.inr hw) w hw
    rwa [show dd ψ w w = deriv ψ w from if_pos rfl] at h
  have hA := N5_3LiftBase.arg_lifts_eqOn (f := deriv ψ) hDc.isPreconnected hA1 hα.1 hA2 hα.2
    (z₀ := (R : ℂ)) hRD haR
  have h0J : (0 : ℂ) ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) := Or.inl rfl
  have hIH : Complex.I ∈ IGBlueprint.H := by
    show 0 < Complex.I.im
    simp
  have hstar : StarConvex ℝ Complex.I (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) := by
    intro y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with h | h
    · have hb1 : b = 1 := by linarith
      rw [← h, hb1, zero_smul, one_smul, zero_add]
      exact hy
    · refine Or.inr (Or.inr ?_)
      show 0 < (a • Complex.I + b • y).im
      have hy0 : 0 ≤ y.im := by
        rcases hy with rfl | rfl | hy
        · simp
        · simp
        · exact le_of_lt hy
      have e : (a • Complex.I + b • y).im = a + b * y.im := by simp
      rw [e]
      exact add_pos_of_pos_of_nonneg h (mul_nonneg hb hy0)
  have hJc : IsPreconnected (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) :=
    (hstar.isPathConnected (Or.inr (Or.inr hIH))).isConnected.isPreconnected
  have hB1 : ContinuousOn (fun z : ℂ => B (z, z))
      (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) :=
    hb.1.comp (continuousOn_id.prodMk continuousOn_id) fun z hz => ⟨hz, hz⟩
  have hB2 : ∀ z ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H), ArgOf (B (z, z)) (deriv q z) := by
    intro z hz
    have h := hb.2 z hz z hz
    rwa [show dd q z z = deriv q z from if_pos rfl] at h
  have hB := N5_3LiftBase.arg_lifts_eqOn (f := deriv q) hJc hB1 hβ.1 hB2 hβ.2
    (z₀ := (0 : ℂ)) h0J hb0
  have h1 := hB (show (x' : ℂ) ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) from
    Or.inr (Or.inl rfl))
  have h2 := hA (show q x' ∈ {w : ℂ | 0 < w.re} from hqm (Or.inl rfl))
  dsimp only at h1 h2
  rw [h1, h2]

end IGBlueprint.Lib.N27_1
