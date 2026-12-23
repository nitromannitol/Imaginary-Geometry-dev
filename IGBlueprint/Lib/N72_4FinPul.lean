import IGBlueprint.Lib.N72_4FinHrdDefs
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N72_3FinInj

/-!
# Node 72.4: from a graph over the window field to `recordGraph` (`pullStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec)

/-- The coordinate of the disk in turns. -/
def crc (w : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * ((w : ℂ) + fullTurn * z))

theorem crc_diff (w : ℝ) : Differentiable ℂ (crc w) := by unfold crc; fun_prop

theorem crc_norm (w : ℝ) (z : ℂ) : ‖crc w z‖ = Real.exp (-(fullTurn * z.im)) := by
  unfold crc; rw [Complex.norm_exp]; congr 1; simp

theorem crc_raw (w : ℝ) (z : ℂ) : pt (crc w z) = pt (Complex.exp (Complex.I * w) * value (raw (pt z))) := by
  have h : raw (pt z) = pt (Complex.exp (fullTurn * Complex.I * z)) := ite_eq_right (OnePoint.coe_ne_infty _)
  rw [h]
  show pt _ = pt (_ * Complex.exp _)
  rw [← Complex.exp_add]; unfold crc; congr 2; ring

theorem crc_inj {w : ℝ} {V : Window} (h : InjOn raw (onSphere V)) : InjOn (crc w) (points V) := by
  intro x hx y hy e
  have h1 := (crc_raw w x).symm.trans ((congrArg pt e).trans (crc_raw w y))
  have h2 := mul_left_cancel₀ (Complex.exp_ne_zero _) (OnePoint.coe_injective h1)
  have h3 : ∀ z : ℂ, raw (pt z) = pt (value (raw (pt z))) := fun z => by
    rw [show raw (pt z) = pt (Complex.exp (fullTurn * Complex.I * z)) from ite_eq_right (OnePoint.coe_ne_infty _)]; rfl
  exact OnePoint.coe_injective (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ((h3 x).trans ((congrArg pt h2).trans (h3 y).symm)))

theorem crc_maps {w : ℝ} {V : Window} (h : points V ⊆ H) : MapsTo (crc w) (points V) (points dWin) := by
  intro z hz
  have h1 : 0 < z.im := h hz
  have h2 : ‖crc w z‖ < 1 := by
    rw [crc_norm, Real.exp_lt_one_iff]
    have : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
    nlinarith
  have h3 : crc w z ∈ Metric.ball (0 : ℂ) 1 := by simpa using h2
  exact interior_maximal (fun y hy => by simpa [D] using hy) Metric.isOpen_ball h3

theorem pullStep : PullStep := by
  intro d p T s W B V J hV hr hF ⟨U, f, a, N, C, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hu : ∀ z ∈ points N.inside, ∃ v ∈ points V, f (pt z) = pt v := fun z hz => by
    obtain ⟨v, hv, e⟩ := h5 (h4.1.1.2.2.1.mapsTo ⟨z, h8 hz, rfl⟩); exact ⟨v, hv, e.symm⟩
  have hm : MapsTo (localCoord f) (points N.inside) (points V) := fun z hz => by
    obtain ⟨v, hv, e⟩ := hu z hz
    show value (f (pt z)) ∈ _; rw [e]; exact hv
  have hd : DifferentiableOn ℂ (localCoord f) (points N.inside) := fun z hz => by
    obtain ⟨v, hv, e⟩ := hu z hz
    exact (h4.1.1.2.2.2.2 z ⟨z, h8 hz, rfl⟩ (by rw [e]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hi : InjOn (localCoord f) (points N.inside) := fun z hz y hy e => by
    obtain ⟨v, hv, e1⟩ := hu z hz
    obtain ⟨v', hv', e2⟩ := hu y hy
    have e3 : v = v' := by
      have : value (f (pt z)) = value (f (pt y)) := e
      rw [e1, e2] at this; exact this
    exact OnePoint.coe_injective (h4.1.1.2.2.1.injOn ⟨z, h8 hz, rfl⟩ ⟨y, h8 hy, rfl⟩ (e1.trans ((congrArg pt e3).trans e2.symm)))
  have ha : ContinuousOn (fun z => -chi (dual p.K) * a z) (points N.inside) := continuousOn_const.mul (h6.1.mono h8)
  refine ⟨U, f, a, N, C, G, h1, h2, h3, h4, fun z hz => ?_, hr.mono h5, h6, h7, h8, ?_, h10⟩
  · obtain ⟨v, hv, rfl⟩ := h5 hz; exact ⟨v, hV hv, rfl⟩
  rw [h9]
  unfold coordField dfl
  refine (N4_6FieldCompose.pullAdd_comp (crc_diff _).differentiableOn (crc_inj hr) (crc_maps hV) (by fun_prop) hd hi hm ha _).trans ?_
  refine congrArg (fun q => pullAdd N.inside _ q (-d.field)) (funext fun z => ?_)
  ring

end IGBlueprint.Lib.N72_4Fin
