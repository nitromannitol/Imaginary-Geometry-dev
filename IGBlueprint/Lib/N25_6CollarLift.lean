import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N25_6LaunchReflection
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N29_1TurnConstant

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N5_3LiftBase

/-- Fix the branch on an analytic launch ball first, and continue it
through the simply connected upper half-plane. The two continuous
arguments coincide on their full common upper half-ball. -/
theorem exists_argument_with_collar {g G : ℂ→ℂ} {r W : ℝ}
    (hr : 0<r) (hg : ContinuousOn g H) (hgn : ∀ z∈H,g z≠0)
    (hG : ContinuousOn G (ball 0 r)) (hGn : ∀ z∈ball 0 r,G z≠0)
    (hEq : EqOn G g (ball 0 r∩H)) (hW : ArgOf W (G 0)) :
    ∃ δ δ₀ : ℂ→ℝ,ContinuousOn δ H∧(∀ z∈H,ArgOf (δ z) (g z))∧
      ContinuousOn δ₀ (ball 0 r)∧δ₀ 0=W∧
      (∀ z∈ball 0 r,ArgOf (δ₀ z) (G z))∧EqOn δ δ₀ (ball 0 r∩H) := by
  obtain ⟨δ₀,hδ₀,hδ₀zero,hδ₀arg⟩:=exists_arg_lift_convex
    (convex_ball (0:ℂ) r) hG hGn (mem_ball_self hr) hW
  let z : ℂ:=((r/2:ℝ):ℂ)*I
  have hzH : z∈H:=by
    show 0<z.im
    simpa [z,Complex.mul_im] using half_pos hr
  have hzB : z∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one,abs_of_pos (half_pos hr)]
    linarith
  have hzarg : ArgOf (δ₀ z) (g z) := by
    rw [←hEq ⟨hzB,hzH⟩];exact hδ₀arg z hzB
  obtain ⟨δ,hδ,hδz,hδarg⟩:=exists_arg_lift_convex convex_H hg hgn hzH hzarg
  refine ⟨δ,δ₀,hδ,hδarg,hδ₀,hδ₀zero,hδ₀arg,?_⟩
  apply arg_lifts_eqOn ((convex_ball (0:ℂ) r).inter convex_H).isPreconnected
    (hδ.mono inter_subset_right) (hδ₀.mono inter_subset_left)
    (fun w hw=>hδarg w hw.2) (fun w hw=>by rw [←hEq hw];exact hδ₀arg w hw.1)
    ⟨hzB,hzH⟩ hδz

/-- If a reflected disk coordinate has positive angular derivative on
the real launch interval, the two pinned arguments differ there by
exactly π/2, with no integer turn ambiguity. -/
theorem collar_argument_difference {G : ℂ→ℂ} {δ₀ θ₀ : ℂ→ℝ} {r W : ℝ}
    (hr : 0<r) (hδ : ContinuousOn δ₀ (ball 0 r))
    (hθ : ContinuousOn θ₀ (ball 0 r))
    (hδa : ∀ z∈ball 0 r,ArgOf (δ₀ z) (G z))
    (hθa : ∀ z∈ball 0 r,ArgOf (θ₀ z) (deriv G z))
    (hδ0 : δ₀ 0=W) (hθ0 : θ₀ 0=W+π/2)
    (hder : ∀ t∈Ioo (-r) r,∃ d : ℝ,0<d∧deriv G t=(d:ℂ)*I*G t) :
    ∀ t∈Ioo (-r) r,θ₀ t=δ₀ t+π/2 := by
  let A (t:ℝ):=θ₀ t-δ₀ t-π/2
  have hm : MapsTo (fun t:ℝ=>(t:ℂ)) (Ioo (-r) r) (ball 0 r) := by
    intro t ht;rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt];exact ht
  have hAc : ContinuousOn A (Ioo (-r) r) :=
    ((hθ.comp continuous_ofReal.continuousOn hm).sub (hδ.comp continuous_ofReal.continuousOn hm)).sub continuousOn_const
  have hAturn (t : ℝ) (ht : t∈Ioo (-r) r) : ∃ n:ℤ,A t=n*fullTurn := by
    obtain ⟨d,hd,he⟩:=hder t ht
    have hI : ArgOf (π/2) I := by
      rw [←Complex.arg_I]
      exact N4_2.argOf_arg Complex.I_ne_zero
    have harg:=N4_5X.argOf_mul (N4_5X.argOf_mul (N4_5X.argOf_pos hd) hI)
      (hδa t (hm ht))
    rw [←he] at harg
    have harg' : ArgOf (δ₀ t+π/2) (deriv G t) := by convert harg using 1 <;> ring
    obtain ⟨n,hn⟩:=ArcTurn.argOf_sub (hθa t (hm ht)) harg'
    exact ⟨n,by dsimp [A];linarith⟩
  have hA0 : A 0=0 := by simp [A,hδ0,hθ0]
  intro t ht
  have he:=N29_1.connected_turn_constant (U:=Ioo (-r) r) (d:=A)
    isPreconnected_Ioo hAc hAturn ht ⟨by linarith,hr⟩
  rw [hA0] at he
  dsimp [A] at he
  linarith

end IGBlueprint.Lib.N25_6
