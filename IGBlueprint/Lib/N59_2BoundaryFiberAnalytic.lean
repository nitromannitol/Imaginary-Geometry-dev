import QuantumZipper.Proofs.Complex.BasicsReflection
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N59_2
open QuantumZipper

/-- A holomorphic injective chart cannot collapse a real interval to a
single boundary point, even when that point is not real. -/
theorem no_constant_boundary_interval {F : ℂ→ℂ} {x r : ℝ} (hr : 0<r)
    (hd : DifferentiableOn ℂ F (H∩ball (x:ℂ) r))
    (hi : InjOn F (H∩ball (x:ℂ) r))
    (hc : ContinuousOn F (Hbar∩ball (x:ℂ) r)) {p : ℂ}
    (he : ∀ z∈ball (x:ℂ) r,z.im=0 → F z=p) : False := by
  let g := fun z => F z-p
  obtain ⟨G,hGd,hGe,hGsym⟩ := CA.exists_reflection_extension (hd.sub_const p) (hc.sub continuousOn_const)
    (fun z hz hz0 => by simp [g,he z hz hz0])
  have hx : (x:ℂ)∈ball (x:ℂ) r := mem_ball_self hr
  have hclose : (x:ℂ)∈closure {z∈ball (x:ℂ) r | G z=(0:ℂ) ∧ z≠(x:ℂ)} := by
    let T := Complex.ofReal '' (Ioo x (x+r))
    have hxc : x∈closure (Ioo x (x+r)) := by
      rw [closure_Ioo (by linarith : x≠x+r)]
      exact ⟨le_rfl,by linarith⟩
    have hcT : (x:ℂ)∈closure T := Complex.continuous_ofReal.continuousAt.continuousWithinAt.mem_closure_image hxc
    apply closure_mono _ hcT
    rintro _ ⟨t,ht,rfl⟩
    have htB : (t:ℂ)∈ball (x:ℂ) r := by
      rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.2 ht.1)]
      linarith [ht.2]
    refine ⟨htB,?_,fun h => ht.1.ne' (Complex.ofReal_injective h)⟩
    rw [hGe ⟨by simp [Hbar],htB⟩]
    simp [g,he _ htB (by simp)]
  have hZero : EqOn G (fun _ => (0:ℂ)) (ball (x:ℂ) r) :=
    (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure analyticOnNhd_const
      (convex_ball _ _).isPreconnected hx (by
        apply closure_mono _ hclose
        intro z hz
        exact ⟨hz.2.1,hz.2.2⟩)
  let z : ℂ := (x:ℂ)+(r/2:ℝ)*I
  let w : ℂ := (x:ℂ)+(r/3:ℝ)*I
  have hz : z∈H∩ball (x:ℂ) r := by
    refine ⟨?_,?_⟩
    · change 0<z.im
      simp [z,hr]
    · rw [mem_ball,dist_eq_norm]
      simp [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] <;> linarith
  have hw : w∈H∩ball (x:ℂ) r := by
    refine ⟨?_,?_⟩
    · change 0<w.im
      simp [w,hr]
    · rw [mem_ball,dist_eq_norm]
      simp [w,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] <;> linarith
  have hgz := hZero hz.2
  have hgw := hZero hw.2
  rw [hGe ⟨(show 0<z.im from hz.1).le,hz.2⟩] at hgz
  rw [hGe ⟨(show 0<w.im from hw.1).le,hw.2⟩] at hgw
  have heq := hi hz hw ((sub_eq_zero.1 hgz).trans (sub_eq_zero.1 hgw).symm)
  have hh := congrArg Complex.im heq
  simp [z,w] at hh
  linarith

end IGBlueprint.Lib.N59_2
