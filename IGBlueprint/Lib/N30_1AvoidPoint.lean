import IGBlueprint.Lib.N30_1Disk
import Mathlib.Analysis.Convex.StrictConvexSpace

/-! A circular disk admits a simple interior crosscut between any distinct
boundary points while omitting an additional prescribed point. This lets
a spherical chart produce an auxiliary planar arc avoiding its pole. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1AvoidPoint

/-- The two sides of a straight chord both admit a simple bowed crosscut.
The real part of the affine coordinate along the chord is the time. -/
theorem exists_disk_crosscut_on_side {a b : ℂ} (ha : a ∈ sphere (0 : ℂ) 1)
    (hb : b ∈ sphere (0 : ℂ) 1) (hab : a ≠ b) (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ R : ℝ → ℂ, IsArcFrom R a b ∧ arcInt R ⊆ D ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 < σ * ((R t - a)/(b-a)).im := by
  have hn : b-a ≠ 0 := sub_ne_zero.2 hab.symm
  have hmid : (1/2 : ℝ) • a + (1/2 : ℝ) • b ∈ ball (0 : ℂ) 1 :=
    combo_mem_ball_of_ne (sphere_subset_closedBall ha) (sphere_subset_closedBall hb) hab
      (by norm_num) (by norm_num) (by norm_num)
  let d (ε : ℝ) := ((1/2 : ℝ) : ℂ)*a + ((1/2 : ℝ) : ℂ)*b + (ε*σ : ℝ)*I*(b-a)
  have hdc : Continuous d := by unfold d; fun_prop
  have hd0 : d 0 ∈ ball (0 : ℂ) 1 := by
    simpa [d,Complex.real_smul] using hmid
  obtain ⟨δ,hδ,hδd⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hdc) 0 hd0
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  have hεd : d ε ∈ ball (0 : ℂ) 1 := by
    apply hδd
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hε]
    dsimp [ε]
    linarith
  let R (t : ℝ) := ((1-t)^2 : ℝ) • a + (2*t*(1-t) : ℝ) • d ε + (t^2 : ℝ) • b
  have hRc : Continuous R := by unfold R; fun_prop
  have hR0 : R 0 = a := by simp [R]
  have hR1 : R 1 = b := by simp [R]
  have hcoord (t : ℝ) : (R t-a)/(b-a) = (t : ℂ)+(2*t*(1-t)*ε*σ : ℝ)*I := by
    unfold R d
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  have hinj : Function.Injective R := by
    intro t u he
    have hh := congrArg (fun z : ℂ => ((z-a)/(b-a)).re) he
    change ((R t-a)/(b-a)).re = ((R u-a)/(b-a)).re at hh
    rw [hcoord,hcoord] at hh
    simpa using hh
  have hRin (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : R t ∈ D := by
    have hd : ‖d ε‖ < 1 := mem_ball_zero_iff.1 hεd
    have ha' := mem_sphere_zero_iff_norm.1 ha
    have hb' := mem_sphere_zero_iff_norm.1 hb
    have hpos : 0 < 2*t*(1-t) := mul_pos (mul_pos (by norm_num) ht.1) (sub_pos.2 ht.2)
    apply mem_ball_zero_iff.2
    have htriangle := norm_add_le (((1-t)^2 : ℝ) • a + (2*t*(1-t) : ℝ) • d ε) ((t^2 : ℝ) • b)
    have htriangle' := norm_add_le (((1-t)^2 : ℝ) • a) ((2*t*(1-t) : ℝ) • d ε)
    have hbound : ‖R t‖ ≤ (1-t)^2+2*t*(1-t)*‖d ε‖+t^2 := by
      calc
        ‖R t‖ ≤ ‖((1-t)^2 : ℝ) • a‖ + ‖(2*t*(1-t) : ℝ) • d ε‖ + ‖((t^2 : ℝ) • b)‖ :=
          htriangle.trans (add_le_add_left htriangle' _)
        _ = _ := by rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
            Real.norm_of_nonneg hpos.le,Real.norm_of_nonneg (sq_nonneg _),ha',hb',mul_one,mul_one]
    exact hbound.trans_lt (by nlinarith [mul_lt_mul_of_pos_left hd hpos])
  refine ⟨R,⟨hRc.continuousOn,hinj.injOn,hR0,hR1⟩,image_subset_iff.2 hRin,?_⟩
  intro t ht
  rw [hcoord]
  simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add]
  have hcoef : 0 < 2*t*(1-t)*ε := mul_pos (mul_pos (mul_pos (by norm_num) ht.1) (sub_pos.2 ht.2)) hε
  have hs : 0 < σ^2 := sq_pos_of_ne_zero hσ
  have hEq : σ * (2*t*(1-t)*ε*σ) = (2*t*(1-t)*ε)*σ^2 := by ring
  rw [hEq]
  exact mul_pos hcoef hs

/-- A prescribed point is avoided by choosing the bowed crosscut on the
opposite side of the straight chord. -/
theorem exists_disk_crosscut_avoiding {a b : ℂ} (ha : a ∈ sphere (0 : ℂ) 1)
    (hb : b ∈ sphere (0 : ℂ) 1) (hab : a ≠ b) (p : ℂ) :
    ∃ R : ℝ → ℂ, IsArcFrom R a b ∧ arcInt R ⊆ D \ {p} := by
  let x := ((p-a)/(b-a)).im
  by_cases hx : 0 ≤ x
  · obtain ⟨R,hR,hD,hside⟩ := exists_disk_crosscut_on_side ha hb hab (-1) (by norm_num)
    refine ⟨R,hR,fun z hz => ⟨hD hz,?_⟩⟩
    obtain ⟨t,ht,rfl⟩ := hz
    intro he
    have hh := hside t ht
    rw [mem_singleton_iff.1 he] at hh
    change 0 < -1*x at hh
    linarith
  · obtain ⟨R,hR,hD,hside⟩ := exists_disk_crosscut_on_side ha hb hab 1 (by norm_num)
    refine ⟨R,hR,fun z hz => ⟨hD hz,?_⟩⟩
    obtain ⟨t,ht,rfl⟩ := hz
    intro he
    have hh := hside t ht
    rw [mem_singleton_iff.1 he] at hh
    change 0 < 1*x at hh
    linarith

end IGBlueprint.Lib.N30_1AvoidPoint
