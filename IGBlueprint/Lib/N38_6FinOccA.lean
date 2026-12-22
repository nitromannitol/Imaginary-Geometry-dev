import IGBlueprint.Lib.N38_6FinDefs
import IGBlueprint.Lib.N21_1DiskPoissonRead
import IGBlueprint.Lib.N20_2ColC
import IGBlueprint.Lib.N20_2ColD
import QuantumZipper.Proofs.Thm18.LWExc2Poisson
import QuantumZipper.Proofs.Thm18.LWExcMaxPrin

/-!
# Node 38.6: the Poisson kernel of the tip on a fixed circle

`pk W t z` is the Poisson kernel of the uncovered part of the disk with pole at the tip, and `0` off that part. It is
continuous away from the tip and harmonic where it is positive. So if the tip is outside the circle of radius `ρ`, its mean on
that circle is at least its value `1` at the centre (`one_le_mean`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.Thm18Asm.LWFar

/-- The Poisson kernel with pole at the tip, read off the surviving disk as `0`. -/
def pk (W : Angle) (t : ℝ≥0) (z : ℂ) : ℝ :=
  if z ∈ radialDomain W t then (radQ (radialMap W t z * cis (-W t))).re else 0

variable {W : Angle} {t : ℝ≥0}

theorem pk_nonneg (z : ℂ) : 0 ≤ pk W t z := by
  unfold pk
  split_ifs with h
  · have hm := radialMap_mem h
    refine re_radQ_nonneg ?_
    rw [norm_mul, norm_cis, mul_one]
    exact mem_ball_zero_iff.1 hm
  · exact le_rfl

theorem pk_zero (hW : Continuous W) : pk W t 0 = 1 := by
  rw [pk, ite_eq_left (RadGen.zero_mem_radialDomain (RadSew.contW hW t)), RadGen.radialMap_zero (RadSew.contW hW t)]
  simp [radQ]

theorem pk_harmonic (hW : Continuous W) : HarmonicOnNhd (pk W t) (radialDomain W t) := by
  have hc := RadSew.contW hW t
  have hU := RadGen.isOpen_radialDomain hc
  have hg : DifferentiableOn ℂ (radialMap W t) (radialDomain W t) := fun z hz =>
    (N21_1Pair.radialMap_deriv_inverse hc hz).differentiableAt.differentiableWithinAt
  have hd : DifferentiableOn ℂ (fun z => radQ (radialMap W t z * cis (-W t))) (radialDomain W t) := by
    unfold radQ
    refine ((differentiableOn_const _).add (hg.mul_const _)).div ((differentiableOn_const _).sub (hg.mul_const _)) ?_
    intro z hz h0
    have h1 : ‖radialMap W t z * cis (-W t)‖ < 1 := by
      rw [norm_mul, norm_cis, mul_one]
      exact mem_ball_zero_iff.1 (radialMap_mem hz)
    rw [← sub_eq_zero.1 h0, norm_one] at h1
    exact lt_irrefl _ h1
  intro z hz
  have h1 := (hd.analyticAt (hU.mem_nhds hz)).harmonicAt_re
  refine (harmonicAt_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy => ?_)).2 h1
  exact ite_eq_left hy

/-- The points of the closed disk where the kernel is at least `ε`, with the pole. -/
theorem isCompact_high (W : Angle) (t : ℝ≥0) (ε : ℝ) :
    IsCompact {ζ ∈ closedBall (0 : ℂ) 1 | ε * ‖1 - ζ * cis (-W t)‖ ^ 2 ≤ 1 - ‖ζ * cis (-W t)‖ ^ 2} := by
  have h : IsClosed {ζ : ℂ | ε * ‖1 - ζ * cis (-W t)‖ ^ 2 ≤ 1 - ‖ζ * cis (-W t)‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact (isCompact_closedBall _ _).inter_right h

/-- **The kernel is continuous away from the tip.** -/
theorem pk_continuousAt (hW : Continuous W) (hg : diskGenerated W t) {x : ℂ} (hx : x ≠ radialTip W t) :
    ContinuousAt (pk W t) x := by
  by_cases hxU : x ∈ radialDomain W t
  · exact (pk_harmonic hW x hxU).1.continuousAt
  have h0 : pk W t x = 0 := ite_eq_right hxU
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have hcomp : IsCompact (radialInv W t '' {ζ ∈ closedBall (0 : ℂ) 1 |
      ε * ‖1 - ζ * cis (-W t)‖ ^ 2 ≤ 1 - ‖ζ * cis (-W t)‖ ^ 2}) :=
    (isCompact_high W t ε).image_of_continuousOn (hg.1.mono fun ζ hζ => by rw [hcl]; exact hζ.1)
  have hnot : x ∉ radialInv W t '' {ζ ∈ closedBall (0 : ℂ) 1 |
      ε * ‖1 - ζ * cis (-W t)‖ ^ 2 ≤ 1 - ‖ζ * cis (-W t)‖ ^ 2} := by
    rintro ⟨ζ, ⟨hζ, hle⟩, rfl⟩
    have hn : ‖ζ * cis (-W t)‖ = ‖ζ‖ := by rw [norm_mul, norm_cis, mul_one]
    rcases (mem_closedBall_zero_iff.1 hζ).lt_or_eq with h1 | h1
    · exact hxU (hg.2.2.1.mapsTo (mem_ball_zero_iff.2 h1))
    · rw [hn, h1] at hle
      have h2 : ‖1 - ζ * cis (-W t)‖ ^ 2 ≤ 0 := by
        by_contra h3
        push Not at h3
        nlinarith
      have h3 : 1 - ζ * cis (-W t) = 0 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 (sq_nonneg _))
        exact norm_eq_zero.1 this
      apply hx
      unfold radialTip
      congr 1
      have h4 : cis (-W t) * cis (W t) = 1 := by
        unfold cis
        rw [← Complex.exp_add]
        push_cast
        rw [neg_mul, neg_add_cancel, Complex.exp_zero]
      calc ζ = ζ * (cis (-W t) * cis (W t)) := by rw [h4, mul_one]
        _ = (ζ * cis (-W t)) * cis (W t) := by ring
        _ = cis (W t) := by rw [← sub_eq_zero.1 h3, one_mul]
  filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds hnot] with z hz
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (pk_nonneg z)]
  unfold pk
  split_ifs with hzU
  · have hm := radialMap_mem hzU
    have hm1 : ‖radialMap W t z * cis (-W t)‖ < 1 := by
      rw [norm_mul, norm_cis, mul_one]; exact mem_ball_zero_iff.1 hm
    have h1 : radialMap W t z ∉ {ζ ∈ closedBall (0 : ℂ) 1 |
        ε * ‖1 - ζ * cis (-W t)‖ ^ 2 ≤ 1 - ‖ζ * cis (-W t)‖ ^ 2} := fun h =>
      hz ⟨_, h, hg.2.2.2.1.2 hzU⟩
    have h2 : 1 - ‖radialMap W t z * cis (-W t)‖ ^ 2 < ε * ‖1 - radialMap W t z * cis (-W t)‖ ^ 2 := by
      by_contra h3
      exact h1 ⟨ball_subset_closedBall hm, not_lt.1 h3⟩
    rw [N20_2.re_radQ, div_lt_iff₀]
    · exact h2
    · by_contra h3
      nlinarith [norm_nonneg (radialMap W t z * cis (-W t)), sq_nonneg ‖1 - radialMap W t z * cis (-W t)‖]
  · exact hε

/-- **The mean on a circle inside the tip is at least one.** -/
theorem one_le_mean (hW : Continuous W) (hg : diskGenerated W t) {ρ : ℝ} (hρ : 0 < ρ)
    (ht : ρ < ‖radialTip W t‖) : 1 ≤ Real.circleAverage (pk W t) 0 ρ := by
  have hU := RadGen.isOpen_radialDomain (RadSew.contW hW t)
  have hne : ∀ x ∈ closedBall (0 : ℂ) ρ, x ≠ radialTip W t := fun x hx h => by
    rw [h, mem_closedBall_zero_iff] at hx; linarith
  have hcS : ContinuousOn (pk W t) (sphere (0 : ℂ) ρ) := fun x hx =>
    (pk_continuousAt hW hg (hne x (sphere_subset_closedBall hx))).continuousWithinAt
  have hUo : IsOpen (radialDomain W t ∩ ball (0 : ℂ) ρ) := hU.inter isOpen_ball
  have hPnn : ∀ w ∈ ball (0 : ℂ) ρ, 0 ≤ lwPoisson (pk W t) ρ w := fun w hw => by
    unfold lwPoisson
    refine Real.circleAverage_nonneg_of_nonneg fun ζ hζ => ?_
    rw [abs_of_pos hρ] at hζ
    exact mul_nonneg (lwExc2_pk_nonneg hw hζ) (pk_nonneg ζ)
  have hharm : HarmonicOnNhd (fun z => pk W t z - lwPoisson (pk W t) ρ z) (radialDomain W t ∩ ball (0 : ℂ) ρ) := by
    intro z hz
    have h1 := lwExc2_poisson_harm hρ hcS 0 z hz.2
    simp only [sub_zero] at h1
    exact (pk_harmonic hW z hz.1).sub h1
  have key := lwExc_harm_le_zero hUo hharm (fun x₀ hx₀ ε hε => ?_) (fun ε _ => ⟨ρ, fun y hy hρy => ?_⟩) 0
    ⟨RadGen.zero_mem_radialDomain (RadSew.contW hW t), mem_ball_self hρ⟩
  · rw [pk_zero hW] at key
    have h2 : lwPoisson (pk W t) ρ 0 = Real.circleAverage (pk W t) 0 ρ := by
      unfold lwPoisson
      refine Real.circleAverage_congr_sphere fun ζ hζ => ?_
      have hζ0 : ‖ζ‖ ≠ 0 := by
        rw [abs_of_pos hρ, mem_sphere_zero_iff_norm] at hζ; rw [hζ]; exact hρ.ne'
      rw [poissonKernel_def]
      simp [hζ0]
    rw [h2] at key
    linarith
  · have hxc : x₀ ∈ closedBall (0 : ℂ) ρ :=
      closure_ball_subset_closedBall (closure_mono inter_subset_right (frontier_subset_closure hx₀))
    have hcx := pk_continuousAt hW hg (hne x₀ hxc)
    rcases (mem_closedBall_zero_iff.1 hxc).lt_or_eq with h | h
    · have hxU : x₀ ∉ radialDomain W t := fun h1 => by
        have h2 : x₀ ∈ radialDomain W t ∩ ball (0 : ℂ) ρ := ⟨h1, mem_ball_zero_iff.2 h⟩
        rw [hUo.frontier_eq] at hx₀
        exact hx₀.2 h2
      obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 hcx ε hε
      refine ⟨δ, hδ, fun y hy hd => ?_⟩
      have h4 := h3 hd
      rw [show pk W t x₀ = 0 from ite_eq_right hxU, Real.dist_eq, sub_zero] at h4
      have := hPnn y hy.2
      show pk W t y - lwPoisson (pk W t) ρ y ≤ ε
      linarith [le_abs_self (pk W t y)]
    · have h1 := lwExc2_poisson_tendsto hρ hcS (mem_sphere_zero_iff_norm.2 h)
      have h2 : Tendsto (fun z => pk W t z - lwPoisson (pk W t) ρ z) (𝓝[ball (0 : ℂ) ρ] x₀) (𝓝 0) := by
        have := (hcx.tendsto.mono_left nhdsWithin_le_nhds).sub h1
        rwa [sub_self] at this
      obtain ⟨δ, hδ, h3⟩ := Metric.tendsto_nhdsWithin_nhds.1 h2 ε hε
      refine ⟨δ, hδ, fun y hy hd => ?_⟩
      have h4 := h3 hy.2 hd
      rw [Real.dist_eq, sub_zero] at h4
      exact (le_abs_self _).trans h4.le
  · have := mem_ball_zero_iff.1 hy.2
    linarith

end IGBlueprint.Lib.N38_6Fin
