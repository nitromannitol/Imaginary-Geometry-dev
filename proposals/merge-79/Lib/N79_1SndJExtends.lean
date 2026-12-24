import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.N79_1SndLine2Root
import IGBlueprint.Lib.N79_1SndTailRoot
import IGBlueprint.Lib.N79_1SndRayBase
import IGBlueprint.Lib.N79_1SndPinch
import IGBlueprint.Lib.N79_1SndPhiBar
import IGBlueprint.Lib.N79_1SndRayCarried
import IGBlueprint.Lib.N79_1SndLift
import IGBlueprint.Lib.N79_1SndGraphBack
import IGBlueprint.Lib.N79_1SndTailFromJ
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N7_3FinWallB
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N79_1Retrace
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N79_1Angle
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.Lib.N79_1Edges
import IGBlueprint.Lib.N79_1Hopp
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N79_1RayWindow
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N79_1RefTail
import IGBlueprint.Lib.N79_1DriverGlue
import IGBlueprint.Lib.N79_1RefCurve
import IGBlueprint.Lib.N79_1RayTransport
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N37_3

set_option autoImplicit false
noncomputable section
/-! ## `TailExtends`, root: a stopped line 2 of `J` and the rest of line 2 of `I` run along pieces of one countable family of
reference lines of `J`, which do not branch -/

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### The named parts -/

/-! ### The root -/

end IGBlueprint.Root79Line2


section File_w2_Cylinder
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-! ### w2: `harmonicCylinder` exists, is unique, and has its left data as a two dimensional limit -/

end AnnularCut
end IGBlueprint
end
end File_w2_Cylinder

section
set_option autoImplicit false
noncomputable section Nc_NestRoot
open MeasureTheory Set Filter Topology IGBlueprint.Lib.N79_1Nest
open scoped Real

namespace IGBlueprint
namespace AnnularCut

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A B : Curve}

end AnnularCut
end IGBlueprint
end Nc_NestRoot
end

section
set_option autoImplicit false
noncomputable section Nc_RaysRoot
open MeasureTheory Set Filter Topology Metric IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Angle
open scoped Real

namespace IGBlueprint
namespace AnnularCut

end AnnularCut
end IGBlueprint
end Nc_RaysRoot
end

section
set_option autoImplicit false
noncomputable section Nc_EdgeRoot
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Lib.N79_1Angle
open scoped Real

namespace IGBlueprint
namespace AnnularCut

end AnnularCut
end IGBlueprint
end Nc_EdgeRoot
end

section
set_option autoImplicit false
noncomputable section Nc_CutRoot
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Cut
open scoped Real

namespace IGBlueprint

namespace AnnularCut

end AnnularCut
end IGBlueprint
end Nc_CutRoot
end

section
set_option autoImplicit false
noncomputable section Nc_EdgeWordsDone
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Edge
open scoped Real

namespace IGBlueprint
namespace AnnularCut

end AnnularCut
end IGBlueprint
end Nc_EdgeWordsDone
end

section File_s1ReadAngle
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.AnnularCut
open IGBlueprint

end IGBlueprint.AnnularCut

end
end File_s1ReadAngle

section File_cutLemmas
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.QLines
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

end IGBlueprint.QLines
end
end File_cutLemmas

section File_planeH
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N79_1Plane.H275
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1Nest
  IGBlueprint.Lib.N79_1Plane
variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}
end IGBlueprint.Lib.N79_1Plane.H275
end
end File_planeH

section File_angleH
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric Topology
namespace IGBlueprint.Lib.N79_1Angle.H28
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1Nest
  IGBlueprint.Lib.N79_1Plane IGBlueprint.Lib.N79_1Angle
variable {q : ℝ} {a z : ℂ} {d e ε : ℝ}
variable {a' z' : ℂ} {d' e' ε' : ℝ}
end IGBlueprint.Lib.N79_1Angle.H28
end
end File_angleH

/-! ## The uniqueness of the reading map, and the two parts `RaysNoBranch` and `EdgesNest` -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### Disc rays with starts in a countable set -/

/-! ### The facts on a marked cut -/

/-! ### The two named parts -/

end IGBlueprint.Root79Line2


/-! ## `TailRayed` from three named parts -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### The reading map is open -/

/-- `logPoint` is finite on the open strip, and its coordinate is that of `localCoord`. -/
theorem logPoint_pt (I : AnnularCut) (hI : I.marked) {x : ℂ} (hx : x ∈ I.openStrip) :
    I.logPoint x = pt (localCoord (I.logPoint ∘ value) x) := by
  have hbij := hI.2.2.2.2.1.1.2.2.1
  have hmem : I.logPoint x ∈ I.region := by
    refine hbij.mapsTo ⟨_, ?_, rfl⟩
    have e1 : ‖Complex.exp (x - (I.modulus : ℂ))‖ = Real.exp (x.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    have hx' : x.re ∈ Ioo 0 I.modulus := hx
    refine ⟨?_, ?_⟩
    · rw [e1]; exact Real.exp_lt_exp.2 (by linarith [hx'.1])
    · rw [e1, Real.exp_lt_one_iff]; linarith [hx'.2]
  have hpole : pole ∉ I.region := fun h => IGBlueprint.Lib.N79_2.pole_not_mem_region hI.1.1 _ h.1
  have hne : I.logPoint x ≠ OnePoint.infty := fun h => by
    rw [h] at hmem
    exact hpole hmem
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hne
  change I.logPoint x = pt (value (I.logPoint (value (pt x))))
  have e : value (pt x) = x := rfl
  rw [e, ← hy]
  rfl

/-- The reading map carries open sets of the open strip of `J` to open sets. -/
theorem reads_image_open (p : PairParameters) {I J : AnnularCut} {A : Curve} {Φ : ℂ → ℂ} (hI : I.marked)
    (hJ : J.marked) (h : Reads I A J Φ) {U : Set ℂ} (hU : IsOpen U) (hUJ : U ⊆ J.openStrip) : IsOpen (Φ '' U) := by
  have rI := rayFacts_marked p I hI
  have rJ := rayFacts_marked p J hJ
  set fI := localCoord (I.logPoint ∘ value) with hfI
  set fJ := localCoord (J.logPoint ∘ value) with hfJ
  have hSI : IsOpen I.openStrip := (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hSJ : IsOpen J.openStrip := (isOpen_Ioo (a := (0 : ℝ)) (b := J.modulus)).preimage Complex.continuous_re
  have heq : ∀ w ∈ J.openStrip, fI (Φ w) = fJ w := by
    intro w hw
    obtain ⟨ha, ea⟩ := h.2.1 w hw
    change value (I.logPoint (value (pt (Φ w)))) = value (J.logPoint (value (pt w)))
    have e1 : value (pt (Φ w)) = Φ w := rfl
    have e2 : value (pt w) = w := rfl
    rw [e1, e2, ea]
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have hwJ : w ∈ J.openStrip := hUJ hw
  obtain ⟨ρ, hρ, hρI⟩ := Metric.isOpen_iff.1 hSI _ (h.2.1 w hwJ).1
  set ρ' := min ρ 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  have hBI : Metric.ball (Φ w) ρ' ⊆ I.openStrip := (Metric.ball_subset_ball (min_le_left _ _)).trans hρI
  have hΦc : ContinuousAt Φ w := h.1.continuousAt (hSJ.mem_nhds hwJ)
  have hnear : U ∩ Φ ⁻¹' Metric.ball (Φ w) ρ' ∈ 𝓝 w :=
    inter_mem (hU.mem_nhds hw) (hΦc.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ'0))
  obtain ⟨σ, hσ, hσU⟩ := Metric.mem_nhds_iff.1 hnear
  set σ' := min σ 1 with hσ'
  have hσ'0 : 0 < σ' := lt_min hσ one_pos
  set O := Metric.ball w σ' with hO
  have hOU : O ⊆ U ∩ Φ ⁻¹' Metric.ball (Φ w) ρ' := (Metric.ball_subset_ball (min_le_left _ _)).trans hσU
  have hOJ : O ⊆ J.openStrip := fun x hx => hUJ (hOU hx).1
  -- the image of the small disc under the chart of `J` is open
  have hinj : ∀ x ∈ O, ∀ y ∈ O, fJ x = fJ y → x = y := by
    intro x hx y hy he
    refine rJ.inj x (hOJ hx) y (hOJ hy) he ?_
    have h4 : ‖x - y‖ < 2 := by
      rw [← dist_eq_norm]
      have h1 := Metric.mem_ball.1 hx
      have h2 := Metric.mem_ball.1 hy
      have h3 : σ' ≤ 1 := min_le_right _ _
      exact (dist_triangle_right x y w).trans_lt (by linarith)
    have h5 := (Complex.abs_im_le_norm (x - y)).trans_lt h4
    rw [Complex.sub_im] at h5
    unfold fullTurn
    linarith [Real.pi_gt_three]
  have hopen : IsOpen (fJ '' O) := by
    have han : AnalyticOnNhd ℂ fJ O := (rJ.diff.mono hOJ).analyticOnNhd Metric.isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball w σ').isPreconnected with ⟨k, hk⟩ | ho
    · exfalso
      have hw1 : w ∈ O := Metric.mem_ball_self hσ'0
      have hw2 : w + ((σ'/2 : ℝ) : ℂ) ∈ O := by
        rw [hO, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg (by linarith)]
        linarith
      have := hinj _ hw2 _ hw1 ((hk _ hw2).trans (hk _ hw1).symm)
      have h0 : ((σ'/2 : ℝ) : ℂ) = 0 := by simpa using this
      have : σ'/2 = 0 := by exact_mod_cast h0
      linarith
    · exact ho O subset_rfl Metric.isOpen_ball
  set W := Metric.ball (Φ w) ρ' ∩ fI ⁻¹' (fJ '' O) with hW
  have hWo : IsOpen W :=
    (rI.diff.continuousOn.mono hBI).isOpen_inter_preimage Metric.isOpen_ball hopen
  have hvW : Φ w ∈ W :=
    ⟨Metric.mem_ball_self hρ'0, ⟨w, Metric.mem_ball_self hσ'0, (heq w hwJ).symm⟩⟩
  refine mem_of_superset (hWo.mem_nhds hvW) ?_
  rintro v ⟨hvB, x, hxO, hx⟩
  have hxJ := hOJ hxO
  have hΦx : Φ x ∈ Metric.ball (Φ w) ρ' := (hOU hxO).2
  refine ⟨x, (hOU hxO).1, ?_⟩
  refine rI.inj (Φ x) (hBI hΦx) v (hBI hvB) ((heq x hxJ).trans hx) ?_
  have h4 : ‖Φ x - v‖ < 2 := by
    rw [← dist_eq_norm]
    have h1 := Metric.mem_ball.1 hΦx
    have h2 := Metric.mem_ball.1 hvB
    have h3 : ρ' ≤ 1 := min_le_right _ _
    exact (dist_triangle_right (Φ x) v (Φ w)).trans_lt (by linarith)
  have h5 := (Complex.abs_im_le_norm (Φ x - v)).trans_lt h4
  rw [Complex.sub_im] at h5
  unfold fullTurn
  linarith [Real.pi_gt_three]

/-! ### The root -/

theorem rat_near (w : ℂ) {r : ℝ} (hr : 0 < r) : ∃ c : ℂ, ratPoint c ∧ dist w c < r := by
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show w.re - r/3 < w.re + r/3 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show w.im - r/3 < w.im + r/3 by linarith)
  refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ⟨x, y, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have e1 : (w - ((x : ℂ) + (y : ℂ) * Complex.I)).re = w.re - x := by simp
  have e2 : (w - ((x : ℂ) + (y : ℂ) * Complex.I)).im = w.im - y := by simp
  rw [e1, e2]
  have h1 : |w.re - x| ≤ r/3 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |w.im - y| ≤ r/3 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

end IGBlueprint.Root79Line2


/-! ## `TailRead` -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

theorem run_cont_c (c : Curve) : Continuous c.run := IGBlueprint.Lib.N17_2Window.continuous_run c

theorem map_trace_on (X : Curve) {ψ : SphereMap} (h : ContinuousOn ψ X.trace) : (X.map ψ).trace = ψ '' X.trace := by
  have hc : ContinuousOn (fun s => ψ (X.run s)) (Icc (0:ℝ) 1) :=
    h.comp (run_cont_c X).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hc
  change (Curve.ofFun fun s => ψ (X.run s)).trace = _
  rw [hφ.trace]
  change (fun s => ψ (X.run s)) '' Icc (0:ℝ) 1 = ψ '' (X.run '' Icc (0:ℝ) 1)
  rw [image_image]

/-- A part of the variable of a function is a part of its curve. -/
theorem part_of_clock {f : ℝ → Sph} {φ : ℝ → ℝ} (h : N62_7Fin.Clocked f φ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hφ : φ a < φ b) :
    Curve.ofFun (fun x => f (a + (b - a) * x)) = (Curve.ofFun f).part (φ a) (φ b) := by
  change _ = Curve.ofFun fun x => (Curve.ofFun f).run (φ a + (φ b - φ a) * x)
  have haff : ∀ x ∈ Icc (0:ℝ) 1, a + (b - a) * x ∈ Icc (0:ℝ) 1 := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hab)
    have h2 := mul_nonneg (sub_nonneg.2 hab) hx.1
    exact ⟨by linarith, by linarith⟩
  set κ := fun x => (φ (a + (b - a) * x) - φ a) / (φ b - φ a) with hκ
  have hκc : ContinuousOn κ (Icc (0:ℝ) 1) :=
    ((h.toClk.cont.comp (Continuous.continuousOn (by fun_prop)) haff).sub continuousOn_const).div_const _
  have hm : MonotoneOn κ (Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    have h1 := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hab)
    have h2 := h.mono (haff x hx) (haff y hy) (show a + (b - a) * x ≤ a + (b - a) * y by linarith)
    exact div_le_div_of_nonneg_right (sub_le_sub_right h2 _) (sub_nonneg.2 hφ.le)
  have h0 : κ 0 = 0 := by simp [hκ]
  have h1 : κ 1 = 1 := by
    change (φ (a + (b - a) * 1) - φ a) / (φ b - φ a) = 1
    rw [mul_one, add_sub_cancel]
    exact div_self (sub_ne_zero.2 hφ.ne')
  have clk : N62_7Fin.Clk κ := by
    refine ⟨hm, fun x hx => ⟨?_, ?_⟩, fun y hy => ?_⟩
    · exact h0 ▸ hm ⟨le_rfl, zero_le_one⟩ hx hx.1
    · exact h1 ▸ hm hx ⟨zero_le_one, le_rfl⟩ hx.2
    · have := intermediate_value_Icc (zero_le_one (α := ℝ)) hκc
      rw [h0, h1] at this
      exact this hy
  refine N62_7Fin.ofFun_reparam (g := fun x => (Curve.ofFun f).run (φ a + (φ b - φ a) * x)) (φ := κ)
    (Continuous.continuousOn ((run_cont_c _).comp (by fun_prop))) clk fun x hx => ?_
  have e : φ a + (φ b - φ a) * κ x = φ (a + (b - a) * x) := by
    simp only [hκ]
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 hφ.ne'), add_sub_cancel]
  change (Curve.ofFun f).run (φ a + (φ b - φ a) * κ x) = f (a + (b - a) * x)
  rw [e]
  exact h.run _ (haff x hx)

/-! ### The map of the strip up to its boundary -/

theorem exp_mem_ring {I : AnnularCut} {x : ℂ} (hx : x.re ∈ Ioo 0 I.modulus) :
    Complex.exp (x - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
  have e1 : ‖Complex.exp (x - (I.modulus : ℂ))‖ = Real.exp (x.re - I.modulus) := by
    rw [Complex.norm_exp]; simp
  refine ⟨?_, ?_⟩
  · rw [e1]; exact Real.exp_lt_exp.2 (by linarith [hx.1])
  · rw [e1, Real.exp_lt_one_iff]; linarith [hx.2]

theorem logPoint_mem_region {I : AnnularCut} (hI : I.marked) {x : ℂ} (hx : x ∈ I.openStrip) :
    I.logPoint x ∈ I.region :=
  hI.2.2.2.2.1.1.2.2.1.mapsTo ⟨_, exp_mem_ring hx, rfl⟩

theorem exp_mem_closure {I : AnnularCut} (hI : I.marked) {x : ℂ} (hx : x.re ∈ Icc 0 I.modulus) :
    pt (Complex.exp (x - (I.modulus : ℂ))) ∈ closure (pt '' AnnularCut.ring I.modulus) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have h1 : x ∈ closure (Complex.re ⁻¹' Ioo 0 I.modulus) := by
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hx
  exact map_mem_closure (f := fun y => pt (Complex.exp (y - (I.modulus : ℂ))))
    (OnePoint.continuous_coe.comp (by fun_prop)) h1 fun y hy => ⟨_, exp_mem_ring hy, rfl⟩

theorem psi_cont {I : AnnularCut} (hI : I.marked) :
    ContinuousOn (I.logPoint ∘ value) (pt '' {z : ℂ | z.re ∈ Icc 0 I.modulus}) := by
  refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 ?_
  have h : ContinuousOn (fun x => I.map (pt (Complex.exp (x - (I.modulus : ℂ)))))
      {z : ℂ | z.re ∈ Icc 0 I.modulus} :=
    hI.2.2.2.2.1.2.comp (Continuous.continuousOn (OnePoint.continuous_coe.comp (by fun_prop)))
      fun x hx => exp_mem_closure hI hx
  exact h.congr fun x _ => rfl

/-- A point of the closed strip whose image is in the region is inside the strip. -/
theorem psi_interior {I : AnnularCut} (hI : I.marked) {x : ℂ} (hx : x.re ∈ Icc 0 I.modulus)
    (hr : I.logPoint x ∈ I.region) : x.re ∈ Ioo 0 I.modulus := by
  by_contra hn
  set U := pt '' AnnularCut.ring I.modulus with hU
  set u := pt (Complex.exp (x - (I.modulus : ℂ))) with hu
  have hE := hI.2.2.2.2.1
  have huU : u ∉ U := by
    rintro ⟨y, hy, he⟩
    have e : y = Complex.exp (x - (I.modulus : ℂ)) := OnePoint.coe_injective he
    have e1 : ‖Complex.exp (x - (I.modulus : ℂ))‖ = Real.exp (x.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    have h1 := hy.1
    have h2 := hy.2
    rw [e, e1] at h1 h2
    rw [Real.exp_lt_exp] at h1
    rw [Real.exp_lt_one_iff] at h2
    exact hn ⟨by linarith, by linarith⟩
  have hbij := hE.1.2.2.1
  obtain ⟨y, hyU, hye⟩ := hbij.surjOn (show I.map u ∈ I.region from hr)
  have hne : y ≠ u := fun h => huU (h ▸ hyU)
  obtain ⟨N1, N2, hN1, hN2, hy1, hu2, hd⟩ := t2_separation hne
  obtain ⟨w, hw, rfl⟩ := hyU
  have hringo : IsOpen (AnnularCut.ring I.modulus) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨σ, hσ, hσs⟩ := Metric.isOpen_iff.1 (hringo.inter (hN1.preimage OnePoint.continuous_coe)) w ⟨hw, hy1⟩
  have hpole : ∀ z ∈ AnnularCut.ring I.modulus, I.map (pt z) ≠ pole := by
    intro z hz h
    have hmem : I.map (pt z) ∈ I.region := hbij.mapsTo ⟨z, hz, rfl⟩
    rw [h] at hmem
    exact IGBlueprint.Lib.N79_2.pole_not_mem_region hI.1.1 _ hmem.1
  have hco : ∀ z ∈ AnnularCut.ring I.modulus, pt (localCoord I.map z) = I.map (pt z) := by
    intro z hz
    obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 (hpole z hz)
    change pt (value (I.map (pt z))) = _
    rw [← hq]; rfl
  have han : AnalyticOnNhd ℂ (localCoord I.map) (Metric.ball w σ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) Metric.isOpen_ball
    have hzr := (hσs hz).1
    exact (hE.1.2.2.2.2 z ⟨z, hzr, rfl⟩ (hpole z hzr)).differentiableWithinAt
  have hinj : InjOn (localCoord I.map) (Metric.ball w σ) := by
    intro a ha b hb he
    have har := (hσs ha).1
    have hbr := (hσs hb).1
    have : I.map (pt a) = I.map (pt b) := by rw [← hco a har, ← hco b hbr, he]
    exact OnePoint.coe_injective (hbij.injOn ⟨a, har, rfl⟩ ⟨b, hbr, rfl⟩ this)
  have hopen : IsOpen (localCoord I.map '' Metric.ball w σ) := by
    rcases han.is_constant_or_isOpen (convex_ball w σ).isPreconnected with ⟨k, hk⟩ | ho
    · exfalso
      have hw1 : w ∈ Metric.ball w σ := Metric.mem_ball_self hσ
      have hw2 : w + ((σ/2 : ℝ) : ℂ) ∈ Metric.ball w σ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg (by linarith)]
        linarith
      have := hinj hw2 hw1 ((hk _ hw2).trans (hk _ hw1).symm)
      have h0 : ((σ/2 : ℝ) : ℂ) = 0 := by simpa using this
      have : σ/2 = 0 := by exact_mod_cast h0
      linarith
    · exact ho _ subset_rfl Metric.isOpen_ball
  set W := pt '' (localCoord I.map '' Metric.ball w σ) with hW
  have hWo : IsOpen W := OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen
  have huW : I.map u ∈ W := by
    rw [← hye]
    exact ⟨_, ⟨w, Metric.mem_ball_self hσ, rfl⟩, hco w hw⟩
  have hucl : u ∈ closure U := exp_mem_closure hI hx
  have hne' : (𝓝[U] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hucl
  have ht : Tendsto I.map (𝓝[U] u) (𝓝 (I.map u)) :=
    (hE.2 u hucl).mono_left (nhdsWithin_mono _ subset_closure)
  obtain ⟨z, ⟨hzW, hzN⟩, hzU⟩ :=
    (((ht.eventually (hWo.mem_nhds huW)).and
      (mem_nhdsWithin_of_mem_nhds (hN2.mem_nhds hu2))).and self_mem_nhdsWithin).exists
  obtain ⟨_, ⟨w', hw', rfl⟩, he⟩ := hzW
  have hw'r := (hσs hw').1
  rw [hco w' hw'r] at he
  have : pt w' = z := hbij.injOn ⟨w', hw'r, rfl⟩ hzU he
  exact Set.disjoint_left.1 hd (this ▸ (hσs hw').2) hzN

theorem psi_inj_ball {I : AnnularCut} (hI : I.marked) {c : ℂ} {ε : ℝ} (hb : Metric.ball c ε ⊆ I.openStrip)
    (hε : 2 * ε < π) : InjOn I.logPoint (Metric.ball c ε) := by
  intro x hx y hy he
  obtain ⟨k, hk⟩ := logPoint_fibre hI (hb hx) (hb hy) he
  have h4 : ‖x - y‖ < π := by
    rw [← dist_eq_norm]
    have h1 := Metric.mem_ball.1 hx
    have h2 := Metric.mem_ball.1 hy
    exact (dist_triangle_right x y c).trans_lt (by linarith)
  have h5 := (Complex.abs_im_le_norm (x - y)).trans_lt h4
  have h6 : (x - y).im = k * (2 * π) := by
    rw [hk, add_sub_cancel_left]; simp
  rw [h6, abs_mul, abs_of_pos (show (0:ℝ) < 2 * π by positivity)] at h5
  have h7 : |(k : ℝ)| < 1 := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) (show (0:ℝ) ≤ 2 * π by positivity)
    linarith [Real.pi_pos]
  have h8 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
  rw [hk, h8]; simp

theorem closed_of_trace {I : AnnularCut} (hI : I.marked) {c : Curve} (h : c.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) :
    c.trace ⊆ pt '' {z : ℂ | z.re ∈ Icc 0 I.modulus} := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  refine h.trans (union_subset (union_subset ?_ ?_) ?_)
  · exact image_mono fun z (hz : z.re ∈ Ioo 0 I.modulus) => Ioo_subset_Icc_self hz
  · exact image_mono fun z (hz : z.re = 0) => show z.re ∈ Icc 0 I.modulus by rw [hz]; exact ⟨le_rfl, hm.le⟩
  · exact image_mono fun z (hz : z.re = I.modulus) =>
      show z.re ∈ Icc 0 I.modulus by rw [hz]; exact ⟨hm.le, le_rfl⟩

theorem closed_nhds {s : Set ℝ} {a : ℝ} (h : s ∈ 𝓝 a) : ∃ r > 0, Icc (a - r) (a + r) ⊆ s := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨r/2, by linarith, fun x hx => hrs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem part_in_part (c : Curve) {u w a b : ℝ} (huw : u < w) (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    (c.part a b).subarc (c.part u w) := by
  have hd := sub_pos.2 huw
  obtain ⟨κ, -, -, -, km, kmo, hk⟩ := N63_1Fin.sub_clock c u w
  have e : ∀ x, u + (w - u) * ((x - u) / (w - u)) = x := fun x => by
    rw [mul_div_cancel₀ _ hd.ne']; ring
  have h1 : 0 ≤ (a - u) / (w - u) := div_nonneg (by linarith) hd.le
  have h2 : (a - u) / (w - u) ≤ (b - u) / (w - u) := div_le_div_of_nonneg_right (by linarith) hd.le
  have h3 : (b - u) / (w - u) ≤ 1 := (div_le_one hd).2 (by linarith)
  have h4 := hk _ _ h1 h2 h3
  rw [e, e] at h4
  exact ⟨_, km ⟨h1, h2.trans h3⟩, _,
    ⟨kmo ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2, (km ⟨h1.trans h2, h3⟩).2⟩, h4⟩

/-! ### The proof -/

theorem tailReadLifted (I J : AnnularCut) (G H : Curve) (F : Sph → Sph) (hI : I.marked) (hJ : J.marked)
    (hGs : G.Simple) (hGt : G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge)
    (hHs : H.Simple) (hHt : H.trace ⊆ J.strip ∪ J.base ∪ J.oneEdge) (hF : ContinuousOn F H.trace)
    (hint : ∀ x ∈ H.trace, x ∈ J.strip → F x ∈ I.strip)
    (hcomm : ∀ x ∈ H.trace, I.logPoint (value (F x)) = J.logPoint (value x))
    (hrest : ∃ T₀ ∈ Ico (0 : ℝ) 1, G.part T₀ 1 = H.map F) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hHst : H.run t ∈ J.strip) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, G.run t₁ ∈ I.strip ∧ G.run t₁ = F (H.run t) ∧
      ∀ a₁ b₁ : ℝ, 0 ≤ a₁ → a₁ < t₁ → t₁ < b₁ → b₁ ≤ 1 →
        ∀ (R' : Curve) (c' : ℂ) (ε' : ℝ), Metric.ball c' ε' ⊆ J.openStrip → 2*ε' < π →
          value (H.run t) ∈ Metric.ball c' ε' → R'.trace ⊆ pt '' Metric.ball c' ε' →
          (phys I (G.part a₁ b₁)).subarc (phys J R') →
          ∃ a b : ℝ, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧ (H.part a b).subarc R' := by
  obtain ⟨T₀, hT, hpart⟩ := hrest
  set α : ℝ → ℝ := fun v => T₀ + (1 - T₀) * v with hα
  have hT1 : 0 < 1 - T₀ := by linarith [hT.2]
  have αI : ∀ v ∈ Icc (0:ℝ) 1, α v ∈ Icc (0:ℝ) 1 := by
    intro v hv
    have h1 := mul_le_mul_of_nonneg_left hv.2 hT1.le
    have h2 := mul_nonneg hT1.le hv.1
    exact ⟨by simp only [hα]; linarith [hT.1], by simp only [hα]; linarith⟩
  have αm : ∀ x y : ℝ, x ≤ y → α x ≤ α y := fun x y h => by
    have := mul_le_mul_of_nonneg_left h hT1.le
    simp only [hα]; linarith
  have αc : Continuous α := by rw [hα]; fun_prop
  have hGcl := closed_of_trace hI hGt
  have hHcl := closed_of_trace hJ hHt
  have cI : ContinuousOn (I.logPoint ∘ value) G.trace := (psi_cont hI).mono hGcl
  have cJ : ContinuousOn (J.logPoint ∘ value) H.trace := (psi_cont hJ).mono hHcl
  set f : ℝ → Sph := fun s => (J.logPoint ∘ value) (H.run s) with hf
  set g : ℝ → Sph := fun v => (I.logPoint ∘ value) (G.run (α v)) with hg
  have hfc : ContinuousOn f (Icc (0:ℝ) 1) := cJ.comp (run_cont_c H).continuousOn fun s hs => ⟨s, hs, rfl⟩
  have hgc : ContinuousOn g (Icc (0:ℝ) 1) :=
    cI.comp ((run_cont_c G).comp αc).continuousOn fun v hv => ⟨α v, αI v hv, rfl⟩
  -- the curves before the logarithmic coordinate, and one change of clock for both of them
  set f0 : ℝ → Sph := fun s => F (H.run s) with hf0
  set g0 : ℝ → Sph := fun v => G.run (α v) with hg0
  have f0c : ContinuousOn f0 (Icc (0:ℝ) 1) :=
    hF.comp (run_cont_c H).continuousOn fun s _ => IGBlueprint.Lib.N9_8.run_mem_trace H s
  have g0c : ContinuousOn g0 (Icc (0:ℝ) 1) := ((run_cont_c G).comp αc).continuousOn
  have h00 : Curve.ofFun f0 = Curve.ofFun g0 := by
    have e : G.part T₀ 1 = Curve.ofFun g0 := rfl
    rw [← e, hpart]; rfl
  obtain ⟨χ, hχ⟩ := N62_7Fin.exists_clocked f0c
  obtain ⟨χ', hχ'⟩ := N62_7Fin.exists_clocked g0c
  set c := Curve.ofFun f0 with hc
  have run0 : ∀ v ∈ Icc (0:ℝ) 1, c.run (χ' v) = g0 v := by rw [h00]; exact hχ'.run
  have cG : c.trace ⊆ G.trace := by
    obtain ⟨χ2, h2⟩ := N62_7Fin.exists_clocked g0c
    rw [h00, h2.trace]
    rintro _ ⟨v, -, rfl⟩
    exact IGBlueprint.Lib.N9_8.run_mem_trace G (α v)
  have cψ : ContinuousOn (I.logPoint ∘ value) c.trace := cI.mono cG
  have f0m : f0 '' Icc (0:ℝ) 1 ⊆ c.trace := by
    rintro _ ⟨s, hs, rfl⟩
    rw [← hχ.run s hs]
    exact IGBlueprint.Lib.N9_8.run_mem_trace c _
  have cr : ContinuousOn ((I.logPoint ∘ value) ∘ c.run) (Icc (0:ℝ) 1) :=
    cψ.comp (run_cont_c c).continuousOn fun u _ => IGBlueprint.Lib.N9_8.run_mem_trace c u
  obtain ⟨Χ, hΧ⟩ := N62_7Fin.exists_clocked cr
  have fψ : ∀ s ∈ Icc (0:ℝ) 1, f s = (I.logPoint ∘ value) (f0 s) := fun s _ =>
    (hcomm _ (IGBlueprint.Lib.N9_8.run_mem_trace H s)).symm
  have e_f : Curve.ofFun f = Curve.ofFun ((I.logPoint ∘ value) ∘ c.run) := by
    have h1 : Curve.ofFun f = Curve.ofFun ((I.logPoint ∘ value) ∘ f0) :=
      IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun x => fψ x x.2
    rw [h1, ← IGBlueprint.Lib.N47_2Fin.map_ofFun f0c (cψ.mono f0m)]
    rfl
  have e_g : Curve.ofFun g = Curve.ofFun ((I.logPoint ∘ value) ∘ c.run) := by
    have g0m : g0 '' Icc (0:ℝ) 1 ⊆ c.trace := by
      rintro _ ⟨v, hv, rfl⟩
      rw [← run0 v hv]
      exact IGBlueprint.Lib.N9_8.run_mem_trace c _
    have h1 : Curve.ofFun g = Curve.ofFun ((I.logPoint ∘ value) ∘ g0) := rfl
    rw [h1, ← IGBlueprint.Lib.N47_2Fin.map_ofFun g0c (cψ.mono g0m), ← h00]
    rfl
  have hfg : Curve.ofFun f = Curve.ofFun g := e_f.trans e_g.symm
  set φ : ℝ → ℝ := Χ ∘ χ with hφd
  set φ' : ℝ → ℝ := Χ ∘ χ' with hφd'
  have hφ : N62_7Fin.Clocked f φ :=
    ⟨⟨hΧ.mono.comp hχ.mono hχ.maps, hΧ.maps.comp hχ.maps, hΧ.surj.comp hχ.surj⟩, fun u hu => by
      rw [e_f]
      refine (hΧ.run _ (hχ.maps hu)).trans ?_
      show (I.logPoint ∘ value) (c.run (χ u)) = f u
      rw [hχ.run u hu, fψ u hu]⟩
  have hφ' : N62_7Fin.Clocked g φ' :=
    ⟨⟨hΧ.mono.comp hχ'.mono hχ'.maps, hΧ.maps.comp hχ'.maps, hΧ.surj.comp hχ'.surj⟩, fun u hu => by
      rw [e_g]
      refine (hΧ.run _ (hχ'.maps hu)).trans ?_
      show (I.logPoint ∘ value) (c.run (χ' u)) = g u
      rw [run0 u hu]⟩
  have run' : ∀ v ∈ Icc (0:ℝ) 1, (Curve.ofFun f).run (φ' v) = g v := by rw [hfg]; exact hφ'.run
  obtain ⟨w, hw, hwe⟩ := hHst
  have hwv : value (H.run t) = w := by rw [← hwe]; rfl
  -- near `t` the line `H` stays in a small disc, where the map of `J` is injective
  have hSJ : IsOpen J.openStrip := (isOpen_Ioo (a := (0 : ℝ)) (b := J.modulus)).preimage Complex.continuous_re
  have hSI : IsOpen I.openStrip := (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  obtain ⟨ρ0, hρ0, hρJ⟩ := Metric.isOpen_iff.1 hSJ w hw
  set ε0 := min ρ0 1 with hε0
  have hε00 : 0 < ε0 := lt_min hρ0 one_pos
  have inj0 : InjOn J.logPoint (Metric.ball w ε0) :=
    psi_inj_ball hJ ((Metric.ball_subset_ball (min_le_left _ _)).trans hρJ)
      (by have : ε0 ≤ 1 := min_le_right _ _; linarith [Real.pi_gt_three])
  have nearH : {s | H.run s ∈ pt '' Metric.ball w ε0} ∈ 𝓝 t :=
    (run_cont_c H).continuousAt.preimage_mem_nhds
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨w, Metric.mem_ball_self hε00, hwe⟩)
  obtain ⟨ρ, hρ, hρs⟩ := closed_nhds (inter_mem (Ioo_mem_nhds ht.1 ht.2) nearH)
  have finj : InjOn f (Icc (t - ρ) (t + ρ)) := by
    intro s hs s' hs' he
    obtain ⟨x, hx, hxe⟩ := (hρs hs).2
    obtain ⟨y, hy, hye⟩ := (hρs hs').2
    have hxy : J.logPoint x = J.logPoint y := by
      have h1 : f s = J.logPoint x := by rw [hf]; change J.logPoint (value (H.run s)) = _; rw [← hxe]; rfl
      have h2 : f s' = J.logPoint y := by rw [hf]; change J.logPoint (value (H.run s')) = _; rw [← hye]; rfl
      rw [← h1, ← h2, he]
    refine hHs (Ioo_subset_Icc_self (hρs hs).1) (Ioo_subset_Icc_self (hρs hs').1) ?_
    rw [← hxe, ← hye, inj0 hx hy hxy]
  have sI : ∀ s ∈ Icc (t - ρ) (t + ρ), s ∈ Icc (0:ℝ) 1 := fun s hs => Ioo_subset_Icc_self (hρs hs).1
  have φs : ∀ s ∈ Icc (t - ρ) (t + ρ), ∀ s' ∈ Icc (t - ρ) (t + ρ), s < s' → φ s < φ s' := by
    intro s hs s' hs' h
    refine lt_of_le_of_ne (hφ.mono (sI s hs) (sI s' hs') h.le) fun he => h.ne (finj hs hs' ?_)
    rw [← hφ.run s (sI s hs), ← hφ.run s' (sI s' hs'), he]
  have tm : t ∈ Icc (t - ρ) (t + ρ) := ⟨by linarith, by linarith⟩
  have tl : t - ρ ∈ Icc (t - ρ) (t + ρ) := ⟨le_rfl, by linarith⟩
  have tr : t + ρ ∈ Icc (t - ρ) (t + ρ) := ⟨by linarith, le_rfl⟩
  have r0 : 0 < φ t := (hφ.maps (sI _ tl)).1.trans_lt (φs _ tl _ tm (by linarith))
  have r1 : φ t < 1 := (φs _ tm _ tr (by linarith)).trans_le (hφ.maps (sI _ tr)).2
  obtain ⟨v, hv, hvχ⟩ := hχ'.surj (hχ.maps (Ioo_subset_Icc_self ht))
  have hvr : φ' v = φ t := congrArg Χ hvχ
  have gv0 : g0 v = f0 t := by rw [← run0 v hv, hvχ, hχ.run t (Ioo_subset_Icc_self ht)]
  have v0 : 0 < v := by
    refine lt_of_le_of_ne hv.1 fun h => ?_
    rw [← h, hφ'.toClk.zero] at hvr
    linarith
  have v1 : v < 1 := by
    refine lt_of_le_of_ne hv.2 fun h => ?_
    rw [h, hφ'.toClk.one] at hvr
    linarith
  have gv : g v = f t := by
    rw [← run' v hv, hvr, hφ.run t (Ioo_subset_Icc_self ht)]
  have t1 : α v ∈ Ioo (0:ℝ) 1 := by
    have h1 := mul_lt_mul_of_pos_left v1 hT1
    have h2 := mul_pos hT1 v0
    exact ⟨by simp only [hα]; linarith [hT.1], by simp only [hα]; linarith⟩
  have hstr : G.run (α v) ∈ I.strip := by
    have e : G.run (α v) = F (H.run t) := gv0
    rw [e]
    exact hint _ (IGBlueprint.Lib.N9_8.run_mem_trace H t) ⟨w, hw, hwe⟩
  obtain ⟨x, hxint, hxe⟩ := hstr
  refine ⟨α v, t1, ⟨x, hxint, hxe⟩, gv0, ?_⟩
  intro a₁ b₁ ha₁ h1 h2 hb₁ R' c' ε' hballJ hπ hwb hR harc
  rw [hwv] at hwb
  -- near `v` the function `g` is injective
  obtain ⟨ρx, hρx, hρI⟩ := Metric.isOpen_iff.1 hSI x hxint
  set ε1 := min ρx 1 with hε1
  have hε10 : 0 < ε1 := lt_min hρx one_pos
  have inj1 : InjOn I.logPoint (Metric.ball x ε1) :=
    psi_inj_ball hI ((Metric.ball_subset_ball (min_le_left _ _)).trans hρI)
      (by have : ε1 ≤ 1 := min_le_right _ _; linarith [Real.pi_gt_three])
  have nearG : {u | G.run (α u) ∈ pt '' Metric.ball x ε1} ∈ 𝓝 v :=
    ((run_cont_c G).comp αc).continuousAt.preimage_mem_nhds
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨x, Metric.mem_ball_self hε10, hxe⟩)
  have nearα : {u | α u ∈ Ioo a₁ b₁} ∈ 𝓝 v := αc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h1 h2)
  obtain ⟨σ, hσ, hσs⟩ := closed_nhds (inter_mem (Ioo_mem_nhds v0 v1) (inter_mem nearG nearα))
  have uI : ∀ u ∈ Icc (v - σ) (v + σ), u ∈ Icc (0:ℝ) 1 := fun u hu => Ioo_subset_Icc_self (hσs hu).1
  have ginj : InjOn g (Icc (v - σ) (v + σ)) := by
    intro u hu u' hu' he
    obtain ⟨p, hp, hpe⟩ := (hσs hu).2.1
    obtain ⟨q, hq, hqe⟩ := (hσs hu').2.1
    have hpq : I.logPoint p = I.logPoint q := by
      have h1 : g u = I.logPoint p := by rw [hg]; change I.logPoint (value (G.run (α u))) = _; rw [← hpe]; rfl
      have h2 : g u' = I.logPoint q := by rw [hg]; change I.logPoint (value (G.run (α u'))) = _; rw [← hqe]; rfl
      rw [← h1, ← h2, he]
    have h3 : α u = α u' := by
      refine hGs (αI u (uI u hu)) (αI u' (uI u' hu')) ?_
      rw [← hpe, ← hqe, inj1 hp hq hpq]
    have h4 : (1 - T₀) * u = (1 - T₀) * u' := by simp only [hα] at h3; linarith
    exact mul_left_cancel₀ hT1.ne' h4
  have φs' : ∀ u ∈ Icc (v - σ) (v + σ), ∀ u' ∈ Icc (v - σ) (v + σ), u < u' → φ' u < φ' u' := by
    intro u hu u' hu' h
    refine lt_of_le_of_ne (hφ'.mono (uI u hu) (uI u' hu') h.le) fun he => h.ne (ginj hu hu' ?_)
    rw [← hφ'.run u (uI u hu), ← hφ'.run u' (uI u' hu'), he]
  have vm : v ∈ Icc (v - σ) (v + σ) := ⟨by linarith, by linarith⟩
  have vl : v - σ ∈ Icc (v - σ) (v + σ) := ⟨le_rfl, by linarith⟩
  have vr : v + σ ∈ Icc (v - σ) (v + σ) := ⟨by linarith, le_rfl⟩
  have la : φ' (v - σ) < φ t := hvr ▸ φs' _ vl _ vm (by linarith)
  have lb : φ t < φ' (v + σ) := hvr ▸ φs' _ vm _ vr (by linarith)
  -- a short piece of `H`
  have nearφ : {s | φ s ∈ Ioo (φ' (v - σ)) (φ' (v + σ))} ∈ 𝓝 t :=
    (hφ.toClk.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds (Ioo_mem_nhds la lb)
  have nearR : {s | H.run s ∈ pt '' Metric.ball c' ε'} ∈ 𝓝 t :=
    (run_cont_c H).continuousAt.preimage_mem_nhds
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨w, hwb, hwe⟩)
  obtain ⟨τ, hτ, hτs⟩ := closed_nhds (inter_mem (Ioo_mem_nhds (show t - ρ < t by linarith)
    (show t < t + ρ by linarith)) (inter_mem nearφ nearR))
  have al : t - τ ∈ Icc (t - τ) (t + τ) := ⟨le_rfl, by linarith⟩
  have ar : t + τ ∈ Icc (t - τ) (t + τ) := ⟨by linarith, le_rfl⟩
  have aI : ∀ s ∈ Icc (t - τ) (t + τ), s ∈ Icc (t - ρ) (t + ρ) := fun s hs =>
    Ioo_subset_Icc_self (hτs hs).1
  have a0 : 0 ≤ t - τ := (sI _ (aI _ al)).1
  have a1 : t + τ ≤ 1 := (sI _ (aI _ ar)).2
  have hab : t - τ ≤ t + τ := by linarith
  refine ⟨t - τ, t + τ, a0, by linarith, by linarith, a1, ?_⟩
  have hφab : φ (t - τ) < φ (t + τ) := φs _ (aI _ al) _ (aI _ ar) (by linarith)
  have e3 : phys J (H.part (t - τ) (t + τ)) = (Curve.ofFun f).part (φ (t - τ)) (φ (t + τ)) := by
    refine (N60_4Fin.part_map a0 hab a1 cJ).trans ?_
    exact part_of_clock hφ a0 hab a1 hφab
  have u0 : 0 ≤ v - σ := (uI _ vl).1
  have u1 : v + σ ≤ 1 := (uI _ vr).2
  have huv : v - σ ≤ v + σ := by linarith
  have c0 : 0 ≤ α (v - σ) := (αI _ (uI _ vl)).1
  have c1 : α (v + σ) ≤ 1 := (αI _ (uI _ vr)).2
  have hcd : α (v - σ) ≤ α (v + σ) := αm _ _ huv
  have hφ'ab : φ' (v - σ) < φ' (v + σ) := la.trans lb
  have e4 : phys I (G.part (α (v - σ)) (α (v + σ))) = (Curve.ofFun f).part (φ' (v - σ)) (φ' (v + σ)) := by
    refine (N60_4Fin.part_map c0 hcd c1 cI).trans ?_
    rw [hfg, ← part_of_clock hφ' u0 huv u1 hφ'ab]
    congr 1
    funext y
    change (I.logPoint ∘ value) (G.run (α (v - σ) + (α (v + σ) - α (v - σ)) * y))
      = (I.logPoint ∘ value) (G.run (α (v - σ + (v + σ - (v - σ)) * y)))
    congr 2
    simp only [hα]; ring
  have s1 : ((Curve.ofFun f).part (φ (t - τ)) (φ (t + τ))).subarc
      ((Curve.ofFun f).part (φ' (v - σ)) (φ' (v + σ))) :=
    part_in_part _ hφ'ab (hτs al).2.1.1.le hφab.le (hτs ar).2.1.2.le
  have s2 : (phys I (G.part (α (v - σ)) (α (v + σ)))).subarc (phys I (G.part a₁ b₁)) := by
    have hlt : a₁ < b₁ := h1.trans h2
    have hsub : (G.part a₁ b₁).trace ⊆ G.trace := by
      rw [IGBlueprint.Lib.N15_1.trace_part G ha₁ hlt.le hb₁]
      rintro _ ⟨s, -, rfl⟩
      exact IGBlueprint.Lib.N9_8.run_mem_trace G s
    exact N60_1Fin.subarc_map (part_in_part G hlt (hσs vl).2.2.1.le hcd (hσs vr).2.2.2.le) (cI.mono hsub)
  have s3 : (phys J (H.part (t - τ) (t + τ))).subarc (phys J R') := by
    rw [e3]
    refine N63_1Fin.subarc_trans s1 ?_
    rw [← e4]
    exact N63_1Fin.subarc_trans s2 harc
  -- take the map of `J` off
  set X := H.part (t - τ) (t + τ) with hX
  have hXb : X.trace ⊆ pt '' Metric.ball c' ε' := by
    rw [hX, IGBlueprint.Lib.N15_1.trace_part H a0 hab a1]
    rintro _ ⟨s, hs, rfl⟩
    exact (hτs hs).2.2
  set K := X.trace ∪ R'.trace with hK
  have hKc : IsCompact K := (IGBlueprint.Lib.N37_3.isCompact_trace X).union (IGBlueprint.Lib.N37_3.isCompact_trace R')
  have hKb : K ⊆ pt '' Metric.ball c' ε' := union_subset hXb hR
  have hKcl : K ⊆ pt '' {z : ℂ | z.re ∈ Icc 0 J.modulus} := by
    refine hKb.trans (image_mono fun z hz => ?_)
    have h : z.re ∈ Ioo 0 J.modulus := hballJ hz
    exact Ioo_subset_Icc_self h
  have cK : ContinuousOn (J.logPoint ∘ value) K := (psi_cont hJ).mono hKcl
  have iK : InjOn (J.logPoint ∘ value) K := by
    intro p hp q hq he
    obtain ⟨a, ha, rfl⟩ := hKb hp
    obtain ⟨b, hb, rfl⟩ := hKb hq
    rw [psi_inj_ball hJ hballJ hπ ha hb he]
  set ι := InverseOn (J.logPoint ∘ value) K with hι
  have cι : ContinuousOn ι ((J.logPoint ∘ value) '' K) := N14_1.continuousOn_inverseOn hKc cK iK
  have back : ∀ Y : Curve, Y.trace ⊆ K → (Y.map (J.logPoint ∘ value)).map ι = Y := by
    intro Y hY
    rw [N60_4Fin.map_comp (cK.mono hY) (cι.mono (image_mono hY))]
    exact N60_4Fin.map_self fun y hy => N6_4Fin.inverseOn_eq iK (hY hy)
  have s4 := N60_1Fin.subarc_map (f := ι) s3 (cι.mono (by
    change (R'.map (J.logPoint ∘ value)).trace ⊆ _
    rw [map_trace_on R' (cK.mono subset_union_right)]
    exact image_mono subset_union_right))
  change ((X.map (J.logPoint ∘ value)).map ι).subarc ((R'.map (J.logPoint ∘ value)).map ι) at s4
  rwa [back X subset_union_left, back R' subset_union_right] at s4

end IGBlueprint.Root79Line2


/-! ## `JExtends`, root: the same nesting with a stopped line 2 of the old cut -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N62_7Fin
open scoped NNReal ENNReal Real Classical

/-! ### The named parts -/

/-- `H` of `J` is, read by the closed-strip map `Φc`, the rest of the stopped line `A` of `I`; with every property of a
stopped line 2 of `J` which speaks of the curve alone -/
def IsStoppedTail (I J : AnnularCut) (Φc : ℂ → ℂ) (A H : Curve) : Prop :=
  (∃ T₀ ∈ Ico (0 : ℝ) 1, A.part T₀ 1 = H.map (fun q => pt (Φc (value q)))) ∧ H.Simple ∧ H.start = J.start true ∧
    H.finish ∈ J.strip ∧ H.trace ⊆ J.strip ∪ J.base

/-- (S0) A stopped line 2 of `I` which ends near enough to the outer edge has a rest which is a curve of `J`. -/
def TailDeep (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∃ R < I.modulus, ∀ A,
    I.lineBefore p h true A → (∀ w, A.finish = pt w → R < w.re) → ∃ H, IsStoppedTail I J Φc A H

/-- (S1) In the strip of `J` that rest runs along disc rays of `J` with starts in `Starts Φ`. -/
def TailRayedStopped (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ t ∈ Ioo (0 : ℝ) 1, H.run t ∈ J.strip →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), DiscOk J (Starts Φ) (c,z,δ,η,ε) ∧ 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
        (H.part a b).subarc (lineOf p J (restrictField J.window h) true (.inl (c,z,δ,η,ε)))

/-- The point of the strip of `J` lies, in the plane, on the inner edge of the strip of `I`. -/
def OldPoint (I J : AnnularCut) (x : Sph) : Prop :=
  J.logPoint (value x) ∈ (fun w => I.logPoint (value w)) '' I.base

/-- the conclusion at one time on the inner edge of `J` -/
def AtInner (p : PairParameters) (J : AnnularCut) (h : Fld J.window) (H : Curve) (t : ℝ) : Prop :=
  ∃ (c ε : ℚ) (y a b : ℝ), EdgeOk p J true (c,ε,y) ∧ 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
    (H.part a b).subarc (lineOf p J h true (.inr (c,ε,y)))

/-- (S2a) contacts of that rest with the inner edge of `I` -/
def OldContactStopped (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ t ∈ Ioo (0 : ℝ) 1, H.run t ∈ J.base → OldPoint I J (H.run t) →
      AtInner p J (restrictField J.window h) H t

/-- (S2b) contacts of that rest with line 1 -/
def LineContactStopped (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ t ∈ Ioo (0 : ℝ) 1, H.run t ∈ J.base → ¬ OldPoint I J (H.run t) →
      AtInner p J (restrictField J.window h) H t

/-- the edge line of `J` from its force mark -/
def forceLine (p : PairParameters) (J : AnnularCut) (h : Fld J.window) (c ε : ℚ) : Curve :=
  lineOf p J h true (.inr (c,ε,J.force))

/-- The curve begins along an edge line from the force mark. -/
def StartsOnEdge (p : PairParameters) (J : AnnularCut) (h : Fld J.window) (C : Curve) : Prop :=
  ∃ (c ε : ℚ) (b : ℝ), EdgeOk p J true (c,ε,J.force) ∧ 0 < b ∧ b ≤ 1 ∧ (C.part 0 b).subarc (forceLine p J h c ε)

/-- Two edge lines from the force mark start there and begin together. -/
def EdgeStart (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → J.separated → ∀ᵐ h ∂J.gaussian p, ∀ c ε c' ε' : ℚ,
    EdgeOk p J true (c,ε,J.force) → EdgeOk p J true (c',ε',J.force) →
      (forceLine p J h c ε).run 0 = J.start true ∧
        ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
          (forceLine p J h c ε).run '' Icc 0 u = (forceLine p J h c' ε').run '' Icc 0 v

/-- (S5a) no collision: the rest is the whole stopped line of `I` -/
def StartFreeStopped (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → phys J H = phys I A → StartsOnEdge p J (restrictField J.window h) H

/-- (S5b) after a collision: the start of the rest lies on line 1 -/
def StartHitStopped (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → phys J H ≠ phys I A → StartsOnEdge p J (restrictField J.window h) H

/-- (S2) Where that rest is on the inner edge of `J`, it runs along edge lines of `J`. -/
def TailAtInnerStopped (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ t ∈ Ioo (0 : ℝ) 1, H.run t ∈ J.base →
      AtInner p J (restrictField J.window h) H t

/-- (S5) A stopped line 2 of `J` and that rest begin together. -/
def TailBeginsStopped (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ B, J.lineBefore p (restrictField J.window h) true B →
      ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, B.run '' Icc 0 u = H.run '' Icc 0 v

/-- the disc rays of `I` with rational starts run finely along a stopped line 2 of `I`, inside one open set given before
the field -/
def FollowsInside (p : PairParameters) : Prop :=
  p.good → ∀ I : AnnularCut, Good p I → ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ I.openStrip →
    ∀ᵐ h ∂I.gaussian p, ∀ G, I.lineBefore p h true G → ∀ t ∈ Ioo (0 : ℝ) 1,
      G.run t ∈ I.strip → value (G.run t) ∈ Ω →
        ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), DiscOk I {z | ratPoint z} (c,z,δ,η,ε) ∧ Metric.ball c ε ⊆ Ω ∧
          0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧ (G.part a b).subarc (lineOf p I h true (.inl (c,z,δ,η,ε)))

/-- (Q1) for stopped lines: the same with every open set chosen after the field -/
def FineRaysStopped (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ G, I.lineBefore p h true G → ∀ t ∈ Ioo (0 : ℝ) 1,
    G.run t ∈ I.strip → ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ I.openStrip → value (G.run t) ∈ Ω →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), DiscOk I {z | ratPoint z} (c,z,δ,η,ε) ∧ Metric.ball c ε ⊆ Ω ∧
        0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧ (G.part a b).subarc (lineOf p I h true (.inl (c,z,δ,η,ε)))

/-- Countably many rational discs give every open set. -/
theorem fineRaysStopped_of (p : PairParameters) (hp : p.good) (hf : FollowsInside p) : FineRaysStopped p := by
  intro I good
  set ball : ℚ × ℚ × ℚ → Set ℂ := fun q => Metric.ball ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) (q.2.2 : ℝ) with hball
  have all : ∀ᵐ h ∂I.gaussian p, ∀ q : ℚ × ℚ × ℚ, ball q ⊆ I.openStrip →
      ∀ G, I.lineBefore p h true G → ∀ t ∈ Ioo (0 : ℝ) 1, G.run t ∈ I.strip → value (G.run t) ∈ ball q →
        ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), DiscOk I {z | ratPoint z} (c,z,δ,η,ε) ∧ Metric.ball c ε ⊆ ball q ∧
          0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧ (G.part a b).subarc (lineOf p I h true (.inl (c,z,δ,η,ε))) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : ball q ⊆ I.openStrip
    · filter_upwards [hf hp I good (ball q) Metric.isOpen_ball hq] with h u _ using u
    · exact ae_of_all _ fun h h' => absurd h' hq
  filter_upwards [all] with h u G hG t ht hs Ω hΩ hΩI hv
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ _ hv
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (show r/4 < r/2 by linarith)
  obtain ⟨c, ⟨x, y, hc⟩, hcw⟩ := rat_near (value (G.run t)) (show (0 : ℝ) < r/4 by linarith)
  have hsub : ball (x, y, ρ) ⊆ Ω := by
    refine Subset.trans ?_ hrΩ
    show Metric.ball ((x : ℂ) + (y : ℂ) * Complex.I) (ρ : ℝ) ⊆ Metric.ball (value (G.run t)) r
    rw [← hc]
    refine Metric.ball_subset_ball' ?_
    rw [dist_comm]
    linarith
  have hin : value (G.run t) ∈ ball (x, y, ρ) := by
    show value (G.run t) ∈ Metric.ball ((x : ℂ) + (y : ℂ) * Complex.I) (ρ : ℝ)
    rw [← hc, Metric.mem_ball]
    linarith
  obtain ⟨c', z, δ, η, ε, a, b, ok, hs', rest⟩ := u (x, y, ρ) (hsub.trans hΩI) G hG t ht hs hin
  exact ⟨c', z, δ, η, ε, a, b, ok, hs'.trans hsub, rest⟩

/-! ### Pieces of curves -/

theorem part_subarc_part (A : Curve) {a b b' : ℝ} (hab : a ≤ b') (hb' : b' ≤ b) (h0 : a < b) :
    (A.part a b').subarc (A.part a b) := by
  obtain ⟨κ, k0, -, -, km, hk⟩ := IGBlueprint.Lib.N60_4Fin.sub_part A a b
  have d : 0 < b - a := by linarith
  set t := (b'-a)/(b-a) with htd
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith)⟩
  refine ⟨0, unitInterval.zero_mem, κ t, ⟨(km ht).1, (km ht).2⟩, ?_⟩
  have := hk 0 t le_rfl ht.1 ht.2
  rw [k0] at this
  rw [this]
  have e1 : a + (b - a) * 0 = a := by ring
  have e2 : a + (b - a) * t = b' := by rw [htd, mul_div_cancel₀ _ d.ne']; ring
  rw [e1, e2]

/-- An initial piece of a stopped line which ends in the strip is a stopped line. -/
theorem lineBefore_initial {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A : Curve}
    (hA : I.lineBefore p h s A) {τ : ℝ} (hτ : τ ∈ unitInterval) (hτ0 : 0 < τ) (hfin : A.run τ ∈ I.strip) :
    I.lineBefore p h s (A.part 0 τ) := by
  obtain ⟨sim, st, -, tr, fol⟩ := hA
  have run : ∀ x ∈ Icc (0 : ℝ) 1, (A.part 0 τ).run x = A.run (τ*x) := fun x hx =>
    IGBlueprint.Lib.N27_1.CurveSplit.run_part0 A hτ hx
  have mem : ∀ x ∈ Icc (0 : ℝ) 1, τ*x ∈ unitInterval := fun x hx => unitInterval.mul_mem hτ hx
  -- cut a witness interval before the new end
  have cut : ∀ x a b : ℝ, x ∈ Ico (0 : ℝ) 1 → 0 ≤ a → a ≤ τ*x → τ*x < b →
      ∃ b', τ*x < b' ∧ b' ≤ b ∧ b' < τ ∧ x < b'/τ ∧ b'/τ < 1 ∧ (A.part 0 τ).part (a/τ) (b'/τ) = A.part a b' := by
    intro x a b hx ha hax hxb
    have hxτ : τ*x < τ := mul_lt_of_lt_one_right hτ0 hx.2
    refine ⟨min b ((τ*x+τ)/2), lt_min hxb (by linarith), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hτ0, mul_comm]; exact lt_min hxb (by linarith)
    · rw [div_lt_one hτ0]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · have h1 : τ*x < min b ((τ*x+τ)/2) := lt_min hxb (by linarith)
      have h2 : min b ((τ*x+τ)/2) ≤ τ := le_trans (min_le_right _ _) (by linarith)
      have aI : a/τ ∈ unitInterval := ⟨div_nonneg ha hτ0.le, (div_le_one hτ0).2 (by linarith)⟩
      have bI : min b ((τ*x+τ)/2)/τ ∈ unitInterval :=
        ⟨div_nonneg (by linarith [mul_nonneg hτ0.le hx.1]) hτ0.le, (div_le_one hτ0).2 h2⟩
      rw [IGBlueprint.Root79Back.part_part A hτ aI bI, mul_div_cancel₀ _ hτ0.ne', mul_div_cancel₀ _ hτ0.ne']
  refine ⟨IGBlueprint.Lib.N4_5B.simple_part sim le_rfl hτ0 hτ.2, ?_, ?_, ?_, ?_⟩
  · show (A.part 0 τ).run 0 = I.start s
    rw [run 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; exact st
  · rw [IGBlueprint.Lib.N1_1J.part_finish]; exact hfin
  · rintro _ ⟨x, hx, rfl⟩
    rw [run x hx]; exact tr (mem_image_of_mem _ (mem x hx))
  · refine (follows_iff p I h s _).2 ⟨?_, ?_⟩
    · intro t ht hst
      rw [run t (Ioo_subset_Icc_self ht)] at hst
      have hτt : τ*t ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hτ0 ht.1, (mul_lt_of_lt_one_right hτ0 ht.2).trans_le hτ.2⟩
      obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, a0, a1, a2, a3, a4⟩ :=
        ((follows_iff p I h s A).1 fol).1 (τ*t) hτt hst
      obtain ⟨b', c1, c2, c3, c4, c5, ce⟩ := cut t a b (Ioo_subset_Ico_self ht) a0.le a1.le a2
      refine ⟨c, z, δ, η, ε, a/τ, b'/τ, h1, h2, h3, h4, h5, h6, h7, div_pos a0 hτ0, ?_, c4, c5, ?_⟩
      · rw [div_lt_iff₀ hτ0, mul_comm]; exact a1
      · rw [ce]
        exact IGBlueprint.Lib.N63_1Fin.subarc_trans (part_subarc_part A (a1.trans c1).le c2 (a1.trans a2)) a4
    · intro t ht hbase
      rw [run t (Ico_subset_Icc_self ht)] at hbase
      have hτt : τ*t ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg hτ0.le ht.1, (mul_lt_of_lt_one_right hτ0 ht.2).trans_le hτ.2⟩
      obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, a2, a3, a4⟩ := ((follows_iff p I h s A).1 fol).2 (τ*t) hτt hbase
      have ab : 0 ≤ a ∧ a ≤ τ*t := by
        rcases h4 with ⟨-, rfl, -⟩ | ⟨a0, a1, -⟩
        · exact ⟨le_rfl, hτt.1⟩
        · exact ⟨a0.le, a1.le⟩
      obtain ⟨b', c1, c2, c3, c4, c5, ce⟩ := cut t a b ht ab.1 ab.2 a2
      refine ⟨c, ε, y, a/τ, b'/τ, h1, h2, h3, ?_, h5, c4, c5, ?_⟩
      · rcases h4 with ⟨e, a0, ey⟩ | ⟨a0, a1, ex⟩
        · refine Or.inl ⟨?_, by rw [a0, zero_div], ey⟩
          exact (mul_eq_zero.1 e).resolve_left hτ0.ne'
        · refine Or.inr ⟨div_pos a0 hτ0, ?_, ex⟩
          rw [div_lt_iff₀ hτ0, mul_comm]; exact a1
      · rw [ce]
        exact IGBlueprint.Lib.N63_1Fin.subarc_trans
          (part_subarc_part A (ab.2.trans c1.le) c2 (ab.2.trans_lt a2)) a4

/-! ### The closed-strip map on curves of `J` -/

theorem strip_base_closed (J : AnnularCut) (hJ : 0 < J.modulus) :
    J.strip ∪ J.base ⊆ pt '' IGBlueprint.Root79Tail.closedStrip J.modulus := by
  rintro q (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
  · exact ⟨z, Ioo_subset_Icc_self hz, rfl⟩
  · refine ⟨z, ?_, rfl⟩
    show z.re ∈ Icc 0 J.modulus
    rw [show z.re = 0 from hz]; exact ⟨le_rfl, hJ.le⟩

theorem cont_read {I J : AnnularCut} {Φ Φc : ℂ → ℂ} (hc : IGBlueprint.Root79Tail.Closes I J Φ Φc) :
    ContinuousOn (fun q => pt (Φc (value q))) (pt '' IGBlueprint.Root79Tail.closedStrip J.modulus) := by
  rintro q ⟨z, hz, rfl⟩
  show Tendsto (fun q => pt (Φc (value q))) (𝓝[pt '' IGBlueprint.Root79Tail.closedStrip J.modulus] (pt z))
    (𝓝 (pt (Φc z)))
  rw [show 𝓝[pt '' IGBlueprint.Root79Tail.closedStrip J.modulus] (pt z)
      = map pt (𝓝[IGBlueprint.Root79Tail.closedStrip J.modulus] z) from OnePoint.nhdsWithin_coe_image _ _,
    tendsto_map'_iff]
  exact (OnePoint.continuous_coe.tendsto _).comp (hc.cont z hz)

theorem cont_value (S : Set ℂ) : ContinuousOn value (pt '' S) := by
  rintro q ⟨z, hz, rfl⟩
  show Tendsto value (𝓝[pt '' S] (pt z)) (𝓝 z)
  rw [show 𝓝[pt '' S] (pt z) = map pt (𝓝[S] z) from OnePoint.nhdsWithin_coe_image _ _, tendsto_map'_iff]
  exact tendsto_id'.2 nhdsWithin_le_nhds

/-! ### The root -/

/-- **`JExtends`** from the stopped lines of `I` and the named parts. -/
theorem jExtends_of (p : PairParameters) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (h0 : TailDeep p) (h1 : TailRayedStopped p) (h2 : TailAtInnerStopped p) (h3 : RaysNoBranch p)
    (h4 : EdgesNest p) (h5 : TailBeginsStopped p) : IGBlueprint.Root79Back.JExtends p := by
  intro I good s hs K hK
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  have far : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1/((n:ℝ)+1) < I.modulus →
      ∃ A, I.lineBefore p h true A ∧ ∃ w, A.finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1/((n:ℝ)+1) < I.modulus
    · filter_upwards [lI.2.1 true n hn] with h u _
      obtain ⟨A, hA, hw, -⟩ := u
      exact ⟨A, hA, hw⟩
    · exact ae_of_all _ fun h h' => absurd h' hn
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1, ae_given hK far, h0 I good s hs K hK,
    h1 I good s hs K hK, h2 I good s hs K hK, h3 I good s hs K hK, h5 I good s hs K hK]
    with J hprob feq fgrow ffar e0 e1 e2 e3 e5
  intro hm hs' hlaw hsep
  haveI := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have houter : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  have edges : ∀ᵐ h ∂K J,
      (∀ i, EdgeOk p J true i → (lineOf p J (restrictField J.window h) true (.inr i)).Simple) ∧
        ∀ i j, EdgeOk p J true i → EdgeOk p J true j →
          NoBranch (lineOf p J (restrictField J.window h) true (.inr i))
            (lineOf p J (restrictField J.window h) true (.inr j)) := by
    have base := h4 J hm hsep
    rw [← hlaw.2] at base
    exact ae_of_ae_map hlaw.1 base
  filter_upwards [edges, ffar, e0 hm hs' hlaw hsep, e1 hm hs' hlaw hsep, e2 hm hs' hlaw hsep, e3 hm hs' hlaw hsep,
    e5 hm hs' hlaw hsep] with h eg far r0 r1 r2 r3 r5
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc B hB
  have grown : IGBlueprint.Root79Tail.Grown I J A1 T Φ :=
    ⟨good.1, good.2.1, hm, hsep, houter, ⟨hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2.1⟩, hg.1, hg.2.1, hΦ⟩
  have mI : 0 < I.modulus := good.1.2.2.2.1
  have mJ : 0 < J.modulus := hm.2.2.2.1
  set f : Sph → Sph := fun q => pt (Φc (value q)) with hf
  have closedB : B.trace ⊆ pt '' IGBlueprint.Root79Tail.closedStrip J.modulus :=
    hB.2.2.2.1.trans (strip_base_closed J mJ)
  -- the path of `B` in the strip of `J`
  set z : ℝ → ℂ := fun x => value (B.run x) with hz
  have inB : ∀ x ∈ Icc (0 : ℝ) 1, B.run x = pt (z x) ∧ (z x).re ∈ Ico 0 J.modulus := by
    intro x hx
    rcases hB.2.2.2.1 (mem_image_of_mem B.run hx) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩ <;>
      (have wv : z x = v := by show value (B.run x) = v; rw [← e]; rfl) <;> rw [wv, ← e] <;> refine ⟨rfl, ?_⟩
    · exact Ioo_subset_Ico_self hv
    · rw [show v.re = 0 from hv]; exact ⟨le_rfl, mJ⟩
  have zc : ContinuousOn z (Icc (0 : ℝ) 1) :=
    (cont_value _).comp (IGBlueprint.Root79Back.crun B) fun x hx => closedB (mem_image_of_mem B.run hx)
  have zi : InjOn z (Icc (0 : ℝ) 1) := by
    intro a ha b hb e
    exact hB.1 ha hb (by rw [(inB a ha).1, (inB b hb).1, e])
  -- the read curve stays away from the outer edge
  have reCont : ContinuousOn (fun x => (Φc (z x)).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn (hc.cont.comp zc fun x hx => Ico_subset_Icc_self (inB x hx).2)
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ))) reCont
  have below : (Φc (z xm)).re < I.modulus := by
    have cl : z xm ∈ IGBlueprint.Root79Tail.closedStrip J.modulus := Ico_subset_Icc_self (inB xm hxm).2
    refine lt_of_le_of_ne (hc.maps _ cl).2 fun e => ?_
    exact (inB xm hxm).2.2.ne ((hc.edge _ cl).2 e)
  obtain ⟨R, hR, deep⟩ := r0 A1 T hA1 hg Φ hΦ l0 l1 Φc hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (I.modulus - max R (Φc (z xm)).re) I.modulus from
    lt_min (sub_pos.2 (max_lt hR below)) mI)
  obtain ⟨A, hA, w, hAw, hwre⟩ := far n (hn.trans_le (min_le_right _ _))
  have past : max R (Φc (z xm)).re < w.re := by
    have := hn.trans_le (min_le_left _ _)
    rw [hwre]; linarith
  obtain ⟨H, hH⟩ := deep A hA (fun w' e => by
    have : w' = w := OnePoint.coe_injective (e.symm.trans hAw)
    subst this
    exact (le_max_left _ _).trans_lt past)
  -- the two curves of `J` nest
  set h' := restrictField J.window h with hh'
  set Rl : LineIx × ℝ × ℝ → Curve := fun i => (lineOf p J h' true i.1).part i.2.1 i.2.2 with hRl
  have whole : ∀ k, Rl (.inr k, 0, 1) = lineOf p J h' true (.inr k) := fun k => part_one _
  have cover : ∀ C : Curve, C.Simple → (∀ t ∈ Ioo (0 : ℝ) 1, C.run t ∈ J.strip ∨ C.run t ∈ J.base) →
      (∀ t ∈ Ioo (0 : ℝ) 1, C.run t ∈ J.strip →
        ∃ (i : ℂ × ℂ × ℚ × ℚ × ℚ) (a b : ℝ), DiscOk J (Starts Φ) i ∧ 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
          (C.part a b).subarc (lineOf p J h' true (.inl i))) →
      (∀ t ∈ Ioo (0 : ℝ) 1, C.run t ∈ J.base →
        ∃ (k : ℚ × ℚ × ℝ) (a b : ℝ), EdgeOk p J true k ∧ 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
          (C.part a b).subarc (lineOf p J h' true (.inr k))) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (i : LineIx × ℝ × ℝ) (a b : ℝ), 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
        Usable p J (Starts Φ) (C.run t) i ∧ (Rl i).Simple ∧ (C.part a b).subarc (Rl i) := by
    intro C hC inside rays edge t ht
    rcases inside t ht with hx | hx
    · obtain ⟨i, a, b, ok, ha, hat, htb, hb, hsub⟩ := rays t ht hx
      obtain ⟨u, hu, v, hv, he⟩ := hsub
      have hsim : (C.part a b).Simple := IGBlueprint.Lib.N4_5B.simple_part hC ha (hat.trans htb) hb
      have he' : Rl (.inl i, u, v) = C.part a b := he
      refine ⟨(.inl i, u, v), a, b, ha, hat, htb, hb, ⟨hx, ok, hu.1, hv.1, hv.2⟩, he' ▸ hsim, ?_⟩
      rw [he']
      exact ⟨0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, part_one _⟩
    · obtain ⟨k, a, b, ok, ha, hat, htb, hb, hsub⟩ := edge t ht hx
      refine ⟨(.inr k, 0, 1), a, b, ha, hat, htb, hb, ⟨hx, ok, rfl, rfl⟩, ?_, ?_⟩
      · rw [whole]; exact eg.1 k ok
      · rw [whole]; exact hsub
  have follows := hB.2.2.2.2
  have coverB := cover B hB.1 (fun t ht => hB.2.2.2.1 (mem_image_of_mem _ ⟨ht.1.le, ht.2.le⟩))
    (fun t ht hx => by
      obtain ⟨c, z', δ, η, ε, a, b, hcr, hz', d1, d2, d3, hzV, hU, ha, hat, htb, hb, hsub⟩ := follows.1 t ht hx
      exact ⟨(c,z',δ,η,ε), a, b, ⟨hcr, Or.inl hz', d1, d2, d3, hzV, hU⟩, ha.le, hat, htb, hb.le, hsub⟩)
    (fun t ht hx => by
      obtain ⟨c, ε, y, a, b, hε, d2, hy, hcase, hr, htb, hb, hsub⟩ := follows.2 t ⟨ht.1.le, ht.2⟩ hx
      rcases hcase with ⟨h0', -, -⟩ | ⟨ha, hat, hx'⟩
      · exact absurd h0' ht.1.ne'
      exact ⟨(c,ε,y), a, b, ⟨hε, d2, hy, Or.inr hx', hr⟩, ha.le, hat, htb, hb.le, hsub⟩)
  have coverH := cover H hH.2.1 (fun t ht => hH.2.2.2.2 (mem_image_of_mem _ ⟨ht.1.le, ht.2.le⟩))
    (fun t ht hx => by
      obtain ⟨c, z', δ, η, ε, a, b, ok, rest⟩ := r1 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx
      exact ⟨(c,z',δ,η,ε), a, b, ok, rest⟩)
    (fun t ht hx => by
      obtain ⟨c, ε, y, a, b, ok, rest⟩ := r2 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx
      exact ⟨(c,ε,y), a, b, ok, rest⟩)
  have start : B.run 0 = H.run 0 := hB.2.1.trans hH.2.2.1.symm
  have nest : B.Prefix H ∨ H.Prefix B := by
    refine nested_of_pieces Rl (Usable p J (Starts Φ)) hB.1 hH.2.1 start
      (r5 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH B hB) coverB coverH ?_
    rintro x ⟨i | i, u, v⟩ ⟨j | j, u', v'⟩ hi hj hSi hSj
    · exact r3 A1 T hA1 hg Φ hΦ l0 l1 i j hi.2.1 hj.2.1 u v u' v' hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
        hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2 hSi hSj
    · exact (stripBase J hi.1 hj.1).elim
    · exact (stripBase J hj.1 hi.1).elim
    · obtain ⟨-, oki, rfl, rfl⟩ := hi
      obtain ⟨-, okj, rfl, rfl⟩ := hj
      rw [whole, whole]
      exact eg.2 i j oki okj
  -- read on the side of `I`
  obtain ⟨⟨T₀, hT₀, hAH⟩, -⟩ := hH.imp_right id
  have closedH : H.trace ⊆ pt '' IGBlueprint.Root79Tail.closedStrip J.modulus :=
    hH.2.2.2.2.trans (strip_base_closed J mJ)
  have fH : ContinuousOn f H.trace := (cont_read hc).mono closedH
  have Fc : ContinuousOn (fun x => f (H.run x)) (Icc (0 : ℝ) 1) :=
    fH.comp (IGBlueprint.Root79Back.crun H) fun x hx => mem_image_of_mem H.run hx
  obtain ⟨κ, hκ⟩ := exists_clocked Fc
  have eAH : A.part T₀ 1 = Curve.ofFun (fun x => f (H.run x)) := hAH
  -- the read curve does not reach the level where `A` ends
  have long : B.Prefix H := by
    refine nest.resolve_right fun hpre => ?_
    obtain ⟨t, ht, e⟩ := hpre
    have h7 : B.run t = H.finish := by
      have h8 := congrArg Curve.finish e
      rwa [IGBlueprint.Lib.N1_1J.part_finish] at h8
    have h9 : A.finish = f (B.run t) := by
      have h10 : (A.part T₀ 1).finish = f (H.run 1) := by rw [eAH]; exact hκ.finish
      rw [IGBlueprint.Lib.N1_1J.part_finish] at h10
      show A.run 1 = f (B.run t)
      rw [h10, h7]; rfl
    have h11 : w = Φc (z t) := OnePoint.coe_injective (hAw.symm.trans h9)
    have h12 : (Φc (z t)).re ≤ (Φc (z xm)).re := hmax ht
    exact absurd ((le_max_right R _).trans_lt past) (not_lt.2 (h11 ▸ h12))
  -- the initial piece of `A` which ends where `B` ends
  obtain ⟨t, ht, e⟩ := long
  have fB : ContinuousOn f B.trace := (cont_read hc).mono closedB
  have Bc : ContinuousOn (fun x => f (B.run x)) (Icc (0 : ℝ) 1) :=
    fB.comp (IGBlueprint.Root79Back.crun B) fun x hx => mem_image_of_mem B.run hx
  have eB : B.map f = (A.part T₀ 1).part 0 (κ t) := by
    have h6 : B.map f = Curve.ofFun (fun s => f (H.run (0 + (t - 0) * s))) := by
      rw [← e]; exact IGBlueprint.Lib.N60_4Fin.part_map le_rfl ht.1 ht.2 fH
    have h7 := IGBlueprint.Lib.N47_2Fin.part_of (d := Curve.ofFun (fun x => f (H.run x)))
      (G := fun x => f (H.run x)) ht.1 (hκ.cont.mono (Icc_subset_Icc_right ht.2))
      (hκ.mono.mono (Icc_subset_Icc_right ht.2)) (fun x hx => hκ.run x ⟨hx.1, hx.2.trans ht.2⟩)
    rw [hκ.toClk.zero] at h7
    rw [h6, eAH, h7]
  obtain ⟨κ', k0, -, ks, -, hk⟩ := IGBlueprint.Lib.N60_4Fin.sub_part A T₀ 1
  obtain ⟨β, hβ, hβt⟩ := ks (hκ.maps ht)
  set τ : ℝ := T₀ + (1 - T₀) * β with hτ
  have eB' : B.map f = A.part T₀ τ := by
    have h7 := hk 0 β le_rfl hβ.1 hβ.2
    rw [k0, hβt] at h7
    rw [eB, h7, mul_zero, add_zero]
  have d0 : 0 < 1 - T₀ := by linarith [hT₀.2]
  have bt : (Curve.ofFun (fun x => f (B.run x))).trace = (fun x => f (B.run x)) '' Icc (0 : ℝ) 1 ∧
      (Curve.ofFun (fun x => f (B.run x))).finish = f (B.run 1) := by
    obtain ⟨ψ, hψ⟩ := exists_clocked Bc
    exact ⟨hψ.trace, hψ.finish⟩
  have eBF : A.part T₀ τ = Curve.ofFun (fun x => f (B.run x)) := eB'.symm
  have β0 : 0 < β := by
    refine hβ.1.lt_of_ne fun h0' => ?_
    have cst : A.part T₀ τ = Curve.ofFun (fun _ => A.run T₀) := by
      have : τ = T₀ := by rw [hτ, ← h0', mul_zero, add_zero]
      rw [this]
      exact IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun x => by rw [sub_self, zero_mul, add_zero]
    obtain ⟨c, hcI, hne⟩ := IGBlueprint.Root79Back.not_const grown hc zero_lt_one zc zi (fun x hx => (inB x hx).2)
    obtain ⟨ψ, hψ⟩ := exists_clocked (continuousOn_const : ContinuousOn (fun _ : ℝ => A.run T₀) (Icc (0 : ℝ) 1))
    have h8 : (fun x => f (B.run x)) '' Icc (0 : ℝ) 1 ⊆ {A.run T₀} := by
      rw [← bt.1, ← eBF, cst, hψ.trace]
      rintro _ ⟨_, _, rfl⟩
      rfl
    have h9 : f (B.run c) = f (B.run 0) :=
      (h8 (mem_image_of_mem _ hcI)).trans (h8 (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)).symm
    exact hne (OnePoint.coe_injective h9)
  have τlo : T₀ < τ := by rw [hτ]; nlinarith
  have τhi : τ ≤ 1 := by rw [hτ]; nlinarith [hβ.2]
  have τ0 : 0 < τ := hT₀.1.trans_lt τlo
  have τI : τ ∈ unitInterval := ⟨τ0.le, τhi⟩
  have endτ : A.run τ ∈ I.strip := by
    have h8 : A.run τ = f (B.run 1) := by
      have h9 := congrArg Curve.finish eBF
      rw [IGBlueprint.Lib.N1_1J.part_finish, bt.2] at h9
      exact h9
    obtain ⟨v, hv, ev⟩ := hB.2.2.1
    have h10 : f (B.run 1) = pt (Φ v) := by
      show pt (Φc (value B.finish)) = pt (Φ v)
      rw [← ev]
      exact congrArg pt (hc.eq hv)
    rw [h8, h10]
    exact ⟨Φ v, (hΦ.2.1 v hv).1, rfl⟩
  refine ⟨A.part 0 τ, lineBefore_initial hA τI τ0 endτ, T₀/τ,
    ⟨div_nonneg hT₀.1 τ0.le, (div_lt_one τ0).2 τlo⟩, ?_⟩
  have aI : T₀/τ ∈ unitInterval := ⟨div_nonneg hT₀.1 τ0.le, ((div_lt_one τ0).2 τlo).le⟩
  rw [IGBlueprint.Root79Back.part_part A τI aI unitInterval.one_mem, mul_div_cancel₀ _ τ0.ne', mul_one]
  exact eB'.symm

end IGBlueprint.Root79Line2

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- **`TailRayed` for stopped lines** from the fine rays of `I` and the transport of a ray into `J`. -/
theorem tailRayedStopped_of (p : PairParameters) (hfine : FineRaysStopped p) (hcar : RayCarriedRead p) :
    TailRayedStopped p := by
  intro I good s hs K hK
  filter_upwards [hcar I good s hs K hK, ae_given hK (hfine I good)] with J car fine
  intro hm hs' hlaw hsep
  filter_upwards [car hm hs' hlaw hsep, fine] with h car fine
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc G hG H hH t ht hHt
  have mJ : 0 < J.modulus := hm.2.2.2.1
  have closedH : H.trace ⊆ pt '' IGBlueprint.Root79Tail.closedStrip J.modulus :=
    hH.2.2.2.2.trans (strip_base_closed J mJ)
  set F : Sph → Sph := fun q => pt (Φc (value q)) with hF
  have hint : ∀ x ∈ H.trace, x ∈ J.strip → F x ∈ I.strip := by
    rintro x - ⟨w, hw, rfl⟩
    show pt (Φc w) ∈ I.strip
    rw [hc.eq hw]
    exact ⟨Φ w, (hΦ.2.1 w hw).1, rfl⟩
  have hcomm : ∀ x ∈ H.trace, I.logPoint (value (F x)) = J.logPoint (value x) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := closedH hx
    exact hc.comm w hw
  obtain ⟨t₁, ht₁, hGs, hGF, back⟩ :=
    tailReadLifted I J G H F good.1 hm hG.1 (hG.2.2.2.1.trans subset_union_left) hH.2.1
      (hH.2.2.2.2.trans subset_union_left) ((cont_read hc).mono closedH) hint hcomm hH.1 t ht hHt
  obtain ⟨w, hw, hwe⟩ := hHt
  have hv : value (H.run t) = w := by rw [← hwe]; rfl
  rw [hv] at back
  have hGv : value (G.run t₁) = Φ w := by
    rw [hGF]
    show Φc (value (H.run t)) = Φ w
    rw [hv]; exact hc.eq hw
  have hSJ : IsOpen J.openStrip := (isOpen_Ioo (a := (0 : ℝ)) (b := J.modulus)).preimage Complex.continuous_re
  -- a rational disc of `J` around `w`
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 hSJ w hw
  obtain ⟨ε', hε'0, hε'⟩ := exists_rat_btwn (show (0 : ℝ) < min (r/2) 1 from lt_min (by linarith) one_pos)
  have hε'r : (ε' : ℝ) < r/2 := hε'.trans_le (min_le_left _ _)
  have hε'1 : (ε' : ℝ) < 1 := hε'.trans_le (min_le_right _ _)
  obtain ⟨c', hc', hcw⟩ := rat_near w (show (0 : ℝ) < ε'/4 by linarith)
  set δ' : ℚ := ε'/4 with hδ'
  set η' : ℚ := ε'/2 with hη'
  have hδc : (δ' : ℝ) = (ε' : ℝ)/4 := by rw [hδ']; push_cast; ring
  have hηc : (η' : ℝ) = (ε' : ℝ)/2 := by rw [hη']; push_cast; ring
  have h12 : δ' < η' := by
    have : (δ' : ℝ) < η' := by rw [hδc, hηc]; linarith
    exact_mod_cast this
  have h23 : η' < ε' := by
    have : (η' : ℝ) < ε' := by rw [hηc]; linarith
    exact_mod_cast this
  have h2π : 2 * (ε' : ℝ) < π := by linarith [Real.pi_gt_three]
  have hwδ : w ∈ Metric.ball c' (δ' : ℝ) := by rw [Metric.mem_ball, hδc]; exact hcw
  have hwε : w ∈ Metric.ball c' (ε' : ℝ) := Metric.ball_subset_ball (by rw [hδc]; linarith) hwδ
  have hεJ : Metric.ball c' (ε' : ℝ) ⊆ J.openStrip := by
    refine Subset.trans ?_ hrJ
    refine Metric.ball_subset_ball' ?_
    rw [dist_comm]
    linarith
  have hδJ : Metric.ball c' (δ' : ℝ) ⊆ J.openStrip := (Metric.ball_subset_ball (by rw [hδc]; linarith)).trans hεJ
  have hsph : onSphere (win (Metric.ball c' (ε' : ℝ))) ⊆ J.strip := by
    rintro _ ⟨y, hy, rfl⟩
    rw [IGBlueprint.Lib.N79_1.points_disc] at hy
    exact ⟨y, hεJ hy, rfl⟩
  -- a fine ray of `I` inside the image of the disc
  set Ω := Φ '' Metric.ball c' (δ' : ℝ) with hΩ
  have hΩo : IsOpen Ω := reads_image_open p good.1 hm hΦ Metric.isOpen_ball hδJ
  have hΩI : Ω ⊆ I.openStrip := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hΦ.2.1 x (hδJ hx)).1
  have hGv' : value (G.run t₁) ∈ Ω := by rw [hGv]; exact ⟨w, hwδ, rfl⟩
  obtain ⟨c, z, δ, η, ε, a₁, b₁, ok, hsub, ha, hat, htb, hb, harc⟩ :=
    fine G hG t₁ ht₁ hGs Ω hΩo hΩI hGv'
  have hzε : z ∈ Metric.ball c (ε : ℝ) := by
    have hz := ok.2.2.2.2.2.1
    rw [IGBlueprint.Lib.N79_1.points_disc] at hz
    have e : (δ : ℝ) < ε := by exact_mod_cast ok.2.2.1.trans ok.2.2.2.1
    exact Metric.ball_subset_ball e.le hz
  obtain ⟨z', hz', hzz⟩ := hsub hzε
  have ok' : DiscOk J univ (c',z',δ',η',ε') := by
    refine ⟨hc', mem_univ _, h12, h23, h2π, ?_, hsph⟩
    rw [IGBlueprint.Lib.N79_1.points_disc]
    exact hz'
  have okU : DiscOk I (⋃ k : ℤ, ratShift k) (c,z,δ,η,ε) := by
    refine ⟨ok.1, mem_iUnion.2 ⟨0, ?_⟩, ok.2.2⟩
    show ratPoint (z - ((0 : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I))
    rw [Int.cast_zero, zero_mul, sub_zero]
    exact ok.2.1
  obtain ⟨htr, htr', hpre⟩ := car A1 T hA1 hg Φ hΦ l0 l1 c z δ η ε okU c' z' δ' η' ε' ok' hzz hsub
  set R := lineOf p I h true (.inl (c,z,δ,η,ε)) with hR
  set R' := lineOf p J (restrictField J.window h) true (.inl (c',z',δ',η',ε')) with hR'
  have hcI : Metric.ball c (ε : ℝ) ⊆ I.openStrip := (hsub.trans hΩI)
  have hcont : ContinuousOn (I.logPoint ∘ value) R.trace := by
    have h0 : ContinuousOn (I.logPoint ∘ value) (pt '' I.openStrip) := by
      refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 ?_
      have h1 : ContinuousOn (fun x => pt (localCoord (I.logPoint ∘ value) x)) I.openStrip :=
        OnePoint.continuous_coe.comp_continuousOn (rayFacts_marked p I good.1).diff.continuousOn
      exact h1.congr fun x hx => logPoint_pt I good.1 hx
    exact h0.mono (htr.trans (image_mono hcI))
  have harc' : (phys I (G.part a₁ b₁)).subarc (phys J R') :=
    IGBlueprint.Lib.N63_1Fin.subarc_trans (IGBlueprint.Lib.N60_1Fin.subarc_map harc hcont)
      (IGBlueprint.Lib.N63_1Fin.subarc_of_prefix hpre)
  obtain ⟨a, b, ha', hat', htb', hb', hfin⟩ :=
    back a₁ b₁ ha hat htb hb R' c' ε' hεJ h2π hwε htr' harc'
  have okZ : DiscOk J (Starts Φ) (c',z',δ',η',ε') := by
    refine ⟨hc', Or.inr ?_, ok'.2.2⟩
    rw [hzz]
    exact ok.2.1
  exact ⟨c', z', δ', η', ε', a, b, okZ, ha', hat', htb', hb', hfin⟩

theorem tailAtInnerStopped_of (p : PairParameters) (h1 : OldContactStopped p) (h2 : LineContactStopped p) :
    TailAtInnerStopped p := by
  intro I good s hs K hK
  filter_upwards [h1 I good s hs K hK, h2 I good s hs K hK] with J e1 e2
  intro hm hs' hlaw hsep
  filter_upwards [e1 hm hs' hlaw hsep, e2 hm hs' hlaw hsep] with h r1 r2
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx
  by_cases hold : OldPoint I J (H.run t)
  · exact r1 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx hold
  · exact r2 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx hold

theorem start_mem_base (J : AnnularCut) : J.start true ∈ J.base :=
  ⟨(J.force : ℂ)*Complex.I, by simp, rfl⟩

theorem tailBeginsStopped_of (p : PairParameters) (h4 : EdgesNest p) (hs4 : EdgeStart p) (hf : StartFreeStopped p)
    (hh : StartHitStopped p) : TailBeginsStopped p := by
  intro I good s hs K hK
  filter_upwards [hf I good s hs K hK, hh I good s hs K hK] with J e1 e2
  intro hm hs' hlaw hsep
  have edges : ∀ᵐ h ∂K J,
      (∀ i, EdgeOk p J true i → (lineOf p J (restrictField J.window h) true (.inr i)).Simple) ∧
      (∀ c ε c' ε' : ℚ, EdgeOk p J true (c,ε,J.force) → EdgeOk p J true (c',ε',J.force) →
        (forceLine p J (restrictField J.window h) c ε).run 0 = J.start true ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (forceLine p J (restrictField J.window h) c ε).run '' Icc 0 u =
              (forceLine p J (restrictField J.window h) c' ε').run '' Icc 0 v) := by
    have b1 := h4 J hm hsep
    have b2 := hs4 J hm hsep
    rw [← hlaw.2] at b1 b2
    filter_upwards [ae_of_ae_map hlaw.1 b1, ae_of_ae_map hlaw.1 b2] with h u v
    exact ⟨u.1, v⟩
  filter_upwards [edges, e1 hm hs' hlaw hsep, e2 hm hs' hlaw hsep] with h eg r1 r2
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH B hB
  set h' := restrictField J.window h with hh'
  have hrest : StartsOnEdge p J h' H := by
    by_cases hfree : phys J H = phys I A
    · exact r1 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH hfree
    · exact r2 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH hfree
  obtain ⟨c', ε', b', ok', hb0', hb1', hsub'⟩ := hrest
  have h0 : B.run 0 ∈ J.base := by
    have e : B.run 0 = J.start true := hB.2.1
    rw [e]
    exact start_mem_base J
  obtain ⟨c, ε, y, a, b, hε, d2, hy, hcase, hr, htb, hb, hsub⟩ := hB.2.2.2.2.2 0 ⟨le_rfl, one_pos⟩ h0
  rcases hcase with ⟨-, ha0, hyf⟩ | ⟨ha, hat, -⟩
  swap
  · exact absurd (ha.trans hat) (lt_irrefl _)
  simp only [if_true] at hyf
  subst ha0 hyf
  have ok : EdgeOk p J true (c,ε,J.force) := ⟨hε, d2, hy, Or.inl rfl, hr⟩
  have S := eg.2 c ε c' ε' ok ok'
  have S' := eg.2 c' ε' c ε ok' ok
  have start : B.run 0 = H.run 0 := hB.2.1.trans hH.2.2.1.symm
  exact beg_of_pieces hB.1 hH.2.1 (eg.1 _ ok) (eg.1 _ ok') ⟨htb, hb.le⟩ ⟨hb0', hb1'⟩ hsub hsub'
    (S.1.trans hB.2.1.symm) (S'.1.trans hH.2.2.1.symm) start S.2

/-- **`JExtends`** with `TailRayed`, `TailAtInner` and `TailBegins` cut down to their open parts. -/
theorem jExtends_of_parts (p : PairParameters) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (h0 : TailDeep p) (hQ : FollowsInside p) (hC : RayCarriedRead p) (h2a : OldContactStopped p)
    (h2b : LineContactStopped p) (h3 : RaysNoBranch p) (h4 : EdgesNest p) (hs4 : EdgeStart p)
    (h5a : StartFreeStopped p) (h5b : StartHitStopped p) : IGBlueprint.Root79Back.JExtends p :=
  jExtends_of p hL h0 (tailRayedStopped_of p (fineRaysStopped_of p hp hQ) hC) (tailAtInnerStopped_of p h2a h2b) h3 h4
    (tailBeginsStopped_of p h4 hs4 h5a h5b)

end IGBlueprint.Root79Line2


/-! ## `EdgeStart` (s3): it is the third clause of `lines_ae` for the cut `J` -/

namespace IGBlueprint.Root79Line2

theorem edgeStart_of (p : PairParameters) (hp : p.good) : EdgeStart p := by
  intro J hJ _
  filter_upwards [IGBlueprint.AnnularCut.lines_ae_of_facts p J hp (edgeFacts_marked p J hJ) true] with h hh
  intro c ε c' ε' h1 h2
  exact hh.2.2 c ε c' ε' h1 h2

end IGBlueprint.Root79Line2

