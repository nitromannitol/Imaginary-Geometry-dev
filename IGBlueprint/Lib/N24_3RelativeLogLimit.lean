import IGBlueprint.Lib.N24_3CircleOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A continuous logarithm on an inner collar extends across
the circle as a continuous function whenever its exponential has
a nonzero continuous extension there. The actual logarithm is
fixed by its value at an interior point of the local half-ball. -/
theorem relative_log_local_extension {q : ℂ} (hq : ‖q‖=1)
    {r : ℝ} (hr : 0< r) {L E : ℂ→ℂ}
    (hL : ContinuousOn L (D∩ball q r))
    (hE : ContinuousOn E (closedBall 0 1∩ball q r))
    (hEq : ∀ z∈D∩ball q r,Complex.exp (L z)=E z)
    (hEq0 : E q≠0) :
    ∃ δ>0,δ≤ r ∧ ∃ J : ℂ→ℂ,
      ContinuousOn J (closedBall 0 1∩ball q δ) ∧
      EqOn J L (D∩ball q δ) ∧
      ∀ z∈closedBall 0 1∩ball q δ,Complex.exp (J z)=E z := by
  let V := closedBall (0:ℂ) 1∩ball q r
  have hqV : q∈V := ⟨mem_closedBall_zero_iff.2 hq.le,mem_ball_self hr⟩
  have hC := ((hE q hqV).div_const (E q))
  have hslit0 : E q/E q∈Complex.slitPlane := by
    rw [div_self hEq0]
    exact Complex.one_mem_slitPlane
  obtain ⟨S,hSn,hS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hC.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hslit0))
  obtain ⟨δ₀,hδ₀,hδsub⟩ := Metric.mem_nhds_iff.1 hSn
  let δ := min δ₀ r
  have hδ : 0<δ := lt_min hδ₀ hr
  have hδr : δ≤ r := min_le_right _ _
  have hδ₀' : δ≤δ₀ := min_le_left _ _
  let W := closedBall (0:ℂ) 1∩ball q δ
  let U := D∩ball q δ
  have hWV : W⊆V := inter_subset_inter_right _ (ball_subset_ball hδr)
  have hUW : U⊆W := inter_subset_inter_left _ ball_subset_closedBall
  have hslit (z : ℂ) (hz : z∈W) : E z/E q∈Complex.slitPlane :=
    hS ⟨hδsub (ball_subset_ball hδ₀' hz.2),hWV hz⟩
  have hlog : ContinuousOn (fun z=>Complex.log (E z/E q)) W :=
    ((hE.mono hWV).div_const _).clog hslit
  have hqcl : q∈closure D := by
    rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball (0:ℂ) one_ne_zero]
    exact mem_closedBall_zero_iff.2 hq.le
  obtain ⟨w,hwB,hwD⟩ := mem_closure_iff_nhds.1 hqcl (ball q δ) (ball_mem_nhds _ hδ)
  have hwU : w∈U := ⟨hwD,hwB⟩
  have hUL : U⊆D∩ball q r := inter_subset_inter_right _ (ball_subset_ball hδr)
  let a := L w-Complex.log (E w/E q)
  let J := fun z=>a+Complex.log (E z/E q)
  have hJc : ContinuousOn J W := continuousOn_const.add hlog
  have hEne (z : ℂ) (hz : z∈W) : E z≠0 := by
    intro he
    have hh := hslit z hz
    rw [he,zero_div] at hh
    exact Complex.zero_notMem_slitPlane hh
  have ha : Complex.exp a=E q := by
    dsimp [a]
    rw [Complex.exp_sub,hEq w (hUL hwU),Complex.exp_log (div_ne_zero (hEne w (hUW hwU)) hEq0)]
    field_simp [hEne w (hUW hwU),hEq0]
  have hJe (z : ℂ) (hz : z∈W) : Complex.exp (J z)=E z := by
    dsimp [J]
    rw [Complex.exp_add,ha,Complex.exp_log (div_ne_zero (hEne z hz) hEq0)]
    field_simp
  haveI : PreconnectedSpace U := Subtype.preconnectedSpace
    (s:=U) ((convex_ball (0:ℂ) 1).inter (convex_ball q δ)).isPreconnected
  have hmatch : (fun z : U=>J z)=(fun z : U=>L z) :=
    Complex.isCoveringMap_exp.eq_of_comp_eq (hJc.mono hUW).domRestrict (hL.mono hUL).domRestrict
      (funext fun z=>Subtype.ext ((hJe z (hUW z.2)).trans (hEq z (hUL z.2)).symm))
      ⟨w,hwU⟩ (by dsimp [J,a];ring)
  exact ⟨δ,hδ,hδr,J,hJc,fun z hz=>congrFun hmatch ⟨z,hz⟩,hJe⟩

end IGBlueprint.Lib.N24_3
