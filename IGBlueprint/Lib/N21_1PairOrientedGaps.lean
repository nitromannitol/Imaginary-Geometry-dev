import IGBlueprint.Lib.N21_1PairGroup
import IGBlueprint.Lib.N21_3

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Orient the angular cut so the selected contact group is at zero. -/
def orientGap (reflect : Bool) (x : ℝ) : ℝ := if reflect then 2*π-x else x

theorem orientGap_injective (reflect : Bool) : Function.Injective (orientGap reflect) := by
  intro x y h
  cases reflect <;> simp [orientGap] at h <;> linarith

theorem continuous_orientGap (reflect : Bool) : Continuous (orientGap reflect) := by
  cases reflect
  · exact continuous_id
  · exact continuous_const.sub continuous_id

theorem noCollisionTime_orient {X : Angle} {T : ℝ≥0} (h : noCollisionTime X T) (reflect : Bool) :
    noCollisionTime (fun t => orientGap reflect (X t)) T := by
  cases reflect
  · exact h
  · exact N21_3.noCollisionTime_reflect h

/-- The frozen radial SDE as a family of angular gap equations in either
orientation. The common driving term and common weighted cotangent term
are retained explicitly. -/
theorem radial_oriented_gap_equation {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) (reflect : Bool) (i : a.Idx) {t : ℝ≥0}
    (ht : (t:ℝ≥0∞) ≤ R.life) :
    let X (i : a.Idx) (u : ℝ≥0) := orientGap reflect (R.gap a i u)
    let N := if reflect then Real.sqrt q*B t+q*μ*t else -Real.sqrt q*B t-q*μ*t
    X i t = orientGap reflect (a.gap i)+N+cotInt (X i) t+
      ∑ j : a.Idx, (a.ρ j/2)*cotInt (X j) t := by
  have hV := ((hs.2 t ht).2.2.1 i).2
  have hW := (hs.2 t ht).2.2.2
  have hhalf : (∑ j : a.Idx, (a.ρ j/2)*cotInt (R.gap a j) t) =
      (∑ j : a.Idx, a.ρ j*cotInt (R.gap a j) t)/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _; ring
  cases reflect
  · change R.gap a i t = a.gap i + (-Real.sqrt q*B t-q*μ*t)+cotInt (R.gap a i) t+
      ∑ j : a.Idx, (a.ρ j/2)*cotInt (R.gap a j) t
    change R.V i.val t+a.offset i-R.W t = (a.v i+a.offset i-a.w)+(-Real.sqrt q*B t-q*μ*t)+cotInt (R.gap a i) t+
      ∑ j : a.Idx, (a.ρ j/2)*cotInt (R.gap a j) t
    rw [hV,hW,hhalf]; ring
  · have hc (j : a.Idx) : cotInt (fun u => 2*π-R.gap a j u) t = -cotInt (R.gap a j) t := by
      unfold cotInt
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro u _
      exact cot_half_turn_sub _
    change 2*π-R.gap a i t = 2*π-a.gap i+(Real.sqrt q*B t+q*μ*t)+
      cotInt (fun u => 2*π-R.gap a i u) t+∑ j : a.Idx, (a.ρ j/2)*cotInt (fun u => 2*π-R.gap a j u) t
    simp only [hc,mul_neg,Finset.sum_neg_distrib,hhalf]
    change 2*π-(R.V i.val t+a.offset i-R.W t) = 2*π-(a.v i+a.offset i-a.w)+(Real.sqrt q*B t+q*μ*t)+
      -cotInt (R.gap a i) t+ -((∑ j : a.Idx, a.ρ j*cotInt (R.gap a j) t)/2)
    rw [hV,hW]; ring

end IGBlueprint.Lib.N21_1Pair
