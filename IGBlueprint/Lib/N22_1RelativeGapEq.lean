import IGBlueprint.Lib.N21_3GoodGap
import IGBlueprint.Lib.N21_1PairGapShift
import IGBlueprint.Lib.N20_0Angular

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib OneRad N21_3

theorem relative_force_center_to_gap {p : Seed} (hp : p.good) {e : PlaneRay} {L : ℝ→ℝ} (base : ℝ) {t : ℝ≥0}
    (hL : L t-L 0=centerValue e p (base+t)-centerValue e p base)
    (hV : e.V (base+t)-e.V base=∫ u in (0:ℝ)..t,Real.cot (e.X (base+u)/2)) :
    e.X (base+t)=e.X base-Real.sqrt p.q*(L t-L 0)-p.q*p.μ*t+(p.ρ+2)/2*cotInt (fun u=>e.X (base+u)) t ∧
    e.U (base+t)-e.U base=Real.sqrt p.q*(L t-L 0)+p.q*p.μ*t-p.ρ/2*cotInt (fun u=>e.X (base+u)) t := by
  have hcot : cotInt (fun u=>e.X (base+u)) t=∫ u in (0:ℝ)..t,Real.cot (e.X (base+u)/2) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have he : uIcc (0:ℝ) (t:ℝ)=Icc 0 (t:ℝ) := uIcc_of_le t.2
    rw [he] at hu
    simp [Real.coe_toNNReal _ hu.1]
  rw [← hcot] at hV
  have hq := Real.sqrt_pos.2 hp.1
  have hs := Real.sq_sqrt hp.1.le
  simp only [centerValue_explicit] at hL
  unfold cc uu at hL
  have hC : Real.sqrt p.q*(L t-L 0)=e.U (base+t)-e.U base+p.ρ/2*(e.V (base+t)-e.V base)+Real.sqrt p.q*p.b*t := by
    field_simp [hq.ne'] at hL ⊢
    nlinarith only [hL]
  have hb : p.q*p.μ= - Real.sqrt p.q*p.b := by
    unfold Seed.μ
    field_simp [hq.ne']
    rw [hs]
    ring
  rw [hb]
  have hv (u : ℝ) : e.V u=e.U u+e.X u := rfl
  rw [hV] at hC
  rw [hv (base+t),hv base] at hV
  constructor <;> nlinarith only [hV,hC]

end IGBlueprint.Lib.N22_1
