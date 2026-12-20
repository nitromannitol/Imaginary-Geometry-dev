import IGBlueprint.Lib.N21_3GoodGap

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib OneRad N20_0

/-- Identify the genuine reciprocal radial continuation from the exterior
driver and gap equations. -/
theorem inward_solves_of_actual_gap {p : Seed} (hp : p.good) {e : PlaneRay}
    (he : e.normalized) {L : ℝ→ℝ} (hL : Continuous L)
    (hG : GoodGap p.q p.ρ p.μ (e.X 0) (fun t=>L t-L 0) (fun t=>e.X t))
    (hU : ∀ t : ℝ≥0,e.U t-e.U 0=Real.sqrt p.q*(L t-L 0)+p.q*p.μ*t-
      p.ρ/2*cotInt (fun u=>e.X u) t) :
    (e.inward 0).solves p.q (-p.μ) (e.initial p.ρ 0) (fun t=> -(L t-L 0)) := by
  let θ := e.U 0+p.ρ/(p.ρ+2)*e.X 0-2/(p.ρ+2)*(Real.sqrt p.q*L 0)
  let a : PlaneRay := ⟨normalizedPhaseDriver p.q p.ρ p.μ θ L e.X,e.X,e.η⟩
  have h0 : phaseDriver p.q p.ρ p.μ θ L e.X 0=e.U 0 := by
    unfold phaseDriver θ
    ring
  have hU0 : a.U 0=e.U 0 := by
    change normalizedPhaseDriver p.q p.ρ p.μ θ L e.X 0=e.U 0
    rw [normalizedPhaseDriver_zero,h0,← he]
  have hG' : GoodGap p.q p.ρ p.μ (e.X 0)
      (fun t : ℝ≥0=>L (0+t)-L 0) (fun t : ℝ≥0=>e.X (0+t)) := by simpa using hG
  have heq (t : ℝ≥0) : a.U t=e.U t := by
    have hh := phaseDriver_delta (θ:=θ) hp.2 hG' t
    change a.U (0+(t:ℝ))-a.U 0=_ at hh
    simp only [zero_add,hU0] at hh
    linarith only [hh,hU t]
  have hwu : a.w 0=e.w 0 := by simp [PlaneRay.w,hU0]
  have hinit : a.initial p.ρ 0=e.initial p.ρ 0 := by
    simp only [PlaneRay.initial,PlaneRay.v,hwu]
    rfl
  have hin : a.inward 0=e.inward 0 := by
    unfold PlaneRay.inward
    simp only [zero_add,hwu,hU0]
    congr 1
    · exact funext fun u=>by rw [heq u]
    · funext i u
      split_ifs
      · rw [heq u]
      · rfl
  have hh := inward_solves_phaseDriver (θ:=θ) (η:=e.η) hp.2 hL hG'
  change (a.inward 0).solves p.q (-p.μ) (a.initial p.ρ 0) _ at hh
  rw [hin,hinit] at hh
  simpa using hh

end IGBlueprint.Lib.N21_3
