import IGBlueprint.Lib.N21_3ForceActual
import IGBlueprint.Lib.N21_1PairGapShift
import IGBlueprint.Lib.N20_0Angular

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib OneRad

theorem force_center_to_gap {p : Seed} (hp : p.good) {e : PlaneRay} {L : ℝ→ℝ} {t : ℝ≥0}
    (hL : L t-L 0=centerValue e p t-centerValue e p 0)
    (hV : e.V t-e.V 0=∫ u in (0:ℝ)..t,Real.cot (e.X u/2)) :
    e.X t=e.X 0-Real.sqrt p.q*(L t-L 0)-p.q*p.μ*t+(p.ρ+2)/2*cotInt (fun u=>e.X u) t ∧
    e.U t-e.U 0=Real.sqrt p.q*(L t-L 0)+p.q*p.μ*t-p.ρ/2*cotInt (fun u=>e.X u) t := by
  have hcot : cotInt (fun u=>e.X u) t=∫ u in (0:ℝ)..t,Real.cot (e.X u/2) := by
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
  have hC : Real.sqrt p.q*(L t-L 0)=e.U t-e.U 0+p.ρ/2*(e.V t-e.V 0)+Real.sqrt p.q*p.b*t := by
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
  rw [hv t,hv 0] at hV
  constructor <;> nlinarith only [hV,hC]

/-- The actual gap satisfies the unrestricted integrated radial equation.
The lift chosen for the center is common to all deterministic horizons. -/
theorem exists_actual_goodGap {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) :
    ∃ L : ℝ → PlanePair p → ℝ,(∀ u,Measurable (L u)) ∧
      (∀ x,Continuous fun u=>L u x) ∧
      IsFilteredBrownianReal (recFiltNN J p.ρ) (fun t x=>L t x-L 0 x) J ∧
      ∀ᵐ x∂J, x.1.admissible ∧
        (∀ u≥0,L u x-L 0 x=centerValue x.1 p u-centerValue x.1 p 0) ∧
        GoodGap p.q p.ρ p.μ (x.1.X 0) (fun t=>L t x-L 0 x) (fun t=>x.1.X t) ∧
        ∀ t : ℝ≥0, x.1.U t-x.1.U 0=Real.sqrt p.q*(L t x-L 0 x)+p.q*p.μ*t-
          p.ρ/2*cotInt (fun u=>x.1.X u) t := by
  obtain ⟨L,hm,hc,hB,hL⟩ := exists_actual_force_equation hp hu hJ 0
  have hAll (n : ℕ) : ∀ᵐ x∂J, x.1.admissible ∧
      noCollisionTime (fun t=>x.1.X t) n ∧
      ∀ t∈Icc (0:ℝ) (n:ℝ), x.1.V t-x.1.V 0=∫ u in (0:ℝ)..t,Real.cot (x.1.X u/2) := by
    obtain ⟨L',_,_,_,hL'⟩ := exists_actual_force_equation hp hu hJ (n:ℝ≥0)
    filter_upwards [hL'] with x hx
    exact ⟨hx.1,hx.2.2.1,hx.2.2.2⟩
  refine ⟨L,hm,hc,hB,?_⟩
  filter_upwards [hL,ae_all_iff.2 hAll] with x hx hall
  have hnc (t : ℝ≥0) : noCollisionTime (fun u=>x.1.X u) t := by
    obtain ⟨n,hn⟩ := exists_nat_ge t
    have hN := (hall n).2.1
    have hsub : Icc (0:ℝ) (t:ℝ)⊆Icc 0 (n:ℝ) := Icc_subset_Icc_right (by exact_mod_cast hn)
    have hsub' : uIcc (0:ℝ) (t:ℝ)⊆uIcc 0 (n:ℝ) := by
      have h1 : uIcc (0:ℝ) (t:ℝ)=Icc 0 (t:ℝ) := uIcc_of_le t.2
      rw [h1,uIcc_of_le (Nat.cast_nonneg n)]
      exact hsub
    exact ⟨ae_restrict_of_ae_restrict_of_subset hsub hN.1,hN.2.1.mono_set hsub',hN.2.2.mono_set hsub'⟩
  have hV (t : ℝ≥0) : x.1.V t-x.1.V 0=∫ u in (0:ℝ)..t,Real.cot (x.1.X u/2) := by
    obtain ⟨n,hn⟩ := exists_nat_ge t
    exact (hall n).2.2 t ⟨t.2,by exact_mod_cast hn⟩
  have hEq (t : ℝ≥0) := force_center_to_gap (L:=fun u=>L u x) hp (hx.2.1 t t.2) (hV t)
  exact ⟨hx.1,hx.2.1,⟨(continuous_X_of_admissible hx.1).comp NNReal.continuous_coe,
    fun t=>by simpa [fullTurn] using ((hx.1.2 t).1.2.2.2 t le_rfl).1,
    hnc,fun t=>(hEq t).1⟩,fun t=>(hEq t).2⟩

end IGBlueprint.Lib.N21_3
