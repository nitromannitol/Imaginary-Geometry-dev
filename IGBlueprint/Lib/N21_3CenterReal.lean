import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N21_3ModePath
import IGBlueprint.Lib.N21_3LiftBrownian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

theorem centerValue_explicit (p : Seed) (e : PlaneRay) (u : ℝ) :
    centerValue e p u = p.C+cc p*e.U u+uu p*e.V u+p.b*u-π*p.σ := by
  rw [centerValue,lifted_harmonic_zero]
  unfold cc uu
  ring

theorem continuous_centerValue {p : Seed} {e : PlaneRay} (he : e.admissible) : Continuous (centerValue e p) := by
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u=>
    ((he.2 (u+1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hV : Continuous e.V := hU.add (continuous_X_of_admissible he)
  rw [show centerValue e p=(fun u=>p.C+cc p*e.U u+uu p*e.V u+p.b*u-π*p.σ) from funext (centerValue_explicit p e)]
  fun_prop

/-- The real Brownian lift and the true physical center have identical
increments at every nonnegative time. -/
theorem ae_center_real_increments {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {L : ℝ → PlanePair p → ℝ} (hLc : ∀ x,Continuous fun u=>L u x)
    (hLe : ∀ u,0≤u→∀ᵐ x∂J,(L u x:AddCircle p.r)=centerValue x.1 p u) :
    ∀ᵐ x∂J,∀ u≥0,L u x-L 0 x=centerValue x.1 p u-centerValue x.1 p 0 := by
  have hr := N21_2.seed_r_pos hp
  have hq := ae_all_iff.2 (fun q : ℚ=>hLe (max 0 (q:ℝ)) (le_max_left _ _))
  filter_upwards [hJ.2.2.1,hq] with x he hq
  let f (u : ℝ) := (L u x-centerValue x.1 p u)/p.r
  have hc : Continuous f := ((hLc x).sub (continuous_centerValue he)).div_const _
  have hrat (q : ℚ) (hq0 : 0≤(q:ℝ)) : ∃ n : ℤ,f q=n := by
    have h := hq q
    rw [max_eq_right hq0] at h
    have hz : ((L q x-centerValue x.1 p q:ℝ):AddCircle p.r)=0 := by
      rw [AddCircle.coe_sub,h,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff p.r).1 hz
    refine ⟨n,?_⟩
    unfold f
    rw [← hn,zsmul_eq_mul,mul_div_cancel_right₀ _ hr.ne']
  have hint (u : ℝ) (hu : 0≤u) : f u∈range ((↑) : ℤ→ℝ) := by
    obtain ⟨q,_,hqu,hql⟩ := Real.exists_seq_rat_strictAnti_tendsto u
    have hlim := hc.continuousAt.tendsto.comp hql
    apply Real.isClosed_range_intCast.mem_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    obtain ⟨k,hk⟩ := hrat (q n) (hu.trans (hqu n).le)
    exact ⟨k,hk.symm⟩
  let z (u : ℝ) := ⌊f u⌋
  have hz (u : ℝ) (hu : u∈Ici 0) : (z u:ℝ)=f u := by
    obtain ⟨j,hj⟩ := hint u hu
    simp [z,←hj]
  have hzc : ContinuousOn z (Ici 0) := Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.2 (hc.continuousOn.congr hz)
  intro u hu
  have hh := isPreconnected_Ici.constant hzc (show u∈Ici 0 from hu) (show (0:ℝ)∈Ici 0 from mem_Ici.2 le_rfl)
  have hff := (hz u hu).symm.trans ((congrArg (fun n : ℤ=>(n:ℝ)) hh).trans (hz 0 (mem_Ici.2 le_rfl)))
  change (L u x-centerValue x.1 p u)/p.r=(L 0 x-centerValue x.1 p 0)/p.r at hff
  have hff' := (div_left_inj' hr.ne').mp hff
  linarith

end IGBlueprint.Lib.N21_3
