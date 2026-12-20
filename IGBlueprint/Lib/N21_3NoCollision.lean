import IGBlueprint.Lib.N21_3GapInv
import IGBlueprint.Lib.N21_3CoherentContinuity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

theorem cos_ne_one_interior {θ : ℝ} (hθ : θ∈Icc 0 (2*π)) (hne : Real.cos θ≠1) : θ∈Ioo 0 (2*π) := by
  refine ⟨lt_of_le_of_ne hθ.1 (fun h=>hne (by rw [←h,Real.cos_zero])),lt_of_le_of_ne hθ.2 (fun h=>hne (by rw [h,Real.cos_two_pi]))⟩

theorem reciprocal_angle_le_sqrtGap {θ : ℝ} (hθ : θ∈Ioo 0 (2*π)) :
    θ⁻¹≤(Real.sqrt (1-Real.cos θ))⁻¹ ∧ (2*π-θ)⁻¹≤(Real.sqrt (1-Real.cos θ))⁻¹ := by
  have hhalf : θ/2∈Ioo 0 π := ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  have hs : 0<Real.sin (θ/2) := Real.sin_pos_of_pos_of_lt_pi hhalf.1 hhalf.2
  have he : 1-Real.cos θ=2*Real.sin (θ/2)^2 := by
    nth_rw 1 [show θ=2*(θ/2) from by ring]
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  have hpos : 0<1-Real.cos θ := by rw [he];positivity
  have hsin₁ := Real.sin_le (by linarith [hθ.1] : 0≤θ/2)
  have hsin₂ := Real.sin_le (by linarith [hθ.2] : 0≤π-θ/2)
  rw [Real.sin_pi_sub] at hsin₂
  have hsq := Real.sq_sqrt hpos.le
  have h1 : Real.sqrt (1-Real.cos θ)≤θ := by
    apply le_of_sq_le_sq _ hθ.1.le
    rw [hsq,he]
    nlinarith [mul_nonneg hs.le (sub_nonneg.2 hsin₁),mul_nonneg (by linarith [hθ.1] : 0≤θ/2) (sub_nonneg.2 hsin₁)]
  have h2 : Real.sqrt (1-Real.cos θ)≤2*π-θ := by
    apply le_of_sq_le_sq _ (sub_nonneg.2 hθ.2.le)
    rw [hsq,he]
    nlinarith [mul_nonneg hs.le (sub_nonneg.2 hsin₂),mul_nonneg (by linarith [hθ.2] : 0≤π-θ/2) (sub_nonneg.2 hsin₂)]
  exact ⟨(inv_le_inv₀ hθ.1 (Real.sqrt_pos.2 hpos)).2 h1,(inv_le_inv₀ (sub_pos.2 hθ.2) (Real.sqrt_pos.2 hpos)).2 h2⟩

/-- The actual path has locally integrable reciprocal forces, including at
collisions, on every surviving localization. -/
theorem ae_noCollision_of_gapData {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} [IsProbabilityMeasure J] {S : Set (PlanePair p)} (hS : MeasurableSet S)
    {τ : PlanePair p → ℝ≥0} (hτm : Measurable τ) {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    {L : ℝ → PlanePair p → ℝ} (hSa : ∀ x∈S,x.1.admissible)
    {M : Fin 2 → ℝ≥0 → PlanePair p → ℝ} {K : ℝ}
    (hData : ItoData J (recFiltNN J p.ρ) (fun t x i=>gapTransform p i (slopeProcess S τ L t x)) M
      (fun i u x=>if chartActive S τ u x then gapDriftVec p x.1 u i else 0)
      (fun i j u x=>if chartActive S τ u x then gapNoiseVec p x.1 u i*gapNoiseVec p x.1 u j else 0) K) :
    ∀ᵐ x∂J,x∈S→τ x=T→noCollisionTime (fun t=>x.1.X t) T := by
  filter_upwards [ae_gap_zero_occupation (T:=T) hp hu hData,ae_gap_sqrt_inv_integrable hp hu hS hτm hτT hSa hData] with x hO hI hx ht
  have he := hSa x hx
  have hxc := continuous_X_of_admissible he
  have hin : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),x.1.X u∈Ioo 0 (2*π) := by
    filter_upwards [hO hx ht] with u hu
    exact cos_ne_one_interior (by simpa [fullTurn] using ((he.2 u).1.2.2.2 u le_rfl).1) hu
  have hi := hI hx ht
  have huI : uIoc 0 (T:ℝ)=Ioc 0 (T:ℝ) := uIoc_of_le T.2
  have hin' : ∀ᵐ u ∂volume.restrict (uIoc 0 (T:ℝ)),x.1.X u∈Ioo 0 (2*π) := by rwa [huI,restrict_Ioc_eq_restrict_Icc]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hin,ae_restrict_mem measurableSet_Icc] with u hu hu'
    simpa [Real.coe_toNNReal _ hu'.1] using hu
  · have hh := hi.mono_fun hxc.measurable.inv.aestronglyMeasurable (hin'.mono fun u hu=>by
        change ‖(x.1.X u)⁻¹‖≤‖(Real.sqrt (1-Real.cos (x.1.X u)))⁻¹‖
        rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 hu.1.le),Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact (reciprocal_angle_le_sqrtGap hu).1)
    refine hh.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [huI] at hu
    simp [Real.coe_toNNReal _ hu.1.le]
  · have hh := hi.mono_fun ((measurable_const.sub hxc.measurable).inv.aestronglyMeasurable) (hin'.mono fun u hu=>by
        change ‖(2*π-x.1.X u)⁻¹‖≤‖(Real.sqrt (1-Real.cos (x.1.X u)))⁻¹‖
        rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (sub_nonneg.2 hu.2.le)),Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact (reciprocal_angle_le_sqrtGap hu).2)
    refine hh.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [huI] at hu
    simp [Real.coe_toNNReal _ hu.1.le]

end IGBlueprint.Lib.N21_3
