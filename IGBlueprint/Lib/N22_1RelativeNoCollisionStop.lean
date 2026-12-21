import IGBlueprint.Lib.N22_1RelativeGapUntilStop
import IGBlueprint.Lib.N22_1RelativeForcePatch
import IGBlueprint.Lib.N22_1StoppedInterior
import IGBlueprint.Lib.N21_3NoCollision

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 Semimart

/-- The local Itô equation for the actual center and cosine gap gives
integrability of the force through every surviving deterministic
horizon, and the full marked force integral including collisions. -/
theorem relative_gap_no_collision_until_stop {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {p : Seed} (hp : p.good) (hu : uu p≠0)
    {V : Window} (R : Ω→PlaneRay) (s : ℝ) {S : Set Ω} (hS : MeasurableSet S)
    {τ : Ω→ℝ≥0} (hτm : Measurable τ) {H : ℝ≥0} (hτH : ∀ x,τ x≤H)
    (hCont : ∀ x∈S,R x∈N20_0.planeCont)
    (hStop : ∀ x∈S,(R x).stoppedAt V ∧ (R x).admissibleTo ((R x).exitTime V) ∧ s+(τ x:ℝ)≤(R x).exitTime V)
    {Z : ℝ≥0→Ω→Fin 2→ℝ} (hfreeze : ∀ t x,Z t x=Z (min t (τ x)) x)
    (hval : ∀ t : ℝ≥0,∀ x,relativeActive S τ t x→
      Z t x 0=centerValue (R x) p (s+t) ∧ Z t x 1=1-Real.cos ((R x).X (s+t)))
    {M : Fin 2→ℝ≥0→Ω→ℝ} {K : ℝ}
    (hData : ItoData P F Z M
      (fun i u x=>if relativeActive S τ u x then gapDriftVec p (R x) (s+u) i else 0)
      (fun i j u x=>if relativeActive S τ u x then gapNoiseVec p (R x) (s+u) i*gapNoiseVec p (R x) (s+u) j else 0) K) :
    ∀ᵐ x∂P,x∈S→noCollisionTime (fun t=>(R x).X (s+t)) (τ x) := by
  have hval₀ (u : ℝ) (x : Ω) (hx : relativeActive S τ u x) :
      Z u.toNNReal x 1=1-Real.cos ((R x).X (s+u)) := by
    have ht : (u.toNNReal:ℝ)=u := Real.coe_toNNReal _ hx.2.1
    have h := hval u.toNNReal x (by rwa [ht])
    simpa only [ht] using h.2
  have hX (x : Ω) (hx : x∈S) : Continuous (fun u : ℝ=>(R x).X (s+u)) :=
    (hCont x hx).2.comp (continuous_const.add continuous_id)
  have hRange (x : Ω) (hx : x∈S) (u : ℝ) : (R x).X (s+u)∈Icc 0 (2*π) := by
    have hh := hStop x hx
    have hz := congrFun (congrArg PlaneRay.X hh.1.2.2) (s+u)
    change (R x).X (min ((R x).exitTime V) (s+u))=(R x).X (s+u) at hz
    rw [←hz]
    simpa [fullTurn] using (hh.2.1.1.2.2.2 _ (min_le_left _ _)).1
  have hOcc := relative_gap_zero_occupation_until_stop (T:=H) hp hu R s hτH hval₀ hData
  have hInv := relative_gap_sqrt_inv_integrable_until_stop hp hu R s hS hτm hτH hval₀ hfreeze hX hData
  filter_upwards [hOcc,hInv] with x hocc hinv hx
  have hnc : noCollisionTime (fun t=>(R x).X (s+t)) (τ x) := by
    have hin : ∀ᵐ u∂volume.restrict (Icc 0 (τ x:ℝ)),(R x).X (s+u)∈Ioo 0 (2*π) :=
      (hocc hx).mono fun u hu=>cos_ne_one_interior (hRange x hx u) hu
    have hi := hinv hx
    have huI : uIoc 0 (τ x:ℝ)=Ioc 0 (τ x:ℝ) := uIoc_of_le (τ x).2
    have hin' : ∀ᵐ u∂volume.restrict (uIoc 0 (τ x:ℝ)),(R x).X (s+u)∈Ioo 0 (2*π) := by
      rwa [huI,restrict_Ioc_eq_restrict_Icc]
    refine ⟨?_,?_,?_⟩
    · filter_upwards [hin,ae_restrict_mem measurableSet_Icc] with u hu hu'
      simpa [Real.coe_toNNReal _ hu'.1] using hu
    · have hh := hi.mono_fun (hX x hx).measurable.inv.aestronglyMeasurable (hin'.mono fun u hu=>by
          change ‖((R x).X (s+u))⁻¹‖≤‖(Real.sqrt (1-Real.cos ((R x).X (s+u))))⁻¹‖
          rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 hu.1.le),Real.norm_eq_abs,abs_of_nonneg (by positivity)]
          exact (reciprocal_angle_le_sqrtGap hu).1)
      refine hh.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [huI] at hu
      simp [Real.coe_toNNReal _ hu.1.le]
    · have hh := hi.mono_fun ((measurable_const.sub (hX x hx).measurable).inv.aestronglyMeasurable) (hin'.mono fun u hu=>by
          change ‖(2*π-(R x).X (s+u))⁻¹‖≤‖(Real.sqrt (1-Real.cos ((R x).X (s+u))))⁻¹‖
          rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (sub_nonneg.2 hu.2.le)),Real.norm_eq_abs,abs_of_nonneg (by positivity)]
          exact (reciprocal_angle_le_sqrtGap hu).2)
      refine hh.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [huI] at hu
      simp [Real.coe_toNNReal _ hu.1.le]
  exact hnc

end IGBlueprint.Lib.N22_1
