import IGBlueprint.Lib.N22_1RelativeEndpoint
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
theorem relative_force_from_gapData {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
    ∀ᵐ x∂P,x∈S→τ x=H→noCollisionTime (fun t=>(R x).X (s+t)) H ∧
      ∀ t∈Icc (0:ℝ) (H:ℝ),(R x).V (s+t)-(R x).V s=∫ u in (0:ℝ)..t,Real.cot ((R x).X (s+u)/2) := by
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
  have hOcc := relative_gap_zero_occupation (T:=H) hp hu R s hval₀ hData
  have hInv := relative_gap_sqrt_inv_integrable hp hu R s hS hτm hτH hval₀ hfreeze hX hData
  let L (u : ℝ) (x : Ω) := centerValue (R x) p (s+u)
  have hEnd (q r : ℚ) (ζ : Bool) :
      ∀ᵐ x∂P,x∈S→τ x=H→
      let u := clipTime H q
      let v := clipTime H r
      u≤v→
      (∀ w∈Icc (u:ℝ) (v:ℝ),1-Real.cos ((R x).X (s+w))≤1 ∧
        Real.sin ((R x).X (s+w))=(if ζ then (1:ℝ) else -1)*|Real.sin ((R x).X (s+w))|)→
      Real.arccos (Real.cos ((R x).X (s+v)))-Real.arccos (Real.cos ((R x).X (s+u)))+
        (if ζ then (1:ℝ) else -1)/cc p*(L v x-L u x)=
        (if ζ then (1:ℝ) else -1)*((cc p+uu p)/cc p*(∫ w in (u:ℝ)..v,Real.cot ((R x).X (s+w)/2))+p.b/cc p*((v:ℝ)-u)) := by
    let u := clipTime H q
    let v := clipTime H r
    by_cases huv : u≤v
    · have hz : (if ζ then (1:ℝ) else -1)^2=1 := by cases ζ <;> norm_num
      have h := relative_endpoint_equation_offset hp hu R s hS hτm hτH hval₀ hfreeze hX
        (fun x hx u _=>hRange x hx u) (L:=L) (fun _=>0)
        (fun t x hx=>by simpa [L] using (hval t x hx).1) hData hz huv (show v≤H from min_le_right _ _)
      filter_upwards [h] with x hx hSx hτx
      dsimp only
      intro _
      exact hx hSx hτx
    · exact ae_of_all _ fun _ _ _ h=>absurd h huv
  have hEndAll := ae_all_iff.2 fun q=>ae_all_iff.2 fun r=>ae_all_iff.2 fun ζ=>hEnd q r ζ
  filter_upwards [hOcc,hInv,hEndAll] with x hocc hinv hEndx hx ht
  have hnc : noCollisionTime (fun t=>(R x).X (s+t)) H := by
    have hin : ∀ᵐ u∂volume.restrict (Icc 0 (H:ℝ)),(R x).X (s+u)∈Ioo 0 (2*π) :=
      (hocc hx ht).mono fun u hu=>cos_ne_one_interior (hRange x hx u) hu
    have hi := hinv hx ht
    have huI : uIoc 0 (H:ℝ)=Ioc 0 (H:ℝ) := uIoc_of_le H.2
    have hin' : ∀ᵐ u∂volume.restrict (uIoc 0 (H:ℝ)),(R x).X (s+u)∈Ioo 0 (2*π) := by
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
  refine ⟨hnc,relative_force_integral_of_endpoint hp s (hX x hx) ?_ (hRange x hx) hnc ?_ (L:=fun u=>L u x) (fun _ _=>by simp [L]) ?_⟩
  · exact ((hCont x hx).1.1.add (hCont x hx).2).comp (continuous_const.add continuous_id)
  · intro u hu hXint
    have hcap : s+u<(R x).exitTime V := by linarith [(hStop x hx).2.2,hu.2]
    simpa only [add_comm s u,Function.comp_def,mul_one,id_eq] using
      (hasDerivAt_force_before_exit (hStop x hx).1 (hStop x hx).2.1 hcap (by simpa [fullTurn] using hXint)).comp u
        ((hasDerivAt_id u).const_add s)
  · intro q r ζ hζ u v huv hbranch
    rcases hζ with rfl|rfl
    · exact hEndx q r true hx ht huv hbranch
    · exact hEndx q r false hx ht huv hbranch

end IGBlueprint.Lib.N22_1
