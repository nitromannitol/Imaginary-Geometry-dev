import IGBlueprint.Lib.N21_3ForcePatch

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart InteractingSLE

/-- All actual force increments on the fixed horizon, including collisions,
and the real Brownian lift driving the common center. -/
theorem exists_actual_force_equation {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) (T : ℝ≥0) :
    ∃ L : ℝ → PlanePair p → ℝ, (∀ u,Measurable (L u)) ∧
      (∀ x,Continuous fun u=>L u x) ∧
      IsFilteredBrownianReal (recFiltNN J p.ρ) (fun t x=>L t x-L 0 x) J ∧
      ∀ᵐ x∂J, x.1.admissible ∧
        (∀ u≥0,L u x-L 0 x=centerValue x.1 p u-centerValue x.1 p 0) ∧
        noCollisionTime (fun t=>x.1.X t) T ∧
        ∀ t∈Icc (0:ℝ) (T:ℝ),x.1.V t-x.1.V 0=∫ u in (0:ℝ)..t,Real.cot (x.1.X u/2) := by
  haveI := hJ.1
  obtain ⟨L,hLm,hLc,hB,hLe,S,τ,hdata,hex⟩ := exists_slope_exhaust hp hJ T
  have hlocal (n : ℕ) : ∀ᵐ x∂J, x∈S n→τ n x=T→
      (∀ u≥0,L u x-L 0 x=centerValue x.1 p u-centerValue x.1 p 0) →
      noCollisionTime (fun t=>x.1.X t) T ∧
        ∀ t∈Icc (0:ℝ) (T:ℝ),x.1.V t-x.1.V 0=∫ u in (0:ℝ)..t,Real.cot (x.1.X u/2) := by
    obtain ⟨hSm,hSa,hτ,hτT,M,K,hD⟩ := hdata n
    have hS : MeasurableSet (S n) := (recFilt J p.ρ).le 0 _ hSm
    have hτm : Measurable (τ n) := by
      apply measurable_of_Iic
      intro u
      change MeasurableSet {x | τ n x≤u}
      simpa only [WithTop.coe_le_coe] using
        ((recFiltNN J p.ρ).le u _ (hτ.measurableSet_le u))
    obtain ⟨M',K',hD'⟩ := actual_gap_ItoData hp hu hτT hD
    have hN := ae_noCollision_of_gapData hp hu hS hτm hτT hSa hD'
    have hEnd (q r : ℚ) (ζ : ℝ) (hζ : ζ^2=1) :
        ∀ᵐ x∂J,x∈S n→τ n x=T→
          let s := clipTime T q
          let t := clipTime T r
          s≤t →
          (∀ u∈Icc (s:ℝ) (t:ℝ),1-Real.cos (x.1.X u)≤1 ∧ Real.sin (x.1.X u)=ζ*|Real.sin (x.1.X u)|)→
          Real.arccos (Real.cos (x.1.X t))-Real.arccos (Real.cos (x.1.X s))+ζ/cc p*(L t x-L s x)=
            ζ*((cc p+uu p)/cc p*(∫ u in (s:ℝ)..t,Real.cot (x.1.X u/2))+p.b/cc p*((t:ℝ)-s)) := by
      by_cases hst : clipTime T q≤clipTime T r
      · filter_upwards [ae_endpoint_equation hp hu hS hτm hτT hSa hD' hζ hst (min_le_right _ _)] with x hx
        dsimp
        intro hS hτ _
        exact hx hS hτ
      · apply Eventually.of_forall
        intro x
        dsimp
        intro _ _ h
        exact False.elim (hst h)
    have hplus := ae_all_iff.2 fun q : ℚ=>ae_all_iff.2 fun r : ℚ=>hEnd q r 1 (by norm_num)
    have hminus := ae_all_iff.2 fun q : ℚ=>ae_all_iff.2 fun r : ℚ=>hEnd q r (-1) (by norm_num)
    filter_upwards [hN,hplus,hminus] with x hN hplus hminus hx ht hL
    refine ⟨hN hx ht,force_integral_of_endpoint hp (hSa x hx) (hN hx ht) hL ?_⟩
    intro q r ζ hζ
    rcases hζ with rfl|rfl
    · exact hplus q r hx ht
    · exact hminus q r hx ht
  refine ⟨L,hLm,hLc,hB,?_⟩
  filter_upwards [hLe,hex,ae_all_iff.2 hlocal] with x hL hex hlocal
  obtain ⟨n,hn⟩ := hex
  have h := hn n le_rfl
  exact ⟨(hdata n).2.1 x h.1,hL,hlocal n h.1 h.2 hL⟩

end IGBlueprint.Lib.N21_3
