import IGBlueprint.Lib.N24_4RecordEvents
import IGBlueprint.Lib.N24_4AngleRead
import IGBlueprint.Lib.N28_3RayKernel

/-! These record coordinates suffice to reconstruct the law of the ray. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N21_3 N28_3

variable {p : Seed}

theorem record_eval (J : Measure (PlanePair p)) (t : ℝ) :
    Measurable[⨆ n, recordSteps J n] fun x : PlanePair p =>
      (cis (x.1.U t),x.1.X t,x.1.η t) := by
  obtain ⟨n,hn⟩ := exists_nat_ge t
  refine Measurable.mono ?_ (le_iSup (fun n => recordSteps J n) n) le_rfl
  refine measurable_readSigma J (F := fun x => x.1.record p.ρ n)
    (g := fun r : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => r.2.1 t) ?_ ?_ (fun x => ?_)
  · exact (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  · exact ((N21_2.continuous_cis.measurable.comp (N24_5.measurable_rayU t)).prodMk
      ((N24_5.measurable_rayX t).prodMk (N24_5.measurable_rayη t))).comp measurable_fst
  · simp [PlaneRay.record,PlaneRay.past,min_eq_left hn]

theorem record_code {J : Measure (PlanePair p)}
    (hgood : ∀ᵐ x ∂J, x.1 ∈ N24_5.Good)
    (h0 : ∀ᵐ x ∂J, x.1.U 0 = fracTurn (x.1.U 0)) :
    Measurable[⨆ n, recordSteps J n] (fun x : PlanePair p => encodeRay x.1) := by
  classical
  let G := ⨆ n, recordSteps J n
  let S : Set (PlanePair p) := Prod.fst ⁻¹' N24_5.Good
  have hs : MeasurableSet[G] S := full_at_zero J
    (N24_5.measurableSet_good.preimage measurable_fst) hgood
  have hu : Measurable[G] (fun x : PlanePair p => x.1.U 0) := by
    intro B hB
    refine event_by_version J (((N24_5.measurable_rayU 0).comp measurable_fst) hB)
      ((Complex.measurable_arg.comp (record_eval J 0).fst) hB) ?_
    filter_upwards [h0] with x hx
    exact iff_of_eq (congrArg (fun t => t ∈ B) hx)
  letI : MeasurableSpace (PlanePair p) := G
  have hU : Measurable (fun x : PlanePair p => (encodeRay x.1).1) := by
    apply driver_read
    · have e : (fun x : PlanePair p => (encodeRay x.1).1 0) =
          S.piecewise (fun x => x.1.U 0) (fun _ => 0) := by
        funext x
        by_cases h : x.1 ∈ N24_5.Good <;> simp [S,encodeRay,h,Set.piecewise]
      rw [e]
      exact Measurable.piecewise hs hu measurable_const
    · intro t
      have e : (fun x : PlanePair p => cis ((encodeRay x.1).1 t)) =
          S.piecewise (fun x => cis (x.1.U t)) (fun _ => cis 0) := by
        funext x
        by_cases h : x.1 ∈ N24_5.Good <;> simp [S,encodeRay,h,Set.piecewise]
      rw [e]
      exact Measurable.piecewise hs (record_eval J t).fst measurable_const
  refine hU.prodMk ((ContinuousMap.measurable_iff_eval.2 ?_).prodMk
    (ContinuousMap.measurable_iff_eval.2 ?_))
  · intro t
    have e : (fun x : PlanePair p => (encodeRay x.1).2.1 t) =
        S.piecewise (fun x => x.1.X t) (fun _ => 0) := by
      funext x
      by_cases h : x.1 ∈ N24_5.Good <;> simp [S,encodeRay,h,Set.piecewise]
    change Measurable (fun x : PlanePair p => (encodeRay x.1).2.1 t)
    rw [e]
    exact Measurable.piecewise hs (record_eval J t).snd.fst measurable_const
  · intro t
    have e : (fun x : PlanePair p => (encodeRay x.1).2.2 t) =
        S.piecewise (fun x => x.1.η t) (fun _ => 0) := by
      funext x
      by_cases h : x.1 ∈ N24_5.Good <;> simp [S,encodeRay,h,Set.piecewise]
    change Measurable (fun x : PlanePair p => (encodeRay x.1).2.2 t)
    rw [e]
    exact Measurable.piecewise hs (record_eval J t).snd.snd measurable_const

end IGBlueprint.Lib.N24_4
