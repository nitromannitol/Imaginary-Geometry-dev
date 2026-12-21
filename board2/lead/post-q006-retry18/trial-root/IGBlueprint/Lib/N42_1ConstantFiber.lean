import IGBlueprint.Lib.N42_1PriorFiber
import IGBlueprint.Lib.N42_1RefinedDomain
import IGBlueprint.Lib.N42_1StepGeometry
import IGBlueprint.Lib.N42_1EventExact

/-! No new random observation is made when the state is already ended
or the current instruction is a deterministic real connector. The old
conditional field kernel therefore retains its full Gaussian law. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ConstantFiber
open N21_2 N2_2Integrand N42_1RecordUpdate N42_1OutwardCode N42_1RecordAgreement
open N42_1StepGeometry N42_1ExecuteExact N42_1RefinedDomain N42_1LiveChart
open N42_1EventRead N42_1EventExact N42_1FreshJoin N42_1RecordOperations

/-- The conditional field kernel at a constant record is exactly the
original probability law of that fiber. -/
theorem condDistrib_const_id {R : Type} [MeasurableSpace R]
    {P : Measure HField} [IsProbabilityMeasure P] (r : R) :
    ∀ᵐ g∂P,condDistrib id (fun _ : HField=>r) P r=P := by
  let K : Kernel R HField := Kernel.const R P
  have hK : Given P (fun _ : HField=>r) id K := by
    refine ⟨measurable_const.aemeasurable,measurable_id.aemeasurable,K.measurable.aemeasurable,
      ae_of_all _ fun _=>inferInstance,?_⟩
    intro A B hA hB
    by_cases hr : r∈A <;> simp [K,hr,lintegral_const]
  have he := given_kernel_unique (given_condDistrib (P:=P) (H:=fun _ : HField=>r) (F:=id)
    measurable_const.aemeasurable measurable_id.aemeasurable) hK
  simpa only [K,Kernel.const_apply] using he

/-- For a Gaussian field probability the canonical mean of a constant
observation is precisely the prior mean. -/
theorem constant_mean {R : Type} [MeasurableSpace R]
    {P : Measure HField} [IsProbabilityMeasure P] (M : HField) (r : R)
    (h : ∀ φ : HTest,∃ v : ℝ≥0,P.map (fun y=>y φ)=gaussianReal (M φ) v) :
    ∀ᵐ g∂P,kernelMean hWin (condDistrib id (fun _ : HField=>r) P) r=M := by
  filter_upwards [condDistrib_const_id (P:=P) r] with g hg
  apply N25_2.fld_ext
  intro φ
  let K := condDistrib id (fun _ : HField=>r) P
  have hAll (ψ : HTest) : ∃ v : ℝ≥0,(K r).map (fun y=>y ψ)=gaussianReal (M ψ) v := by rw [hg];exact h ψ
  obtain ⟨v,hφ⟩ := hAll φ
  obtain ⟨c,hc⟩ := exists_comb_tendsto_all φ
  exact kernelMean_test (fun j=>by obtain ⟨v,hj⟩:=hAll (comb hWin j);exact ⟨_,v,hj⟩)
    φ hφ c hc (fun n=>by obtain ⟨v,hn⟩:=hAll (comb hWin (c n)-φ);exact ⟨_,v,hn⟩)

/-- The connector code's physical complement is unchanged. Its full
or finite local piece consists entirely of real points (and possibly
infinity), so the old profile excludes all new interior points. -/
theorem walk_domain {k : ℝ} {c : Outward} {r : RecordCode} {i : BoundaryTurn}
    (hr : Matches r c) (hC : LiveChart c.state.toCursor) (hProfile : N42_1RayProfile.Profile c.state.toCursor)
    (hl : ∀ e∈c.log,continuousEvent e) :
    (N4_5K.offTr (update k (r,walkEvent k i r)).2.2.2.1 : Set ℂ)=H\c.state.past.finiteTrace := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  let τ := i.walk c.log s
  let t := min τ L
  let y := s.sign*t.toReal
  let e := walkEvent k i r
  have hE : e=encodeEvent ⟨i.θ,none,some s,t,decide (L≤τ),decide (τ≤L)⟩ :=
    walkEvent_eq (p:=(r,c.state.h)) hr hl
  have hDur : duration (r,e)=t := by rw [hE];rfl
  have hKind : e.2.1.1=false := by rw [hE];rfl
  have hS : side e=s := by rw [hE];cases s <;> rfl
  have hY : distance (r,e)=y := by simp only [distance,hS,hDur,y]
  have hRead := walkReads (k:=k) (i:=i) hC
  let q := piece (r,e)
  have hQ : q.trace⊆closure half ∧ c.state.past.finish=(q.map c.state.chart).start ∧ Disjoint q.trace half := by
    by_cases he : t=⊤
    · have hq : q=alongRay s := by simp only [q,piece,hKind,if_false,hDur,if_pos he,hS]
      rw [hq]
      refine ⟨(hRead.1 he).1,(hRead.1 he).2,Set.disjoint_left.2 ?_⟩
      intro z hz hzh
      rcases N42_1RayRecords.ray_trace_cases s hz with h|h|⟨x,hx,h⟩
      · exact N15_6P.realPt_not_half 0 (h ▸ hzh)
      · rw [h] at hzh
        obtain ⟨x,hx,he⟩ := hzh
        exact OnePoint.coe_ne_infty _ he
      · exact N15_6P.realPt_not_half x (h ▸ hzh)
    · have hq : q=linePiece 0 y := by
        simp only [q,piece,hKind,if_false,hDur,if_neg he,hY]
        exact linePiece_eq y
      rw [hq]
      refine ⟨(hRead.2 he).1,(hRead.2 he).2,Set.disjoint_left.2 ?_⟩
      intro z hz hzh
      rw [N42_1RawRecords.line_trace] at hz
      obtain ⟨x,_,rfl⟩ := hz
      exact N15_6P.realPt_not_half x hzh
  have hNew : (update k (r,e)).2.2.2.1.trace=c.state.past.trace∪c.state.chart '' q.trace := by
    rw [show (update k (r,e)).2.2.2.1=(update 0 (r,e)).2.2.2.1 from rfl,
      joined_eq hr hC.continuous (rfl : piece (r,e)=q) hQ.1 hQ.2.1,
      N42_1JoinGeometry.trace_join hQ.2.1,N19_2.trace_map_eq hQ.1 hC.continuous]
  exact unchanged_domain hC hProfile hQ.1 hQ.2.2 hNew

end IGBlueprint.Lib.N42_1ConstantFiber

#print axioms IGBlueprint.Lib.N42_1ConstantFiber.condDistrib_const_id
#print axioms IGBlueprint.Lib.N42_1ConstantFiber.constant_mean
#print axioms IGBlueprint.Lib.N42_1ConstantFiber.walk_domain
