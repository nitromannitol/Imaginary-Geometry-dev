import IGBlueprint.Lib.N27_5GateGraphReader
import IGBlueprint.Lib.N27_5JointGraphs
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_6FieldCompose

/-! The two individual cap readers are evaluations of one common
observed field. The common turn and the gate angle remove exactly
the same integer period as the actual calibrated physical opening. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N27_5GateFieldRead
open N4_6FieldCompose N4_6FieldRead

def localRead {V : Window} (W : Window) (T : ℂ→ℂ) (β : ℂ→ℝ)
    (k θ : ℝ) (h : Fld V) : Fld W :=
  pullAdd W T (fun z=>θ*chi k-chi k*β z) h

/-- The cap reader is measurable on the literal common restricted
field, for a fixed deterministic chart in the conditional fiber. -/
theorem measurable_localRead {V W : Window} {T : ℂ→ℂ} {β : ℂ→ℝ}
    (hT : DifferentiableOn ℂ T (points W)) (hi : InjOn T (points W))
    (hm : MapsTo T (points W) (points V)) (hβ : ContinuousOn β (points W))
    (k θ : ℝ) : Measurable (localRead W T β k θ : Fld V→Fld W) := by
  have hc : ContinuousOn (fun z=>θ*chi k-chi k*β z) (points W) :=
    continuousOn_const.sub (hβ.const_mul _)
  obtain ⟨P,_,hP,_,_⟩ := pullAdd_rule hT hi hm hc
  refine N25_2.measurable_fld_iff.2 fun φ=>?_
  simp only [localRead,hP]
  exact (N25_2.measurable_eval (P φ)).add_const _

/-- Reading the common reference field first in the common corridor,
then in the actual translated launch, agrees with the launch field
of the full boundary graph. Only the retained corridor field is used. -/
theorem reference_read_eq {V W : Window} (hV : V≤hWin)
    {T L : ℂ→ℂ} {β : ℂ→ℝ} (k x θ : ℝ)
    (hT : DifferentiableOn ℂ T (points W)) (hTi : InjOn T (points W))
    (hTm : MapsTo T (points W) (points V)) (hβ : ContinuousOn β (points W))
    (hL : DifferentiableOn ℂ L (points W)) (hLi : InjOn L (points W))
    (hLm : MapsTo L (points W) H) (hEq : EqOn (fun z=>L z+(x:ℂ)) T (points W))
    (h : HField) :
    localRead W T β k θ (restrictField V h)=
      coordField W L β (chi k) (pullAdd hWin (fun z=>z+x) (fun _=>θ*chi k) h) := by
  have hc : ContinuousOn (fun z=>θ*chi k-chi k*β z) (points W) :=
    continuousOn_const.sub (hβ.const_mul _)
  have hβ' : ContinuousOn (fun z=>-chi k*β z) (points W) := hβ.const_mul _
  have hId : MapsTo (fun z : ℂ=>z) (points V) H := hV
  have hShift : MapsTo (fun z : ℂ=>z+(x:ℂ)) H H := by
    intro z hz;change 0<(z+(x:ℂ)).im;simpa using hz
  unfold localRead coordField
  rw [←N4_6.pullAdd_id hV (fun _=>0) (fun _=>rfl) h]
  rw [pullAdd_comp (U:=hWin) (V:=V) (W:=W) (f:=fun z=>z)
    differentiable_id.differentiableOn (fun _ _ _ _ he=>he) hId continuousOn_const
    hT hTi hTm hc]
  rw [pullAdd_comp (U:=hWin) (V:=hWin) (W:=W) (f:=fun z=>z+(x:ℂ))
    (differentiable_id.add_const _).differentiableOn
    (fun _ _ _ _ he=>add_right_cancel he) hShift continuousOn_const
    hL hLi hLm hβ']
  apply pullAdd_congr_on h
  · intro z hz
    exact (hEq hz).symm
  · intro z hz
    simp only [zero_add]
    ring

/-- The physical actual individual read agrees exactly with the
reference cap reader on the common physical field. The same
integer appears in the derivative lift and in the gate angle. -/
theorem actual_read_eq {U V W : Window}
    {F f T : ℂ→ℂ} {a b β : ℂ→ℝ} (k θ : ℝ) (j : ℤ)
    (hF : DifferentiableOn ℂ F (points V)) (hFi : InjOn F (points V))
    (hFm : MapsTo F (points V) (points U)) (ha : ContinuousOn a (points V))
    (hT : DifferentiableOn ℂ T (points W)) (hTi : InjOn T (points W))
    (hTm : MapsTo T (points W) (points V)) (hβ : ContinuousOn β (points W))
    (he : EqOn (F∘T) f (points W))
    (hTurn : ∀ z∈points W,b z=a (T z)+β z+(j:ℝ)*fullTurn) (h : Fld U) :
    localRead W T β k (θ-(j:ℝ)*fullTurn) (coordField V F a (chi k) h)=
      pullAdd W f (fun z=>θ*chi k-chi k*b z) h := by
  unfold localRead coordField
  rw [pullAdd_comp hF hFi hFm (ha.const_mul _)
    hT hTi hTm (continuousOn_const.sub (hβ.const_mul _))]
  apply pullAdd_congr_on h he
  intro z hz
  rw [hTurn z hz]
  ring

/-- Transport the fixed reference graph through the exact field
read and restriction. After freezing a single past, this is the
actual graph of a measurable function of the corridor field. -/
theorem reference_graph_read {k : ℝ} {g : GatePair} {N : Nest}
    {V : Window} (hV : V≤hWin) {B : Launch} {x θ : ℝ} {T : ℂ→ℂ}
    (hT : DifferentiableOn ℂ T (points N.middle.inside))
    (hTi : InjOn T (points N.middle.inside))
    (hTm : MapsTo T (points N.middle.inside) (points V))
    (hβ : ContinuousOn B.arg (points N.middle.inside))
    (hL : DifferentiableOn ℂ (localCoord B.embed) (points N.middle.inside))
    (hLi : InjOn (localCoord B.embed) (points N.middle.inside))
    (hLm : MapsTo (localCoord B.embed) (points N.middle.inside) H)
    (he : EqOn (fun z=>localCoord B.embed z+(x:ℂ)) T (points N.middle.inside))
    {G : Fld N.middle.inside→Curve}
    (hGraph : ∀ᵐ H ∂g.steps.law,
      let H' := pullAdd hWin (fun z=>z+x) (fun _=>θ*chi k) H
      G (B.localField N k H')=B.segment N (graphPath k B.word H')) :
    ∀ᵐ H ∂g.steps.law,
      let H' := pullAdd hWin (fun z=>z+x) (fun _=>θ*chi k) H
      G (localRead N.middle.inside T B.arg k θ (restrictField V H))=
        B.segment N (graphPath k B.word H') := by
  filter_upwards [hGraph] with H hH
  rw [reference_read_eq hV k x θ hT hTi hTm hβ hL hLi hLm he]
  exact hH

end IGBlueprint.Lib.N27_5GateFieldRead

#print axioms IGBlueprint.Lib.N27_5GateFieldRead.measurable_localRead
#print axioms IGBlueprint.Lib.N27_5GateFieldRead.reference_read_eq
#print axioms IGBlueprint.Lib.N27_5GateFieldRead.actual_read_eq
#print axioms IGBlueprint.Lib.N27_5GateFieldRead.reference_graph_read
