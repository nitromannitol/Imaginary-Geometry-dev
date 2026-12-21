import IGBlueprint.Lib.N25_6EdgeClockMeas
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib CurveBorel
open InteractingSLE.Sec2.Assembly (dyad flr tendsto_dyad_flr dyad_flr_le)

attribute [local instance] sphMetric sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

/-- Almost surely continuous paths with measurable point readouts
define a measurable unparametrized curve. A countable dense set of
readouts suffices by the measurable embedding of continuous maps. -/
theorem aemeasurable_curve_ofFun {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω→ℝ→Sph}
    (hc : ∀ᵐ x∂P,Continuous (fun u : unitInterval=>f x u))
    (hm : ∀ u : unitInterval,AEMeasurable (fun x=>f x u) P) :
    AEMeasurable (fun x=>Curve.ofFun (f x)) P := by
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense unitInterval
  letI : Countable D := hD.to_subtype
  let E (p : RawCurve) : D→Sph := fun x=>p x.1
  have hE : Measurable E := measurable_pi_lambda _ fun x=>ContinuousMap.measurable_eval x.1
  have hEi : Function.Injective E := by
    intro a b hab
    apply ContinuousMap.ext
    intro u
    have hclosed : IsClosed {v|a v=b v} := isClosed_eq a.continuous b.continuous
    have hsub : D⊆{v|a v=b v} := fun v hv=>congrFun hab ⟨v,hv⟩
    exact closure_minimal hsub hclosed (hDense u)
  letI : CompleteSpace Sph := inferInstance
  letI : StandardBorelSpace RawCurve := inferInstance
  let e := hE.measurableEmbedding hEi
  let R (x : Ω) : RawCurve := if h : Continuous (fun u : unitInterval=>f x u)
      then ⟨fun u=>f x u,h⟩ else ⟨fun _=>pole,continuous_const⟩
  have hR : AEMeasurable R P := e.aemeasurable_comp_iff.1 (AEMeasurable.of_eval fun u=>by
    apply (hm u.1).congr
    filter_upwards [hc] with x hx
    simp [E,R,hx])
  apply (continuous_ofRaw.measurable.comp_aemeasurable hR).congr
  filter_upwards [hc] with x hx
  exact (N17_2Chart.ofFun_eq (p:=R x) (fun u=>by simp [R,hx])).symm

/-- A dyadic approximation at a measurable time has a measurable tip
readout, and agrees with the generated continuous tip almost surely. -/
theorem aemeasurable_tip_at {P : Measure Radial} {t : Radial→ℝ≥0}
    (ht : AEMeasurable t P)
    (hc : ∀ᵐ r∂P,Continuous r.tip ∧ ∀ s,N20_1T.tipM s r.W=r.tip s) :
    AEMeasurable (fun r=>r.tip (t r)) P := by
  let v (n : ℕ) (r : Radial) := N20_1T.tipM (dyad n (flr n (ht.mk t r))) r.W
  have hv (n : ℕ) : Measurable (v n) := by
    have hi : Measurable (fun r=>flr n (ht.mk t r)) := by
      unfold flr
      exact Nat.measurable_floor.comp ((NNReal.continuous_coe.measurable.comp ht.measurable_mk).mul measurable_const)
    intro S hS
    have he : v n ⁻¹' S=⋃ k : ℕ,{r|flr n (ht.mk t r)=k}∩
        (fun r=>N20_1T.tipM (dyad n k) r.W) ⁻¹' S := by ext r;simp [v]
    rw [he]
    exact MeasurableSet.iUnion fun k=>(hi (measurableSet_singleton k)).inter
      (((N20_1T.measurable_tipM _).comp N20_1T.measurable_W) hS)
  refine ((StronglyMeasurable.limUnder (l:=atTop) fun n=>(hv n).stronglyMeasurable).measurable.aemeasurable).congr ?_
  filter_upwards [hc,ht.ae_eq_mk] with r hr htr
  have hlim : Tendsto (fun n=>v n r) atTop (𝓝 (r.tip (t r))) := by
    simp only [v,←htr,hr.2]
    exact (hr.1.tendsto _).comp (tendsto_dyad_flr _)
  exact hlim.limUnder_eq

/-- Measurability on the full-measure family of genuine radial
continuations crossing an arbitrary compact opening tube. -/
theorem aemeasurable_toEdge_of_escape (o : Opening) (N : Nest) (hu : o.usable N) {P : Measure Radial}
    (h : ∀ᵐ r∂P,Continuous r.tip ∧ (∀ s,N20_1T.tipM s r.W=r.tip s) ∧
      (∀ t,r.tip t∈closure D) ∧ r.tip 0=o.f 0 ∧ (∃ t,r.tip t∉o.f '' closure (points N.inner.inside))) :
    AEMeasurable (o.toEdge N) P := by
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have ht : AEMeasurable (o.exitClock N) P :=
    (measurable_edgeClockM o N).aemeasurable.congr (h.mono fun r hr=>
      edgeClockM_eq_of_escape o N hu hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  have hinv : Measurable o.inv := by
    unfold Opening.inv
    exact ((measurable_id.mul measurable_const).sub measurable_const).div (measurable_id.sub measurable_const)
  unfold Opening.toEdge
  apply aemeasurable_curve_ofFun
  · filter_upwards [h] with r hr
    obtain ⟨-, -, -, hstay⟩ := opening_first_hit_of_escape o N hu.2.1 hz hu.2.2 r
      hr.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
    let T := o.exitClock N r
    have htime : Continuous (fun u : unitInterval=>((T:ℝ)*u).toNNReal) := by fun_prop
    have htip := hr.1.comp htime
    have hpole (u : unitInterval) : r.tip (((T:ℝ)*u).toNNReal)≠o.poleImage := by
      have huT : ((T:ℝ)*u).toNNReal≤T := by
        apply Real.toNNReal_le_iff_le_coe.2
        exact mul_le_of_le_one_right (by positivity) u.2.2
      obtain ⟨hv,hv'⟩ := hstay _ huT
      have hp := ((opening_closed_specs o hz).2.2.1 _ (cap_closure_Hbar hu.2.1.1 hv)).1
      rwa [hv'] at hp

    apply OnePoint.continuous_coe.comp
    unfold Opening.inv
    exact ((htip.mul continuous_const).sub continuous_const).div (htip.sub continuous_const)
      (fun u=>sub_ne_zero.2 (hpole u))
  · intro u
    apply OnePoint.continuous_coe.measurable.comp_aemeasurable
    apply hinv.comp_aemeasurable
    exact aemeasurable_tip_at ((NNReal.continuous_coe.measurable.comp_aemeasurable ht).mul_const (u:ℝ) |>.real_toNNReal)
      (h.mono fun _ hr=>⟨hr.1,hr.2.1⟩)

theorem aemeasurable_toEdge (o : Opening) (N : Nest) (hu : o.usable N) {P : Measure Radial}
    (h : ∀ᵐ r∂P,Continuous r.tip ∧ (∀ s,N20_1T.tipM s r.W=r.tip s) ∧
      (∀ t,r.tip t∈closure D) ∧ r.tip 0=o.f 0 ∧ Tendsto r.tip atTop (𝓝 0)) :
    AEMeasurable (o.toEdge N) P := by
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hK,h0⟩ := opening_inner_image_avoids_target o N hu.2.1 hz hu.2.2
  apply aemeasurable_toEdge_of_escape o N hu
  filter_upwards [h] with r hr
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hr.2.2.2.2.eventually (hK.isClosed.isOpen_compl.mem_nhds h0))
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,S,hS S le_rfl⟩

end IGBlueprint.Lib.N25_6
