import IGBlueprint.Lib.N5_3ExteriorLift
import IGBlueprint.Lib.N5_3ExteriorWord

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N61_1
open InteractingSLE.Sec7.Lemma725RefFull InteractingSLE.Sec7.Dilation

/-- The physical real-base readings of a single exterior chart and the
dilated composite agree at every genuine coordinate. -/
theorem exterior_base_read {c y : Curve} {p q r : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord y) (hr : r.ofChord (q.branch c))
    (hps : p.side = q.side) (hrs : r.side = q.side)
    {a : ℝ} (ha : 0 < a)
    (he : EqOn p.chart ((q.chart ∘ r.chart) ∘ dilation a) (closure half))
    {x : ℝ} (hx : x ∈ p.side.ray) :
    p.atReal x = q.atReal (r.atReal (a*x)) := by
  have hax : a*x ∈ r.side.ray := by
    rw [hrs,←hps]
    change 0 < p.side.sign*(a*x)
    rw [mul_left_comm]
    exact mul_pos ha hx
  have h := he (N9_8.realPt_mem_closure_half x)
  change p.chart (realPt x) = q.chart (r.chart (dilation a (pt (x : ℂ)))) at h
  rw [PocketExist.dilation_pt,←Complex.ofReal_mul,←show realPt (a*x) = pt ((a*x : ℝ) : ℂ) from rfl,
    (N4_5ZE.base_pt hr hax).1] at h
  exact congrArg (fun z => (value z).re) h

/-- Genuine normalized exterior data agree under the actual positive-scale
transition, even when the words contain different passive marks. -/
theorem exterior_word_match {k : ℝ} {w u : Word} (hw : w.ordered) (hu : u.ordered)
    {c y : Curve} {p q r : Pocket} (hp : p.ofChord c) (hq : q.ofChord y)
    (hr : r.ofChord (q.branch c)) (hps : p.side = q.side) (hrs : r.side = q.side)
    {b a : ℝ} (ha : 0 < a) (hread : q.readsWord w u b)
    (he : EqOn p.chart ((q.chart ∘ r.chart) ∘ dilation a) (closure half)) :
    (pocketWord p w (-2)).field k = (wdil a⁻¹ (pocketWord r u (-2))).field k := by
  let W := pocketWord p w (-2)
  let V := pocketWord r u (-2)
  have hW := pocketWord_reads hp w (-2)
  have hV := pocketWord_reads hr u (-2)
  apply word_field_eq_of_cum hW.1 (ordered_wdil (inv_pos.2 ha) hV.1)
  intro s t ht
  rw [cum_dilation (inv_pos.2 ha)]
  have hscale : t/a⁻¹ = a*t := by rw [div_inv_eq_mul,mul_comm]
  rw [hscale]
  by_cases hsp : s = p.side
  · subst s
    have hpos (t : ℝ) (ht : 0 < t) : W.cum p.side t = V.cum p.side (a*t) := by
      let x := p.side.sign*t
      have hx : x ∈ p.side.ray := by change 0 < p.side.sign*(p.side.sign*t); rw [←mul_assoc,N6_6.sign_mul_self,one_mul]; exact ht
      have hax : a*x ∈ r.side.ray := by
        rw [hrs,←hps]
        change 0 < p.side.sign*(a*x)
        rw [mul_left_comm]
        exact mul_pos ha hx
      have habs : |x| = t := by dsimp [x]; cases p.side <;> simp [Side.sign,abs_of_pos ht]
      have habs' : |a*x| = a*t := by rw [abs_mul,abs_of_pos ha,habs]
      have hreadP := hW.2.2 x hx
      have hreadR := hV.2.2 (a*x) hax
      rw [habs] at hreadP
      rw [habs'] at hreadR
      rw [hps,←hrs] at hreadP
      rw [hps,←hrs]
      rw [hreadP,hreadR]
      unfold Pocket.read
      have hbase : r.atReal (a*x) ∈ q.side.ray := by rw [←hrs]; exact (N4_5ZE.base_pt hr hax).2
      have hU := hread.2.2 (r.atReal (a*x)) hbase
      rw [←hrs] at hU
      rw [hU,Pocket.read,←exterior_base_read hp hq hr hps hrs ha he hx,hps,←hrs]
    rcases ht.lt_or_eq with h | rfl
    · exact hpos _ h
    · rw [mul_zero]
      obtain ⟨t,⟨hW',hV'⟩,ht'⟩ := (((eventually_cum W p.side 0).and
        (eventually_cum (wdil a⁻¹ V) p.side 0)).and self_mem_nhdsWithin).exists
      have hV'' : V.cum p.side (a*t) = V.cum p.side 0 := by
        simp only [cum_dilation (inv_pos.2 ha),div_inv_eq_mul,mul_comm t a,zero_mul,mul_zero] at hV'
        exact hV'
      exact hW'.symm.trans ((hpos t ht').trans hV'')
  · have hs' : s = p.side.opp := by cases hp' : p.side <;> cases s <;> simp_all [Side.opp]
    rw [hs',hW.2.1 _ ht,hps,←hrs,hV.2.1 _ (mul_nonneg ha.le ht)]

/-- The exterior restriction has the same actual law under either sampling
order when the normalized pockets have their prescribed word field laws. -/
theorem exterior_physical_law {k : ℝ} (hk : 0 < k) {w u : Word} (hw : w.ordered) (hu : u.ordered)
    {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q r : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side)
    (hq : q.ofChord y) (hqs : q.side = side.opp)
    (hr : r.ofChord (q.branch c)) (hrs : r.side = q.side)
    {b : ℝ} (hread : q.readsWord w u b)
    {U : Window} (hU : U ≤ hWin)
    (he : onSphere U = onSphere p.dom) (he' : onSphere U = q.chart '' onSphere r.dom)
    {P Q : Measure HField} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P.map (p.inPocket k) = (pocketWord p w (-2)).field k)
    (hQ : Q.map (coordField hWin (nestedCoord q r) (nestedArg q r) (chi k)) = (pocketWord r u (-2)).field k) :
    P.map (restrictField U) = Q.map (restrictField U) := by
  obtain ⟨a,ha,hchart,hcoord,harg⟩ := exterior_lift hc hy hcy hyc hp hs hq hqs hr hrs (he.symm.trans he')
  have hps : p.side = q.side := by cases side <;> cases hp' : p.side <;> cases hq' : q.side <;> simp_all [Side.opp]
  obtain ⟨hpd,hpm,hpi,hpimg,hpa⟩ := N4_5J.pocket_facts hp
  obtain ⟨hgd,hgm,hgi,hga,_⟩ := nested_coord_facts hq hr
  have hR : Measurable (coordField hWin (nestedCoord q r) (nestedArg q r) (chi k) : HField → HField) :=
    N4_1.measurable_pullAdd hgd hgi hgm
      (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H hgd hgi hz)
      (continuousOn_const.mul hga)
  have hE : p.inPocket k =
      dilField (inv_pos.2 ha) ∘ coordField hWin (nestedCoord q r) (nestedArg q r) (chi k) := by
    funext H
    exact coordinate_read_dilation ha hgd hgi hgm hga hcoord harg k H
  have hQ' : Q.map (p.inPocket k) = (pocketWord p w (-2)).field k := by
    rw [hE,←Measure.map_map (measurable_dilField (inv_pos.2 ha)) hR,hQ,
      word_field_dilation hk (inv_pos.2 ha) (pocketWord_reads hr u (-2)).1,
      ←exterior_word_match hw hu hp hq hr hps hrs ha hread hchart]
  have hi : localCoord p.chart '' H = points U := by
    change localCoord p.chart '' QuantumZipper.H = points U
    rw [hpimg]
    exact Set.image_injective.mpr OnePoint.coe_injective he.symm
  exact physical_law_of_chart_law hU hpd hpi hi (continuousOn_const.mul hpa)
    (hP.trans hQ'.symm)

end IGBlueprint.Lib.N5_3
