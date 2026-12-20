import IGBlueprint.Lib.N5_3GapLiftMatch
import IGBlueprint.Lib.N5_3GapFieldLaw
import IGBlueprint.Lib.N5_3PhysicalComponentRead
import IGBlueprint.Lib.N5_3PocketFieldDilation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N61_1
open InteractingSLE.Sec7.Lemma725RefFull InteractingSLE.Sec7.Dilation

/-- Dilation of an actual word field multiplies the positions of its marks. -/
theorem word_field_dilation {k : ℝ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) {w : Word} (hw : w.ordered) :
    (w.field k).map (dilField ha) = (wdil a w).field k := by
  let c : ℝ≥0 := ⟨a⁻¹^2,sq_nonneg _⟩
  have hc : c ≠ 0 := by
    rw [ne_eq,←NNReal.coe_eq_zero]
    show a⁻¹^2 ≠ 0
    positivity
  have hscale : (√(c : ℝ))⁻¹ = a := by
    show (√(a⁻¹^2))⁻¹ = a
    rw [Real.sqrt_sq (inv_nonneg.2 ha.le),inv_inv]
  have hpair := paired_dilation hk hw hc
  have hf : (fun x : Curve × HField =>
    (x.1.map (dilation (√(c : ℝ))⁻¹),dilField (inv_pos.2 (sqrt_pos_of_ne hc)) x.2)) =
    (fun x => (x.1.map (dilation a),dilField ha x.2)) := by
    have he {r s : ℝ} (h : r = s) (hr : 0 < r) (hs : 0 < s) : dilField hr = dilField hs := by subst s; rfl
    funext x
    exact Prod.ext (congrArg (fun t => x.1.map (dilation t)) hscale)
      (congrFun (he hscale (inv_pos.2 (sqrt_pos_of_ne hc)) ha) x.2)
  rw [hf,hscale] at hpair
  have hmap : Measurable (fun x : Curve × HField => (x.1.map (dilation a),dilField ha x.2)) :=
    (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation ha.ne')).measurable.prodMap (measurable_dilField ha)
  have h := congrArg (fun P : Measure (Curve × HField) => P.map Prod.snd) hpair
  rw [Measure.map_map measurable_snd hmap,N4_1.paired_snd' hk (ordered_wdil ha hw)] at h
  rw [←N4_1.paired_snd' hk hw,Measure.map_map (measurable_dilField ha) measurable_snd]
  exact h

/-- A constant two-ray gap field is invariant under every positive dilation. -/
theorem gap_field_dilation {k : ℝ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (s : Side) (b : ℝ) :
    ((gapWord s b).field k).map (dilField ha) = (gapWord s b).field k := by
  rw [word_field_dilation hk ha (gapWord_ordered s b)]
  congr 1
  cases s <;> simp [gapWord,Side.select,wdil,Word.adjacent]

/-- A change of chart by positive scaling gives precisely the inverse
dilation on its normalized field. -/
theorem coordinate_read_dilation {a : ℝ} (ha : 0 < a) {f g : ℂ → ℂ} {u v : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H H) (hu : ContinuousOn u H)
    (hge : EqOn g (fun z => f ((a : ℂ)*z)) H) (hve : EqOn v (fun z => u ((a : ℂ)*z)) H)
    (k : ℝ) (T : HField) :
    coordField hWin g v (chi k) T = dilField (inv_pos.2 ha) (coordField hWin f u (chi k) T) := by
  have hsm : MapsTo (fun z : ℂ => (a : ℂ)*z) H H := by
    intro z hz
    change 0 < ((a : ℂ)*z).im
    simpa [Complex.mul_im] using mul_pos ha hz
  have hsi : InjOn (fun z : ℂ => (a : ℂ)*z) H := fun _ _ _ _ h => mul_left_cancel₀ (by exact_mod_cast ha.ne') h
  have hsd : DifferentiableOn ℂ (fun z : ℂ => (a : ℂ)*z) H := (differentiable_id.const_mul _).differentiableOn
  rw [dilField_eq_pullAdd (inv_pos.2 ha)]
  simp only [inv_inv]
  have h := N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hWin) (c := v) (chi k) hf hi hm hu hsd hsi hsm
    (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℝ)) H) hge.symm
    (fun z hz => by change u ((a : ℂ)*z)+0 = v z; rw [hve hz,add_zero]) T
  simpa [coordField] using h.symm

/-- Equality of the actual normalized gap field laws, after shift
restoration, implies equality of physical restrictions in the two orders. -/
theorem matched_gap_physical_law {k : ℝ} (hk : 0 < k) {b : ℝ}
    {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hm : SideThin side c) (hn : SideThin side.opp y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q r v : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) (hg : q.side = p.side.opp)
    (hr : r.ofChord y) (hrs : r.side = side.opp)
    (hv : v.ofChord (r.branch c)) (hvg : v.side = r.side.opp)
    {U : Window} (hU : U ≤ hWin)
    (he : onSphere U = p.chart '' onSphere q.dom)
    (he' : onSphere U = r.chart '' onSphere v.dom)
    {P Q : Measure HField} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P.map (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k)) = (gapWord .right b).field k)
    (hQ : Q.map (coordField hWin (nestedCoord r v) (nestedArg r v) (chi k)) = (gapWord .right b).field k) :
    P.map (restrictField U) = Q.map (restrictField U) := by
  obtain ⟨a,ha,hcoord,harg⟩ := matched_gap_lift hc hy hm hn hcy hyc hp hs hq hg hr hrs hv hvg (he.symm.trans he')
  obtain ⟨hfd,hfm,hfi,hfa,_⟩ := nested_coord_facts hp hq
  obtain ⟨hgd,hgm,hgi,hga,_⟩ := nested_coord_facts hr hv
  have hR : Measurable (coordField hWin (nestedCoord r v) (nestedArg r v) (chi k) : HField → HField) :=
    N4_1.measurable_pullAdd hgd hgi hgm
      (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H hgd hgi hz)
      (continuousOn_const.mul hga)
  have hE : coordField (U := hWin) hWin (nestedCoord p q) (nestedArg p q) (chi k) =
      dilField (inv_pos.2 ha) ∘ coordField hWin (nestedCoord r v) (nestedArg r v) (chi k) := by
    funext H
    exact coordinate_read_dilation ha hgd hgi hgm hga hcoord harg k H
  have hQ' : Q.map (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k)) = (gapWord .right b).field k := by
    rw [hE,←Measure.map_map (measurable_dilField (inv_pos.2 ha)) hR,hQ,gap_field_dilation hk (inv_pos.2 ha)]
  exact physical_law_of_chart_law hU hfd hfi (nested_coord_image hp hq he)
    (continuousOn_const.mul hfa) (hP.trans hQ'.symm)

end IGBlueprint.Lib.N5_3
