import IGBlueprint.Lib.N42_1Connector
import IGBlueprint.Lib.N42_1TurnField
import IGBlueprint.Lib.N21_2Anchor
import InteractingSLE.Spec.Jordan.Transport
import IGBlueprint.Lib.N42_1ForwardGeometry
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.S42Continuation
import IGBlueprint.Lib.N42_1NewBank
import IGBlueprint.Lib.N42_1SurvivingRead
import InteractingSLE.Spec.Restart.FlowStopIdentLLCut
import InteractingSLE.Spec.Sec2.T2426Cert
import IGBlueprint.Lib.N42_1ClosedBoundary
import IGBlueprint.Lib.N2_8
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_5ZE
import IGBlueprint.Lib.N15_6P
import IGBlueprint.Lib.N5_2RayGeometry


/-! At a finite deterministic advance the active field law is exactly the
translated turned word, with the old angle shift removed from the field
before taking the literal next-step read. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory InteractingSLE
open scoped Classical

namespace IGBlueprint.Lib.N42_1ConnectorLaw

/-- Real translation and addition of a constant commute on the original
actual distribution. -/
theorem shift_translate (x a : ℝ) (g : HField) :
    shift (pullAdd hWin (fun z=>z+x) (fun _=>0) g) a =
      pullAdd hWin (fun z=>z+x) (fun _=>0) (shift g a) := by
  rw [N42_1Translation.pullAdd_translate,N42_1Translation.pullAdd_translate]
  apply ContinuousLinearMap.ext
  intro φ
  let ψ := Chart.pushTest (Exist.isConformal_shiftChart x) φ
  have hli : LocallyIntegrableOn (fun _ : ℂ=>a) (points hWin) := locallyIntegrableOn_const _
  change (Exist.flowField x 0 g) φ+regular hWin (fun _=>a) φ =
    Exist.flowField x 0 (shift g a) φ
  rw [Exist.flowField_apply,Exist.flowField_apply]
  simp only [zero_mul,add_zero]
  change g ψ+regular hWin (fun _=>a) φ=g ψ+regular hWin (fun _=>a) ψ
  rw [N25_2.regular_apply hli,N25_2.regular_apply hli,integral_const_mul,integral_const_mul]
  rw [Chart.integral_pushTest (Exist.isConformal_shiftChart x) φ]

/-- The literal new active field after moving a distance `x`, with the
prior shift removed and the new angle added, has exactly the re-rooted
word law on the same active marginal. -/
theorem connector_field_law {k : ℝ} (hk : 0<k) (w : Word) (old θ x : ℝ) :
    (w.field k).map (fun g=>shift (pullAdd hWin (fun z=>z+x) (fun _=>0)
      (shift g (-old*chi k))) (θ*chi k)) =
      ((w.more (-((θ-old)*chi k/lam k)) ((θ-old)*chi k/lam k)).atNewRoot k x).field k := by
  let T : HField→HField := pullAdd hWin (fun z=>z+x) (fun _=>0)
  let S : HField→HField := fun g=>shift g ((θ-old)*chi k)
  have he : (fun g : HField=>shift (T (shift g (-old*chi k))) (θ*chi k))=T∘S := by
    funext g
    unfold T S
    rw [N42_1ConnectorLaw.shift_translate,N21_2.shift_shift_window]
    congr 2
    ring
  have hT : Measurable T := by
    have he' : T=Exist.flowField x 0 := funext (N42_1Translation.pullAdd_translate x 0)
    rw [he']
    exact Exist.measurable_flowField x 0
  have hS : Measurable S := N25_2.measurable_add_fld _
  change (w.field k).map (fun g=>shift (T (shift g (-old*chi k))) (θ*chi k))=_
  rw [he,←Measure.map_map hT hS,←N42_1TurnField.field_turn hk w old θ]
  exact N42_1Connector.atNewRoot_field hk _ _

end IGBlueprint.Lib.N42_1ConnectorLaw

#print axioms IGBlueprint.Lib.N42_1ConnectorLaw.shift_translate
#print axioms IGBlueprint.Lib.N42_1ConnectorLaw.connector_field_law



/-! An automatic connector uses the actual unvisited ray. The opening
reading is at most -2, while every exposed old bank has reading at
least `avoid k`, strictly greater than -2 for a flowing parameter. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1ForwardFresh

open N42_1ForwardGeometry N42_1Angle

/-- The open connector before its first forward vertex avoids the whole
old physical trace. This includes old original boundary intervals. -/
theorem connector_open_fresh {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c : Outward} {i : BoundaryTurn} (hi : i∈u) (hc : c.heights k b u)
    (hw : c.state.w.ordered) (hn : ¬(c.state.turn k i.θ).ready)
    {x : ℝ} (hx : x∈(Outward.forward (c.state.turn k i.θ) i.atTie).ray)
    (hL : ENNReal.ofReal |x| < Outward.lengthToVertex (c.state.turn k i.θ)
      (Outward.forward (c.state.turn k i.θ) i.atTie)) :
    c.state.chart (realPt x) ∉ c.state.past.trace := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  have hordered : w.ordered := turn_ordered hw _
  have hbad : w.cum s 0≤ -2 := selected_bad_side hordered hn i.atTie
  have hsite : x∉w.sites s := by
    intro h
    exact (not_lt_of_ge (sInf_le ⟨x,⟨h,hx⟩,rfl⟩)) hL
  have hcum := cum_constant_before_vertex hordered s (abs_nonneg _) hL
  intro htr
  have hp := hc.2 i hi s x hx hsite htr
  change avoid k≤w.cum s |x| at hp
  rw [hcum] at hp
  unfold avoid at hp
  linarith [hk.1]

/-- The first forward vertex, when it exists, has positive distance.
Consequently any unused finite connector must traverse a nontrivial
interval to its actual first vertex. -/
theorem length_positive {w : Word} (hw : w.ordered) (s : Side) :
    0<Outward.lengthToVertex w s := by
  by_cases he : (w.sites s∩s.ray).Nonempty
  · obtain ⟨x,hx,hL,hpos,_⟩ := nearest_vertex hw s he
    unfold Outward.lengthToVertex
    rw [hL]
    exact ENNReal.ofReal_pos.2 hpos
  · have htop := (distance_top_iff hw s).2 (not_nonempty_iff_eq_empty.mp he)
    unfold Outward.lengthToVertex
    rw [htop]
    exact ENNReal.top_pos

end IGBlueprint.Lib.N42_1ForwardFresh

#print axioms IGBlueprint.Lib.N42_1ForwardFresh.connector_open_fresh
#print axioms IGBlueprint.Lib.N42_1ForwardFresh.length_positive



/-! Nonzero vertices after a connector come from genuine previous
vertices. A still-live real point lies strictly beyond all previously
visited real points on its side. The live forward flow preserves their
strict real order. -/

set_option autoImplicit false
noncomputable section

open Set InteractingSLE QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1PhysicalMarks

open InteractingSLE.Restart.FlowStopIdentLL Certify2426 MartChar.RealFlow

/-- The marked root and actual jump candidates are the only possible
physical images of marks in a rooted step word. -/
theorem word_mark_physical {b : Steps} {k x θ r : ℝ}
    (hr : r∈(b.word k x θ).marks) : x+r∈insert x (b.changes:Set ℝ) := by
  rw [N42_1WordField.word_marks] at hr
  unfold forceJumpSet at hr
  rcases hr with hr|⟨i,rfl⟩|⟨j,rfl⟩
  · simp [hr]
  · exact physical_flowLineXL_mem b.value b.changes x i
  · exact physical_flowLineXR_mem b.value b.changes x j

/-- Recomputing a word after a connector may discard redundant labels;
any retained nonzero vertex still originates from a previous mark. -/
theorem connector_mark_physical {w : Word} {k x r : ℝ}
    (hr : r∈(w.atNewRoot k x).marks) (hn : r≠0) : x+r∈w.marks := by
  let b := N7_1H.stepsOf k w
  have he : w.atNewRoot k x=b.word k x 0 := by
    unfold Word.atNewRoot b N7_1H.stepsOf
    rw [N42_1Connector.breaks_eq_marksF]
  rw [he] at hr
  have h := word_mark_physical hr
  rw [mem_insert_iff] at h
  have hx : x+r≠x := by intro he; apply hn; linarith
  have hm := h.resolve_left hx
  change x+r∈(N7_1H.marksF w:Set ℝ) at hm
  rwa [N7_1H.coe_marksF] at hm

/-- Every real point alive on an outward ray lies strictly beyond every
visit to that ray through the closed horizon. -/
theorem alive_beyond_records {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0=0) {T : ℝ≥0} (hTl : (T:ℝ≥0∞)≤a.life)
    {s : Side} {x y : ℝ} (hx : x∈s.ray) (hy : y∈s.ray)
    {u : ℝ → ℂ} (hu : IsForwardSol a.toDrive.realDriver (x:ℂ) T u)
    (hvisit : (y:ℂ)∈a.track T) : |y| < |x| := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0=0 := by simpa [W,Drive.realDriver] using h0
  by_contra hle
  have habs : |x| ≤ |y| := le_of_not_gt hle
  have hex : ∃ v, IsForwardSol W (y:ℂ) T v := by
    cases s with
    | right =>
      have hx' : 0<x := by simpa [Side.ray,Side.sign] using hx
      have hy' : 0<y := by simpa [Side.ray,Side.sign] using hy
      rw [abs_of_pos hx',abs_of_pos hy'] at habs
      have hxa := (exists_isForwardSol_iff_alive hWc (by rwa [hz] : W 0<x)).1 ⟨u,hu⟩
      exact (exists_isForwardSol_iff_alive hWc (by rwa [hz] : W 0<y)).2 (hxa.of_le hWc habs T.coe_nonneg)
    | left =>
      have hx' : x<0 := by simpa [Side.ray,Side.sign] using hx
      have hy' : y<0 := by simpa [Side.ray,Side.sign] using hy
      rw [abs_of_neg hx',abs_of_neg hy'] at habs
      have hxneg : (fun r => -W r) 0 < -x := by change -W 0 < _; rw [hz]; linarith
      have hyneg : (fun r => -W r) 0 < -y := by change -W 0 < _; rw [hz]; linarith
      have hxa := (exists_isForwardSol_iff_alive hWc.neg hxneg).1
        ((exists_isForwardSol_neg_iff (W:=W)).1 ⟨u,hu⟩)
      exact (exists_isForwardSol_neg_iff (W:=W)).2
        ((exists_isForwardSol_iff_alive hWc.neg hyneg).2 (hxa.of_le hWc.neg habs T.coe_nonneg))
  obtain ⟨v,hv⟩ := hex
  have hy0 : (y:ℂ)≠0 := by cases s <;> simp [Side.ray,Side.sign] at hy ⊢ <;> linarith
  exact N42_1NewBank.alive_off_track hg hW h0 hTl hy0 hv hvisit

/-- Among two surviving points on the same ray the centered real forward
flow preserves the strict order away from the root. -/
theorem forward_real_order {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0=0)
    {T : ℝ} (hT : 0≤T) {s : Side} {x y : ℝ} (hx : x∈s.ray) (hy : y∈s.ray)
    {u v : ℝ → ℂ} (hu : IsForwardSol W (x:ℂ) T u) (hv : IsForwardSol W (y:ℂ) T v)
    (hxy : |x| < |y|) : s.sign*(u T).re < s.sign*(v T).re := by
  have hfu := fwdMap_eq_of_isForwardSol hW hu ⟨hT,le_rfl⟩
  have hfv := fwdMap_eq_of_isForwardSol hW hv ⟨hT,le_rfl⟩
  rw [←hfu,←hfv]
  cases s with
  | right =>
    have hx' : 0<x := by simpa [Side.ray,Side.sign] using hx
    have hy' : 0<y := by simpa [Side.ray,Side.sign] using hy
    rw [abs_of_pos hx',abs_of_pos hy'] at hxy
    have hxa := (exists_isForwardSol_iff_alive hW (by rwa [h0] : W 0<x)).1 ⟨u,hu⟩
    rw [re_fwdMap_eq_cflow hW (by rwa [h0] : W 0<x) hT ⟨u,hu⟩,
      re_fwdMap_eq_cflow hW (by rwa [h0] : W 0<y) hT ⟨v,hv⟩]
    simpa [Side.sign] using (cflow_lt_and_sub_le hW hxa hxy hT ⟨hT,le_rfl⟩).1
  | left =>
    have hx' : x<0 := by simpa [Side.ray,Side.sign] using hx
    have hy' : y<0 := by simpa [Side.ray,Side.sign] using hy
    rw [abs_of_neg hx',abs_of_neg hy'] at hxy
    have hxneg : (fun r => -W r) 0 < -x := by change -W 0 < _; rw [h0]; linarith
    have hxa := (exists_isForwardSol_iff_alive hW.neg hxneg).1
      ((exists_isForwardSol_neg_iff (W:=W)).1 ⟨u,hu⟩)
    rw [re_fwdMap_eq_neg_cflow hW (by rwa [h0] : x<W 0) hT ⟨u,hu⟩,
      re_fwdMap_eq_neg_cflow hW (by rwa [h0] : y<W 0) hT ⟨v,hv⟩]
    simpa [Side.sign] using (cflow_lt_and_sub_le hW.neg hxa hxy hT ⟨hT,le_rfl⟩).1

end IGBlueprint.Lib.N42_1PhysicalMarks

#print axioms IGBlueprint.Lib.N42_1PhysicalMarks.word_mark_physical
#print axioms IGBlueprint.Lib.N42_1PhysicalMarks.connector_mark_physical
#print axioms IGBlueprint.Lib.N42_1PhysicalMarks.alive_beyond_records
#print axioms IGBlueprint.Lib.N42_1PhysicalMarks.forward_real_order



/-! The surviving real part of the closed stage chart is a final interval
on each oriented ray, with a strictly increasing old-real coordinate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex InteractingSLE QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1InverseOrder

open N42_1PhysicalMarks N42_1ClosedBoundary N42_1NewBank Certify2426 MartChar.RealFlow

/-- A current real coordinate off the new track has a live real preimage
on the same side. -/
theorem inverse_live {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    {s : Side} {x : ℝ} (hx : x∈s.ray)
    (hoff : extendFrom H (a.unzip T) (x:ℂ)∉a.track T) :
    ∃ y∈s.ray, extendFrom H (a.unzip T) (x:ℂ)=(y:ℂ) ∧
      ∃ u : ℝ → ℂ, IsForwardSol a.toDrive.realDriver (y:ℂ) T u ∧ u T=(x:ℂ) := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U:=W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  let p := extendFrom H (a.unzip T) (x:ℂ)
  have hcases := inverse_real_cases hWc hz (NNReal.coe_pos.2 hT) hη hηc x
  change p ∈ (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (T:ℝ) ∨ _ at hcases
  rw [N2_8.image_real_Icc a.η T.coe_nonneg,Real.toNNReal_coe] at hcases
  have hcases' := hcases.resolve_left hoff
  obtain ⟨him,hne,u,hu,he⟩ := hcases'
  have hp : p=(p.re:ℂ) := Complex.ext (by simp) (by simp [him])
  obtain ⟨_,_,_,_,hside⟩ := N4_1.real_forward_closed hWc hz (NNReal.coe_pos.2 hT) hne hu
  have hs := hside T ⟨T.coe_nonneg,le_rfl⟩
  rw [add_sub_cancel_right,he,Complex.ofReal_re] at hs
  have hys : p.re∈s.ray := by
    cases s with
    | left => exact by simpa [Side.ray,Side.sign] using hs.mp (by simpa [Side.ray,Side.sign] using hx)
    | right =>
      have hxp : 0<x := by simpa [Side.ray,Side.sign] using hx
      have hn : ¬p.re<0 := mt hs.mpr hxp.not_gt
      simpa [Side.ray,Side.sign] using lt_of_le_of_ne (le_of_not_gt hn) hne.symm
  exact ⟨p.re,hys,hp,u,hu,he⟩

/-- Once one point on a chart ray has a surviving inverse coordinate,
every farther point survives and its preimage is strictly farther as
well. -/
theorem inverse_live_outward {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    {s : Side} {x x' : ℝ} (hx : x∈s.ray) (hx' : x'∈s.ray) (hlt : |x| < |x'|)
    (hoff : extendFrom H (a.unzip T) (x:ℂ)∉a.track T) :
    ∃ y∈s.ray, ∃ y'∈s.ray, |y| < |y'| ∧
      extendFrom H (a.unzip T) (x:ℂ)=(y:ℂ) ∧
      extendFrom H (a.unzip T) (x':ℂ)=(y':ℂ) ∧ (y':ℂ)∉a.track T := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hWT : W T=a.W T := by simp [W,Drive.realDriver]
  obtain ⟨y,hy,hyEq,u,hu,hux⟩ := inverse_live hg hW h0 hT hTl hx hoff
  have hf := fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg,le_rfl⟩
  have hoff' : extendFrom H (a.unzip T) (x':ℂ)∉a.track T := by
    cases s with
    | right =>
      have hxpos : 0<x := by simpa [Side.ray,Side.sign] using hx
      have hxpos' : 0<x' := by simpa [Side.ray,Side.sign] using hx'
      have hxy : x<x' := by simpa [abs_of_pos hxpos,abs_of_pos hxpos'] using hlt
      have hypos : 0<y := by simpa [Side.ray,Side.sign] using hy
      have hya := (exists_isForwardSol_iff_alive hWc (by rwa [hz] : W 0<y)).1 ⟨u,hu⟩
      have he := re_fwdMap_eq_cflow hWc (by rwa [hz] : W 0<y) T.coe_nonneg ⟨u,hu⟩
      rw [hf,hux,Complex.ofReal_re] at he
      have hle := rightImg_le_gImg hWc T.coe_nonneg hypos hya
      unfold gImg at hle
      apply right_edge_off hg hW h0 hT hTl
      change rightImg W 0 T-a.W T<x'
      linarith
    | left =>
      have hxneg : x<0 := by simpa [Side.ray,Side.sign] using hx
      have hxneg' : x'<0 := by simpa [Side.ray,Side.sign] using hx'
      have hxy : x'<x := by simpa [abs_of_neg hxneg,abs_of_neg hxneg'] using hlt
      have hyneg : y<0 := by simpa [Side.ray,Side.sign] using hy
      have hyn : (fun r => -W r) 0 < -y := by change -W 0< -y; rw [hz]; linarith
      have hya := (exists_isForwardSol_iff_alive hWc.neg hyn).1
        ((exists_isForwardSol_neg_iff (W:=W)).1 ⟨u,hu⟩)
      have he := re_fwdMap_eq_neg_cflow hWc (by rwa [hz] : y<W 0) T.coe_nonneg ⟨u,hu⟩
      rw [hf,hux,Complex.ofReal_re] at he
      have hle := rightImg_le_gImg hWc.neg T.coe_nonneg (neg_pos.2 hyneg) hya
      unfold gImg at hle
      change rightImg (fun r => -W r) 0 T≤cflow (fun r => -W r) (-y) T-W T at hle
      apply left_edge_off hg hW h0 hT hTl
      change x'< -rightImg (fun r => -W r) 0 T-a.W T
      linarith
  obtain ⟨y',hy',hyEq',v,hv,hvx⟩ := inverse_live hg hW h0 hT hTl hx' hoff'
  have horder : |y| < |y'| := by
    rcases lt_trichotomy |y| |y'| with h|h|h
    · exact h
    · have heq : y=y' := by cases s <;> simp [Side.ray,Side.sign] at hy hy' <;> simp [abs_of_neg,abs_of_pos,hy,hy'] at h <;> linarith
      have hfv := fwdMap_eq_of_isForwardSol hWc hv ⟨T.coe_nonneg,le_rfl⟩
      rw [heq,hfv,hux,hvx] at hf
      have hh := Complex.ofReal_injective hf
      exact False.elim (hlt.ne (by rw [hh]))
    · have he := forward_real_order hWc hz T.coe_nonneg hy' hy hv hu h
      rw [hux,hvx,Complex.ofReal_re,Complex.ofReal_re] at he
      cases s <;> simp [Side.ray,Side.sign] at hx hx' he <;>
        simp [abs_of_neg,abs_of_pos,hx,hx'] at hlt <;> linarith
  exact ⟨y,hy,y',hy',horder,hyEq,hyEq',by rwa [←hyEq']⟩

end IGBlueprint.Lib.N42_1InverseOrder

#print axioms IGBlueprint.Lib.N42_1InverseOrder.inverse_live
#print axioms IGBlueprint.Lib.N42_1InverseOrder.inverse_live_outward



/-! The actual old physical trace divides each real chart ray into a
protected initial interval and a free final interval. Its free real
coordinate is strictly ordered beyond all old original real visits.
The profile is preserved by a positive closed flow update. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Topology Complex InteractingSLE QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RayProfile

open N42_1InverseOrder N42_1PhysicalMarks N42_1ClosedChart N42_1NewBank

def Profile (c : Cursor) : Prop :=
  MapsTo c.chart half half ∧ c.chart (realPt 0)∈c.past.trace ∧
  (∀ s x, x∈s.ray → c.chart (realPt x)∉c.past.trace →
    ∃ y∈s.ray, c.chart (realPt x)=realPt y ∧
      ∀ z∈s.ray, realPt z∈c.past.trace → |z| < |y|) ∧
  ∀ s x x', x∈s.ray → x'∈s.ray → |x| < |x'| →
    c.chart (realPt x)∉c.past.trace →
    c.chart (realPt x')∉c.past.trace ∧
      |(value (c.chart (realPt x))).re| < |(value (c.chart (realPt x'))).re|

private theorem ray_exists {x : ℝ} (hx : x≠0) : ∃ s : Side,x∈s.ray := by
  rcases lt_or_gt_of_ne hx with h|h
  · exact ⟨.left,by simpa [Side.ray,Side.sign] using h⟩
  · exact ⟨.right,by simpa [Side.ray,Side.sign] using h⟩

private theorem same_ray {s t : Side} {x : ℝ} (hs : x∈s.ray) (ht : x∈t.ray) : s=t := by
  cases s <;> cases t <;> simp [Side.ray,Side.sign] at hs ht ⊢ <;> linarith

private theorem ray_inj_abs {s : Side} {x y : ℝ} (hx : x∈s.ray) (hy : y∈s.ray)
    (h : |x|=|y|) : x=y := by
  cases s <;> simp [Side.ray,Side.sign] at hx hy <;> simp [abs_of_neg,abs_of_pos,hx,hy] at h <;> linarith

/-- A free real point has a unique physical fiber on the closed old
half-plane. Interior points and the old trace cannot map to it. -/
theorem free_fiber {c : Cursor} (hc : Profile c) {s : Side} {x : ℝ} (hx : x∈s.ray)
    (hfree : c.chart (realPt x)∉c.past.trace) {z : ℂ} (hz : z∈Hbar)
    (he : c.chart (pt z)=c.chart (realPt x)) : z=(x:ℂ) := by
  obtain ⟨y,hy,hxy,_⟩ := hc.2.2.1 s x hx hfree
  have him : z.im=0 := by
    by_contra h
    have hH : z∈H := lt_of_le_of_ne hz h.symm
    have hp := hc.1 (show pt z∈half from ⟨z,hH,rfl⟩)
    rw [he,hxy] at hp
    exact N15_6P.realPt_not_half y hp
  have hzreal : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [him])
  have hz0 : z.re≠0 := by
    intro h
    rw [hzreal,h] at he
    exact hfree (he ▸ hc.2.1)
  obtain ⟨t,ht⟩ := ray_exists hz0
  have hfree' : c.chart (realPt z.re)∉c.past.trace := by rw [←show pt z=realPt z.re by rw [hzreal]; rfl,he]; exact hfree
  obtain ⟨y',hy',hzy',_⟩ := hc.2.2.1 t z.re ht hfree'
  have hyy : y'=y := by
    apply N61_1.realPt_injective
    rw [←hzy',←hxy,←show pt z=realPt z.re by rw [hzreal]; rfl,he]
  have hst : t=s := same_ray (hyy ▸ hy') hy
  rw [hst] at ht
  have hdist : |z.re|=|x| := by
    rcases lt_trichotomy |z.re| |x| with h|h|h
    · have hi := (hc.2.2.2 s z.re x ht hx h hfree').2
      rw [hzy',hxy,hyy] at hi
      exact (lt_irrefl _ hi).elim
    · exact h
    · have hi := (hc.2.2.2 s x z.re hx ht h hfree).2
      rw [hzy',hxy,hyy] at hi
      exact (lt_irrefl _ hi).elim
  rw [hzreal,ray_inj_abs ht hx hdist]

/-- If one real ray is selected for an automatic advance, the whole
ray is fresh in the physical original domain. -/
theorem selected_ray_fresh {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c : Outward} {i : BoundaryTurn} (hi : i∈u) (hheight : c.heights k b u)
    (hc : Profile c.state.toCursor) (hw : c.state.w.ordered) (hn : ¬(c.state.turn k i.θ).ready) :
    ∀ x∈(Outward.forward (c.state.turn k i.θ) i.atTie).ray,
      c.state.chart (realPt x)∉c.state.past.trace := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  have hordered : w.ordered := N42_1Angle.turn_ordered hw _
  have hL : 0<L := N42_1ForwardFresh.length_positive hordered s
  intro x hx
  have hx0 : 0<|x| := abs_pos.2 (fun h=>by simp [h,Side.ray] at hx)
  have hd : ∃ d : ℝ,0<d ∧ d<|x| ∧ ENNReal.ofReal d<L := by
    by_cases ht : L=⊤
    · exact ⟨|x|/2,by positivity,by linarith,ht.symm ▸ ENNReal.ofReal_lt_top⟩
    · have hLp : 0<L.toReal := ENNReal.toReal_pos hL.ne' ht
      refine ⟨min (|x|/2) (L.toReal/2),lt_min (by positivity) (by positivity),?_,?_⟩
      · exact (min_le_left _ _).trans_lt (by linarith)
      · rw [←ENNReal.ofReal_toReal ht]
        exact (ENNReal.ofReal_lt_ofReal_iff hLp).2 ((min_le_right _ _).trans_lt (by linarith))
  obtain ⟨d,hd0,hdx,hdL⟩ := hd
  let y := s.sign*d
  have hy : y∈s.ray := by cases s <;> simp [y,Side.ray,Side.sign,hd0]
  have hyabs : |y|=d := by rw [abs_mul,N5_2.ray_abs_sign,abs_of_pos hd0,one_mul]
  have hyfresh := N42_1ForwardFresh.connector_open_fresh hk hi hheight hw hn hy (by rwa [hyabs])
  exact (hc.2.2.2 s y x hy hx (by rwa [hyabs]) hyfresh).1

/-- A positive closed flow update has the same strictly ordered free-ray
profile, using the exact chart and the whole transported new trace. -/
theorem flow_profile {c d : Cursor} (hc : Profile c) {a : Stage}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hchart : d.chart=c.chart∘a.zipChart T)
    (htrace : d.past.trace=c.past.trace∪(c.chart∘pt) '' a.track T) : Profile d := by
  have hz := zipChart_closed hg hW h0 hT hTl
  have hZ (x : ℝ) : a.zipChart T (realPt x)=pt (extendFrom H (a.unzip T) (x:ℂ)) := by
    rw [hz.2.2.2.2.2 (N4_5ZE.realPt_mem_cl x),N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (x:ℂ)∈Hbar)]
    rfl
  have hD (x : ℝ) : d.chart (realPt x)=c.chart (pt (extendFrom H (a.unzip T) (x:ℂ))) := by rw [hchart,Function.comp_apply,hZ]
  have hread (s : Side) (x : ℝ) (hx : x∈s.ray) (hfree : d.chart (realPt x)∉d.past.trace) :
      ∃ y∈s.ray, extendFrom H (a.unzip T) (x:ℂ)=(y:ℂ) ∧
        c.chart (realPt y)∉c.past.trace ∧
        ∃ u,IsForwardSol a.toDrive.realDriver (y:ℂ) T u ∧ u T=(x:ℂ) := by
    have hOff : extendFrom H (a.unzip T) (x:ℂ)∉a.track T := by
      intro h
      apply hfree
      rw [hD,htrace]
      exact Or.inr ⟨_,h,rfl⟩
    obtain ⟨y,hy,hyEq,u,hu,he⟩ := inverse_live hg hW h0 hT hTl hx hOff
    refine ⟨y,hy,hyEq,?_,u,hu,he⟩
    intro h
    apply hfree
    rw [hD,hyEq,htrace]
    exact Or.inl h
  refine ⟨?_,?_,?_,?_⟩
  · rw [hchart]
    apply hc.1.comp
    rintro _ ⟨z,hz',rfl⟩
    rw [hz.2.2.1 z hz']
    exact ⟨_,QuantumZipper.RS.fwdMapInv_mem_H
      (hW.comp continuous_real_toNNReal) (by simpa [Drive.realDriver] using h0) T.coe_nonneg hz',rfl⟩
  · rw [hchart,Function.comp_apply,show realPt 0=pt 0 by rfl,hz.2.2.2.1,htrace]
    exact Or.inr ⟨a.η T,⟨T,⟨bot_le,le_rfl⟩,rfl⟩,rfl⟩
  · intro s x hx hfree
    obtain ⟨y,hy,hyEq,hyfree,u,hu,hux⟩ := hread s x hx hfree
    obtain ⟨p,hp,hyp,hprior⟩ := hc.2.2.1 s y hy hyfree
    refine ⟨p,hp,by rw [hD,hyEq,hyp],?_⟩
    intro z hz hvisit
    rw [htrace] at hvisit
    rcases hvisit with h|⟨v,hv,he⟩
    · exact hprior z hz h
    · by_cases hvpast : c.chart (pt v)∈c.past.trace
      · exact hprior z hz (he ▸ hvpast)
      · have hvH : v∈Hbar := by obtain ⟨r,hr,rfl⟩ := hv; exact N4_6PathTip.eta_mem_Hbar hg r
        have hvim : v.im=0 := by
          by_contra h
          have hp' := hc.1 (show pt v∈half from ⟨v,lt_of_le_of_ne hvH h.symm,rfl⟩)
          exact N15_6P.realPt_not_half z (he ▸ hp')
        have hvreal : v=(v.re:ℂ) := Complex.ext (by simp) (by simp [hvim])
        have hv0 : v.re≠0 := by intro h; apply hvpast; rw [hvreal,h]; exact hc.2.1
        obtain ⟨s',hs'⟩ := ray_exists hv0
        have hvfree : c.chart (realPt v.re)∉c.past.trace := by rwa [←show pt v=realPt v.re by rw [hvreal];rfl]
        obtain ⟨q,hq,hvq,_⟩ := hc.2.2.1 s' v.re hs' hvfree
        have hqz : q=z := N61_1.realPt_injective (by rw [←hvq,←he,hvreal];rfl)
        have hs : s'=s := same_ray (hqz ▸ hq) hz
        rw [hs] at hs'
        have hlt : |v.re| < |y| := alive_beyond_records hg hW h0 hTl hy hs' hu (hvreal ▸ hv)
        have he' := (hc.2.2.2 s v.re y hs' hy hlt hvfree).2
        rw [hvq,hyp,hqz] at he'
        exact he'
  · intro s x x' hx hx' hlt hfree
    obtain ⟨y,hy,y',hy',hyy',hyEq,hyEq',hoff'⟩ := inverse_live_outward hg hW h0 hT hTl hx hx' hlt
      (fun h=>hfree (by rw [hD,htrace];exact Or.inr ⟨_,h,rfl⟩))
    have hyfree : c.chart (realPt y)∉c.past.trace := fun h=>hfree (by rw [hD,hyEq,htrace];exact Or.inl h)
    obtain ⟨hy'free,horder⟩ := hc.2.2.2 s y y' hy hy' hyy' hyfree
    refine ⟨?_,by rw [hD,hyEq,hD,hyEq'];exact horder⟩
    intro h
    rw [hD,hyEq',htrace] at h
    rcases h with h|⟨z,hz,he⟩
    · exact hy'free h
    · have hz' : z∈Hbar := by obtain ⟨r,hr,rfl⟩ := hz;exact N4_6PathTip.eta_mem_Hbar hg r
      have heq := free_fiber hc hy' hy'free hz' he
      exact hoff' (heq ▸ hz)

end IGBlueprint.Lib.N42_1RayProfile

#print axioms IGBlueprint.Lib.N42_1RayProfile.free_fiber
#print axioms IGBlueprint.Lib.N42_1RayProfile.selected_ray_fresh
#print axioms IGBlueprint.Lib.N42_1RayProfile.flow_profile



/-! A finite fresh real connector removes no additional point of the
ambient open half-plane. Hence the physical conditional covariance and
harmonic domain are identical before and after that deterministic read. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped Classical

namespace IGBlueprint.Lib.N42_1ConnectorOpen

open N42_1RayProfile

/-- The closed interval traversed by a finite connector is entirely on
the selected real ray except at the old endpoint. -/
theorem connector_interval_ray {s : Side} {r x : ℝ} (hr : 0≤r)
    (hx : x∈uIcc 0 (s.sign*r)) (h0 : x≠0) : x∈s.ray := by
  cases s
  · rw [uIcc_of_ge (by simp [Side.sign,hr])] at hx
    change 0<(-1:ℝ)*x
    linarith [lt_of_le_of_ne hx.2 h0]
  · rw [uIcc_of_le (by simpa [Side.sign] using hr)] at hx
    change 0<(1:ℝ)*x
    linarith [lt_of_le_of_ne hx.1 h0.symm]

/-- The actual new accumulated trace differs only on the boundary,
including if the old endpoint is an earlier nonzero contact. -/
theorem finite_connector_open {c d : Cursor} (hc : Profile c) (s : Side) {r : ℝ} (hr : 0≤r)
    (hfresh : ∀ x∈s.ray,c.chart (realPt x)∉c.past.trace)
    (hTrace : d.past.trace=c.past.trace∪(c.chart∘realPt) '' uIcc 0 (s.sign*r)) :
    H \ d.past.finiteTrace = H \ c.past.finiteTrace := by
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    refine ⟨hz,fun h=>hn ?_⟩
    change pt z∈d.past.trace
    rw [hTrace]
    exact Or.inl h
  · rintro ⟨hz,hn⟩
    refine ⟨hz,?_⟩
    intro h
    change pt z∈d.past.trace at h
    rw [hTrace] at h
    rcases h with h|⟨x,hx,he⟩
    · exact hn h
    · change c.chart (realPt x)=pt z at he
      by_cases h0 : x=0
      · apply hn
        change pt z∈c.past.trace
        rw [←he,h0]
        exact hc.2.1
      have hxr := connector_interval_ray hr hx h0
      obtain ⟨y,hy,hread,_⟩ := hc.2.2.1 s x hxr (hfresh x hxr)
      have hhalf : c.chart (realPt x)∈half := by rw [he];exact ⟨z,hz,rfl⟩
      rw [hread] at hhalf
      exact N15_6P.realPt_not_half y hhalf

end IGBlueprint.Lib.N42_1ConnectorOpen

#print axioms IGBlueprint.Lib.N42_1ConnectorOpen.finite_connector_open
