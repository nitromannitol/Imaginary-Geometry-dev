import IGBlueprint.Lib.N2_8
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N42_1ClosedBoundary
import IGBlueprint.Lib.N42_1Connector
import IGBlueprint.Lib.N42_1ForwardGeometry
import IGBlueprint.Lib.N42_1NewBank
import IGBlueprint.Lib.N42_1SurvivingRead
import IGBlueprint.S42Continuation
import InteractingSLE.Spec.Restart.FlowStopIdentLLCut
import InteractingSLE.Spec.Sec2.T2426Cert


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
    (hvisit : (y:ℂ)∈a.track T) : |y|<|x| := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0=0 := by simpa [W,Drive.realDriver] using h0
  by_contra hle
  have habs : |x|≤|y| := le_of_not_gt hle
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
    (hxy : |x|<|y|) : s.sign*(u T).re < s.sign*(v T).re := by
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
    {s : Side} {x x' : ℝ} (hx : x∈s.ray) (hx' : x'∈s.ray) (hlt : |x|<|x'|)
    (hoff : extendFrom H (a.unzip T) (x:ℂ)∉a.track T) :
    ∃ y∈s.ray, ∃ y'∈s.ray, |y|<|y'| ∧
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
  have horder : |y|<|y'| := by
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
