import IGBlueprint.Lib.N25_6ClockedTerminalPrefix
import IGBlueprint.Lib.N25_6OpeningFirstHit
import IGBlueprint.Lib.N25_6TerminalCommonField

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped unitInterval NNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N4_3Rep

/-- For a selected compact opening, the first edge hit is exactly the
physical clock read at the chosen finite-chart prefix. The tested
curve's image under the matched launch is the canonical prefix. -/
theorem terminal_opening_prefix {γ ψ : ℝ→Sph}
    (hγ : ContinuousOn γ unitInterval) (hγi : InjOn γ unitInterval)
    {u : ℝ} (hu : u∈Ioo 0 1) {clock : ℝ→ℝ} {s : ℝ}
    (hc : ContinuousOn clock (Icc 0 u)) (hcm : StrictMonoOn clock (Icc 0 u)) (h0 : clock 0=s)
    {U : Window} {e : ExitPair U} {o : Opening} {N : Nest} {B : Launch}
    (hN : N.valid) (hB : B.valid N) (p : Seed)
    (hψ : ∀ v∈Icc 0 u,ψ v=pt (o.inv ((e.1.inward s).tip ((clock v-s).toNNReal))))
    (hCap : MapsTo ψ (Icc 0 u) (closure (onSphere N.inner.inside)))
    (hBefore : ∀ v∈Ico 0 u,ψ v∉N.inner.edge.trace) (hHit : ψ u∈N.inner.edge.trace)
    (hRead : ∀ v∈Icc 0 u,B.embed (ψ v)=γ v)
    (hTip : ContinuousOn (e.1.inward s).tip (Icc 0 (clock u-s).toNNReal))
    (hPole : ∀ t∈Icc 0 (clock u-s).toNNReal,(e.1.inward s).tip t≠o.poleImage) :
    let c:=Curve.ofFun γ
    let v:=Phi (N5_2.rawOf γ) ⟨u,hu.1.le,hu.2.le⟩
    ((o.fromExit N p s e).1).map B.embed=c.part 0 v := by
  intro c v
  have hT : 0<clock u-s:=by
    rw [←h0]
    exact sub_pos.2 (hcm ⟨le_rfl,hu.1.le⟩ ⟨hu.1.le,le_rfl⟩ hu.1)
  let T:=(clock u-s).toNNReal
  have hTcoe : (T:ℝ)=clock u-s:=Real.coe_toNNReal _ hT.le
  have hTpos : 0<T:=NNReal.coe_pos.1 (by rw [hTcoe];exact hT)
  have hsurj (t:ℝ≥0) (ht:t≤T) : ∃ w∈Icc 0 u,(clock w-s).toNNReal=t := by
    have hst : s≤ s+(t:ℝ):=le_add_of_nonneg_right t.2
    have htu : s+(t:ℝ)≤ clock u:=by linarith [NNReal.coe_le_coe.2 ht,hTcoe]
    obtain ⟨w,hw,he⟩:=intermediate_value_Icc hu.1.le hc (show s+(t:ℝ)∈Icc (clock 0) (clock u) by rw [h0];exact ⟨hst,htu⟩)
    exact ⟨w,hw,by rw [he,add_sub_cancel_left,Real.toNNReal_coe]⟩
  have hhit : pt (o.inv ((e.1.inward s).tip T))∈N.inner.edge.trace:=by rw [←hψ u ⟨hu.1.le,le_rfl⟩];exact hHit
  have hprev (t:ℝ≥0) (ht:t<T) : pt (o.inv ((e.1.inward s).tip t))∉N.inner.edge.trace := by
    obtain ⟨w,hw,he⟩:=hsurj t ht.le
    have hwu : w<u:=lt_of_le_of_ne hw.2 (fun h=>ht.ne (by subst w;exact he.symm))
    rw [←he,←hψ w hw]
    exact hBefore w ⟨hw.1,hwu⟩
  have hτ : o.exitClock N (e.1.inward s)=T:=by
    unfold Opening.exitClock
    exact le_antisymm (csInf_le ⟨0,fun _ _=>zero_le⟩ hhit)
      (le_csInf ⟨T,hhit⟩ (fun t ht=>le_of_not_gt (fun h=>hprev t h ht)))
  let C (w:ℝ):=pt (o.inv ((e.1.inward s).tip (((T:ℝ)*w).toNNReal)))
  have hClock : MapsTo (fun w:ℝ=>((T:ℝ)*w).toNNReal) unitInterval (Icc 0 T) := by
    intro w hw
    refine ⟨zero_le,?_⟩
    apply NNReal.coe_le_coe.1
    dsimp only
    rw [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg T) hw.1)]
    exact mul_le_of_le_one_right T.2 hw.2
  have hCc : ContinuousOn C unitInterval := by
    let f:=fun t:ℝ≥0=>o.inv ((e.1.inward s).tip t)
    have hInv : ContinuousOn o.inv {z:ℂ | z≠o.poleImage} := by
      intro z hz
      unfold Opening.inv
      exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hz) |>.continuousWithinAt
    have hfc : ContinuousOn f (Icc 0 T) := hInv.comp hTip hPole
    exact OnePoint.continuous_coe.comp_continuousOn (hfc.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousOn hClock)
  have hCK : MapsTo C unitInterval (closure (onSphere N.outer.inside)) := by
    intro w hw
    obtain ⟨t,ht,he⟩:=hsurj _ (hClock hw).2
    have hK:=hCap ht
    change C w∈_
    rw [show C w=ψ t by dsimp [C];rw [hψ t ht,he]]
    exact closure_mono (image_mono (N4_1.inner_subset_outer hN)) hK
  have hcomp (w:ℝ) (hw:w∈unitInterval) :
      γ (u*w)=B.embed (C ((clock (u*w)-s)/(T:ℝ))) := by
    have hwu : u*w∈Icc 0 u:=⟨mul_nonneg hu.1.le hw.1,mul_le_of_le_one_right hu.1.le hw.2⟩
    have he : (T:ℝ)*((clock (u*w)-s)/(T:ℝ))=clock (u*w)-s:=by field_simp [NNReal.coe_ne_zero.2 hTpos.ne']
    rw [←hRead _ hwu]
    dsimp [C]
    rw [he,hψ _ hwu]
  have hh:=mapped_tail_prefix_eq hγ hγi hu hCc isClosed_closure.isCompact hCK hB.2.2.1
    (hT:=NNReal.coe_pos.2 hTpos) h0 (by linarith [hTcoe]) hc hcm.monotoneOn hcomp
  change (o.toEdge N (e.1.inward s)).map B.embed=_
  unfold Opening.toEdge
  rw [hτ]
  exact hh

end IGBlueprint.Lib.N25_6
