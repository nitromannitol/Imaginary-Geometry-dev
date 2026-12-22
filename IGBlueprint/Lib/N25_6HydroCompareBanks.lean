import IGBlueprint.Lib.N25_6HydroAnchor
import IGBlueprint.Lib.N25_6PositiveBankPin

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE ConformalImage

/-- The two normalized pole-chart lifts agree under the slit
transition by comparing their actual positive old-bank reads. The
canonical hydrodynamic logarithm fixes the exact receiving turn. -/
theorem hydro_compare_banks {e : PlaneRay} (he : e.generated) {s t : ℝ} (hst : s<t)
    {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0) {T : ℝ} (hT : 0≤T)
    {F F' : ℂ→ℂ} {c : ℝ} {ζ : ℂ}
    {α α' δ δ' θ θ' : ℂ→ℝ}
    (hF : DifferentiableOn ℂ F H) (hF' : DifferentiableOn ℂ F' H)
    (hα : Lift H F α) (hα' : Lift H F' α')
    (hForm : EqOn α (fun w=>exteriorPhase e s (F w-ζ)-2*δ w+θ w) H)
    (hForm' : EqOn α' (fun w=>exteriorPhase e t (F' w-ζ)-2*δ' w+θ' w) H)
    (hComp : EqOn F (fun w=>F' (fwdMap W T w+(c:ℂ))) (H\fwdHull W T))
    {q : ℝ→ℝ} (hgap : ∀ u∈Icc s t,q u+e.U u∈Ioo 0 fullTurn)
    {R d : ℝ} (hR : 0<R) (hd : 0<d)
    (hProtect : Disjoint (ball (R:ℂ) d) (fwdHull W T))
    (hR' : 0<(reflectMapOut (mapOut (fwdHull W T)) (R:ℂ)).re+c-W T)
    (hE : ∀ u∈Icc s t,∀ᶠ w in 𝓝[H] (R:ℂ),F w-ζ∈e.exterior u)
    (hJ : ∀ u∈Icc s t,Tendsto (fun w=>e.jCoord u (F w-ζ))
      (𝓝[H] (R:ℂ)) (𝓝[D] (cis (q u))))
    (hOld : let g:=fun w=>e.jCoord s (F w-ζ)
      InjOn g H∧MapsTo g H (ball 0 1)∧ContinuousOn δ H∧
      (∀ w∈H,ArgOf (δ w) (g w))∧Lift H g θ∧
      Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 (-e.U s))∧
      Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (-e.U s+Real.pi/2))∧
      ∀ a∈Icc 0 R,∃ r>0,∃ G : ℂ→ℂ,
        DifferentiableOn ℂ G (ball (a:ℂ) r)∧EqOn G g (ball (a:ℂ) r∩H)∧
        (∀ w∈ball (a:ℂ) r,w.im=0→‖G w‖=1))
    (hNew : let g:=fun w=>e.jCoord t (F' w-ζ)
      let R':=(reflectMapOut (mapOut (fwdHull W T)) (R:ℂ)).re+c-W T
      InjOn g H∧MapsTo g H (ball 0 1)∧ContinuousOn δ' H∧
      (∀ w∈H,ArgOf (δ' w) (g w))∧Lift H g θ'∧
      Tendsto δ' (𝓝[H] (0:ℂ)) (𝓝 (-e.U t))∧
      Tendsto θ' (𝓝[H] (0:ℂ)) (𝓝 (-e.U t+Real.pi/2))∧
      ∀ a∈Icc 0 R',∃ r>0,∃ G : ℂ→ℂ,
        DifferentiableOn ℂ G (ball (a:ℂ) r)∧EqOn G g (ball (a:ℂ) r∩H)∧
        (∀ w∈ball (a:ℂ) r,w.im=0→‖G w‖=1)) :
    EqOn α (fun w=>α' (fwdMap W T w+(c:ℂ))+(logDerivFwd W T w).im)
      (H\fwdHull W T) := by
  let A:=H\fwdHull W T
  let h (w:ℂ):=fwdMap W T w+(c:ℂ)
  let b (w:ℂ):=(logDerivFwd W T w).im
  let R':=(reflectMapOut (mapOut (fwdHull W T)) (R:ℂ)).re+c-W T
  let L:=𝓝[H] (R:ℂ)
  have hs : s∈Icc s t:=⟨le_rfl,hst.le⟩
  have ht : t∈Icc s t:=⟨hst.le,le_rfl⟩
  haveI : NeBot L:=mem_closure_iff_nhdsWithin_neBot.1 (by change (R:ℂ)∈closure {z:ℂ | 0<z.im};rw [Complex.closure_setOf_lt_im];simp)
  obtain ⟨hLA,hhL,hbL⟩:=hydro_anchor_limit hW hW0 hT (c:=c) hd hProtect
  have hh : DifferentiableOn ℂ h A := (FwdHolo.differentiableOn_fwdMap hW hT).add_const _
  have hhH : MapsTo h A H := fun w hw=>by
    change 0<(fwdMap W T w+(c:ℂ)).im
    simpa using Ito.im_fwdMap_pos hW hT hw ⟨hT,le_rfl⟩
  have hb : Lift A h b := by
    have hLift:=slit_hydrodynamic_lift hW hT
    exact ⟨hLift.1,fun w hw=>by
      rw [show deriv h w=deriv (fwdMap W T) w from
        ((FwdHolo.differentiableOn_fwdMap hW hT).differentiableAt
          ((FwdHolo.isOpen_compl_fwdHull hW hT).mem_nhds hw)).hasDerivAt.add_const _ |>.deriv]
      exact hLift.2 w hw⟩
  obtain ⟨hi,hm,hδc,hδa,hθ,hδ0,hθ0,hRefl⟩:=hOld
  obtain ⟨hi',hm',hδc',hδa',hθ',hδ0',hθ0',hRefl'⟩:=hNew
  have hsGap : q s-(-e.U s)∈Ioo 0 fullTurn := by simpa using hgap s hs
  obtain ⟨hδs,hθs⟩:=normalized_bank_anchor hR hi hm hδc hδa hθ hδ0 hθ0 hRefl hsGap
    ((hJ s hs).mono_right nhdsWithin_le_nhds)
  obtain ⟨r,hr,G,hG,hGe,hGr⟩:=hRefl' 0 ⟨le_rfl,hR'.le⟩
  have hpos:=launch_argument_positive hr hi' hm' (by simpa using hG)
    (by simpa using hGe) (by simpa using hGr) hδc' hδa' hθ' hδ0'
  obtain ⟨q',hq',hδt,hθt⟩:=absolute_right_bank_read hi' hm' hR' hδc' hδa' hθ' hδ0' hθ0' hRefl' hpos
  have htGap : q t-(-e.U t)∈Ioo 0 fullTurn := by simpa using hgap t ht
  have hgL : Tendsto (fun w=>e.jCoord t (F' (h w)-ζ)) L (𝓝 (cis (q t))) := by
    refine ((hJ t ht).mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hLA] with w hw
    rw [hComp hw]
  have hqEq := positive_bank_pin hq' htGap (hδt.comp hhL) hgL
    ((show ∀ᶠ w in L,w∈QuantumZipper.H\fwdHull W T from hLA).mono fun w hw=>hδa' _ (hhH hw))
  rw [hqEq] at hδt hθt
  exact later_cut_anchor_compare he hst hgap
    (RS.isPreconnected_compl_fwdHull hW hW0 hT) (FwdHolo.isOpen_compl_fwdHull hW hT)
    diff_subset hF hF' hh hhH hComp hα hα' hb hForm hForm' hLA hE hJ hδs
    (hδt.comp hhL) hθs (hθt.comp hhL) hbL

end IGBlueprint.Lib.N25_6
