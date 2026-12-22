import IGBlueprint.Lib.N25_6SlitComposedBanks
import IGBlueprint.Lib.N25_6AimedSlitArc
import IGBlueprint.Lib.N25_6HydroAnchor

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE ConformalImage

/-- The slit inverse gives a genuine later local-collar chart whose
transition is the canonical Loewner map with one real translation.
The old positive anchor is tracked as an actual reflected point. -/
theorem slit_stage_chart {F : SphereMap} {p : Sph} {x S t : ℝ}
    (hChord : ChordChart F (F '' half) p (realPt x)) (hUpper : F '' half⊆half)
    (hS : 0<S) {γ : ℝ→ℂ}
    (hc : ContinuousOn γ (Icc 0 S)) (hi : InjOn γ (Icc 0 S))
    (h0 : γ 0=0) (hH : MapsTo γ (Ioc 0 S) H) (ht : 0<t) (htS : t<S)
    {K K' : Region} {l R r : ℝ} (hl : l<0) (hR : 0<R) (hRr : R<r)
    (hOld : ∀ u∈Icc l r,F (realPt u)∈K)
    (hNew : K ∪ (F '' (pt '' (γ '' Ioc 0 t)))⊆K')
    (hRec : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v) :
    ∃ W : ℝ→ℝ,Continuous W∧W 0=0∧∃ T>0,∃ c : ℝ,∃ F' : SphereMap,
      fwdHull W T=γ '' Ioc 0 t∧
      ChordChart F' (F' '' half) (F (pt (γ t))) (realPt x)∧
      F' '' half=F '' (pt '' (H\fwdHull W T))∧
      (∀ᶠ u in 𝓝 (0:ℝ),F' (realPt u)∈K')∧
      (∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F' (exchange (realPt u))=realPt v)∧
      EqOn (localCoord F) (fun w=>localCoord F' (fwdMap W T w+(c:ℂ))) (H\fwdHull W T)∧
      Tendsto (fun u=>fwdMap W T (γ u)+(c:ℂ)) (𝓝[>] t) (𝓝 0)∧
      ∃ d>0,Disjoint (ball (R:ℂ) d) (fwdHull W T)∧
        let R':=(reflectMapOut (mapOut (fwdHull W T)) (R:ℂ)).re+c-W T
        0<R'∧F' (realPt R')=F (realPt R)∧
          ∃ l' r',l'<0∧R'<r'∧∀ u∈Ioo l' r',F' (realPt u)∈K' := by
  obtain ⟨W,hW,hW0,σ,hσ0,hσm,hσc,hσ⟩:=exists_simple_slit_driver hS hc hi h0 hH
  let T:=σ t
  have hT : 0<T:=by rw [←hσ0];exact hσm ⟨le_rfl,hS.le⟩ ⟨ht.le,htS.le⟩ ht
  let A:=γ '' Ioc 0 t
  have hA : fwdHull W T=A:=hσ t ⟨ht.le,htS.le⟩
  let k:=mapOut A
  obtain ⟨G,U,hG1,hG2,hGd,hGi,hGc,hGB,⟨M,hM⟩,hTip,hGU⟩:=
    simple_slit_inverse hc hi h0 hH ht htS
  have hE : IsHPHull A:=hA ▸ isHPHull_fwdHull hW hT.le
  have hk:=ConformalImage.isMapOut_mapOut hE
  have hK : IsCompact (γ '' Icc 0 t):=isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_right htS.le))
  obtain ⟨B,hB⟩:=hK.isBounded.subset_closedBall (0:ℂ)
  have hAB : A⊆closedBall (0:ℂ) B := (image_mono Ioc_subset_Icc_self).trans hB
  have hProtect (u:ℝ) (hu:u≠0) : ∃ d>0,Disjoint (ball (u:ℂ) d) A := by
    obtain ⟨d,hd,hD⟩:=slit_prefix_protected ht.le (hc.mono (Icc_subset_Icc_right htS.le))
      h0 (hH.mono_left (Ioc_subset_Ioc_right htS.le)) hu
    exact ⟨d,hd,hD.mono_right (image_mono Ioc_subset_Icc_self)⟩
  have hGH : MapsTo G Hbar Hbar := by
    intro w hw
    rcases (show 0≤w.im from hw).eq_or_lt with he|he
    · have h:=hGB ⟨hw,fun hh=>(show 0<w.im from hh).ne he⟩
      rw [←closure_H]
      exact closure_mono diff_subset (frontier_subset_closure h)
    · exact le_of_lt (show 0<(G w).im from (hG1 w he).1.1)
  obtain ⟨L,hLc,hLp,hLcl,hLe⟩:=slit_sphere_inverse hGc hM (c:=U) hGH
  let F' : SphereMap:=F ∘ L
  let J (w:ℂ):=G (w+(U:ℂ))
  have hShift : MapsTo (fun w:ℂ=>w+(U:ℂ)) H H := fun w hw=>by change 0<(w+(U:ℂ)).im;simpa using (show 0<w.im from hw)
  have hJm : MapsTo J H H:=fun w hw=>(hG1 _ (hShift hw)).1.1
  have hJi : InjOn J H:=fun w hw v hv h=>add_right_cancel (hGi (hShift hw) (hShift hv) h)
  have hJd : DifferentiableOn ℂ J H:=hGd.comp (differentiableOn_id.add_const _) hShift
  have hL0 : F (L (pt 0))=F (pt (γ t)):=by
    rw [hLe 0 (by simp [Hbar]),zero_add,hGU]
  have hC' := slit_chord_chart hChord hUpper hLc hLcl hLp hL0 hJm hJi hJd
    (fun w hw=>hLe w (le_of_lt (show 0<w.im from hw)))
  have hLImage : L '' half=pt '' (H\A) := by
    ext y
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      rw [hLe w (le_of_lt (show 0<w.im from hw))]
      exact ⟨J w,(hG1 _ (hShift hw)).1,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      let v:=k w-(U:ℂ)
      have hv : v∈H:=by
        change 0<(k w-(U:ℂ)).im
        rw [sub_im,ofReal_im,sub_zero]
        exact hk.1.2.mapsTo hw
      refine ⟨pt v,N1_1.pt_mem_half_iff.2 hv,?_⟩
      rw [hLe v (le_of_lt (show 0<v.im from hv))]
      dsimp [v]
      rw [sub_add_cancel,hG2 w hw]
  have hFImage : F' '' half=F '' (pt '' (H\A)) := by
    change (F ∘ L) '' half=_
    rw [image_comp,hLImage]
  have hBracket := slit_real_bank_bracket hE hk hGc hG1 hG2 hGB
    (hl.trans (hR.trans hRr)) (hGU.symm ▸ hH ⟨ht,htS.le⟩)
    (fun u hu=>hProtect u (fun h0=>by rcases hu with h1|h1 <;> rw [h0] at h1 <;> linarith)) hAB
  let a:=(reflectMapOut k (l:ℂ)).re
  let b:=(reflectMapOut k (r:ℂ)).re
  obtain ⟨haU,hUb,hGBank,hLeft,hRight⟩:=hBracket
  obtain ⟨hOldAll,hOldEv⟩:=slit_composed_old_bank hLe ⟨haU,hUb⟩ hGBank hOld hNew
  have hRec' := slit_composed_receiving_bank hLe hLp ⟨x,hChord.2.2⟩ hRec
    (fun y hy=>let ⟨v,_,he⟩:=hLeft y hy;⟨v,he⟩)
    (fun y hy=>let ⟨v,_,he⟩:=hRight y hy;⟨v,he⟩) hM
  have hMap : EqOn k (fun w=>fwdMap W T w+(W T:ℂ)) (H\A) := by
    change EqOn (mapOut A) (fun w=>fwdMap W T w+(W T:ℂ)) (H\A)
    rw [←hA]
    exact IsMapOut.eqOn (isHPHull_fwdHull hW hT.le) (ConformalImage.isMapOut_mapOut (isHPHull_fwdHull hW hT.le))
      (isMapOut_fwdMap hW hW0 hT.le)
  let c:=W T-U
  have hTransition : EqOn (localCoord F) (fun w=>localCoord F' (fwdMap W T w+(c:ℂ))) (H\A) := by
    intro w hw
    have hh : fwdMap W T w+(c:ℂ)=k w-(U:ℂ) := by rw [hMap hw];dsimp [c];push_cast;ring
    have hH' : k w-(U:ℂ)∈H:=by
      change 0<(k w-(U:ℂ)).im
      rw [sub_im,ofReal_im,sub_zero]
      exact hk.1.2.mapsTo hw
    beta_reduce
    rw [hh]
    change value (F (pt w))=value (F (L (pt (k w-(U:ℂ)))))
    rw [hLe _ (le_of_lt (show 0<(k w-(U:ℂ)).im from hH')),sub_add_cancel,hG2 w hw]
  have hTip' : Tendsto (fun u=>fwdMap W T (γ u)+(c:ℂ)) (𝓝[>] t) (𝓝 0) := by
    refine (by simpa using hTip.sub_const (U:ℂ) : Tendsto (fun u=>k (γ u)-(U:ℂ)) _ _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT htS] with u hu
    have huA : γ u∈H\A := by
      refine ⟨hH ⟨ht.trans hu.1,hu.2.le⟩,?_⟩
      rintro ⟨v,hv,he⟩
      exact (not_le_of_gt hu.1) (hi ⟨hv.1.le,hv.2.trans htS.le⟩ ⟨(ht.trans hu.1).le,hu.2.le⟩ he ▸ hv.2)
    rw [hMap huA]
    dsimp [c]
    push_cast
    ring
  obtain ⟨d,hd,hD⟩:=hProtect R hR.ne'
  have hBR:=slit_real_bank_bracket hE hk hGc hG1 hG2 hGB
    (hl.trans hR) (hGU.symm ▸ hH ⟨ht,htS.le⟩)
    (fun u hu=>hProtect u (fun h0=>by rcases hu with h1|h1 <;> rw [h0] at h1 <;> linarith)) hAB
  have hV:=protected_inverse_value hE hk hGc hG2 hd hD
  have hReal : reflectMapOut k (R:ℂ)=((reflectMapOut k (R:ℂ)).re:ℂ) :=
    Complex.ext rfl (by simpa using (N4_1.reflectMapOut_protected hE hk hd hD).2.2.2.2 _ (mem_ball_self (half_pos hd)) (by simp))
  let R':=(reflectMapOut k (R:ℂ)).re-U
  have hR' : 0<R':=sub_pos.2 hBR.2.1
  have hR'b : R'<b-U := sub_lt_sub_right
    (protected_real_ray_order hE hk (convex_Ici R)
      (fun u hu=>hProtect u (ne_of_gt (hR.trans_le hu))) self_mem_Ici hRr.le hRr) _
  have hFanchor : F' (realPt R')=F (realPt R) := by
    change F (L (pt (R':ℂ)))=_
    rw [hLe _ (by simp [Hbar])]
    have hEq : (R':ℂ)+(U:ℂ)=reflectMapOut k (R:ℂ) := by rw [hReal];dsimp [R'];push_cast;ring
    rw [hEq,hV]
    rfl
  refine ⟨W,hW,hW0,T,hT,c,F',hA,hC',hA.symm ▸ hFImage,hOldEv,hRec',
    hA.symm ▸ hTransition,hTip',d,hd,hA.symm ▸ hD,?_⟩
  have hR'e : (reflectMapOut (mapOut (fwdHull W T)) (R:ℂ)).re+c-W T=R' := by rw [hA];dsimp [k,c,R'];ring
  rw [hR'e]
  exact ⟨hR',hFanchor,a-U,b-U,sub_neg.2 haU,hR'b,fun u hu=>hOldAll u (Ioo_subset_Icc_self hu)⟩

end IGBlueprint.Lib.N25_6
