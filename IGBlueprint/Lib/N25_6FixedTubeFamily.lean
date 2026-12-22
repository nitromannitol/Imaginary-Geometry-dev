import IGBlueprint.Lib.N25_6TerminalTubeChart
import IGBlueprint.Lib.N25_6CountableTubeCover

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N21_3

/-- An eligible tube is fixed by the earlier history and receiver.
Its reciprocal chart has both genuine endpoint collars. -/
structure TerminalTube (e : PlaneRay) (s : ℝ) (z : ℂ) (x : ℝ) where
  G : SphereMap
  F : SphereMap
  V : Set ℂ
  physical : F=translate z∘e.inv s∘G
  continuous : ContinuousOn G (closure half)
  injective : InjOn G (closure half)
  closureImage : G '' closure half=pt '' closure V
  conformal : SupercriticalConformalCovariance.IsConformalBijection (localCoord G) H V
  launch : G (pt 0)=pt (cis (-e.U s))
  receive : G pole=pt (e.jCoord s ((x:ℂ)-z))
  punctured : V⊆puncDisc
  openV : IsOpen V
  chord : ChordChart F (F '' half) (pt (e.η s+z)) (realPt x)
  upper : F '' half⊆half\(translate z '' (pt '' e.trace s))
  oldBank : ∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈translate z '' (pt '' e.trace s)
  receiveBank : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v
  roundBank : ∀ᶠ u:ℝ in 𝓝 (0:ℝ),‖localCoord G (u:ℂ)‖=1
  physicalCoord : ∀ w∈H,localCoord F w=chart (e.inv s) (localCoord G w)+z
  relativeLaunch : ∃ d>0,ball (cis (-e.U s)) d∩ball 0 1⊆V
  relativeReceive : ∃ d>0,ball (e.jCoord s ((x:ℂ)-z)) d∩
    {w | w∈puncDisc∧ -z.im<(chart (e.inv s) w).im}⊆V

/-- For a fixed earlier history the eligible reciprocal tubes have a
countable subfamily covering every genuine fresh crossing to x. -/
theorem fixed_tube_family {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hFront : ∀ w∈e.trace s,-z.im<w.im)
    (hTrace : IsClosed (pt '' e.trace s))
    (hTip : e.inv s (pt (cis (-e.U s)))=pt (e.η s)) :
    ∃ tubes : N21_1Pair.DiskBasisIndex→Option (TerminalTube e s z x),
      ∀ η : ℝ→ℂ,ContinuousOn η (Icc 0 1)→InjOn η (Icc 0 1)→
      η 0=e.η s→η 1+z=(x:ℂ)→
      MapsTo η (Ioc 0 1) (e.exterior s)→
      (∀ t∈Ioo 0 1,-z.im<(η t).im)→
      Tendsto (e.jCoord s∘η) (𝓝[>] (0:ℝ)) (𝓝 (cis (-e.U s)))→
      ∃ i T,tubes i=some T∧∀ t∈Ioo 0 1,e.jCoord s (η t)∈T.V := by
  let W : Set ℂ:={w | w∈puncDisc∧ -z.im<(chart (e.inv s) w).im}
  obtain ⟨tubes,_,hcover⟩:=countable_relative_tubes (V:=W)
    (fun T : TerminalTube e s z x=>T.V) (fun _=>True)
  refine ⟨tubes,?_⟩
  intro η hηc hηi hη₀ hη₁ hηExt hηH hLaunch
  let p:=cis (-e.U s)
  have hp : ‖p‖=1:=by
    change ‖cis (-e.U s)‖=1
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I _
  have hηim : (η 1).im= -z.im:=by
    have hh:=congrArg Complex.im hη₁; simp at hh;linarith
  have hηx : η 1=(x:ℂ)-z:=by rw [←hη₁,add_sub_cancel_right]
  obtain ⟨G,F,V,hFG,hGc,hGi,hGcl,hG,hG₀,hG₁,hV,hVo,hF,hFA,hBank₀,hBank₁,hRound,hTail,hFcoord,hCol₀,hCol₁⟩:=
    exists_terminal_tube_chart he hFront hTrace hp hηc hηi hηExt hηH hη₁
      (hη₀.symm ▸ hTip) hLaunch
  let T : TerminalTube e s z x := ⟨G,F,V,hFG,hGc,hGi,hGcl,hG,hG₀,
    by simpa [hηx] using hG₁,hV,hVo,
    by simpa [hη₀] using hF,hFA,hBank₀,hBank₁,hRound,hFcoord,hCol₀,
    by simpa [hηx] using hCol₁⟩
  have hVtail (t:ℝ) (ht:t∈Ioo 0 1) : e.jCoord s (η t)∈V := by
    obtain ⟨w,hw,hwe⟩:=hTail t ht
    obtain ⟨v,hv,rfl⟩:=hw
    have hwe' := congrArg value hwe
    have hC := hFcoord v hv
    have heq : chart (e.inv s) (localCoord G v)=η t := by
      change localCoord F v=η t+z at hwe'
      rw [hC,add_right_cancel_iff] at hwe'
      exact hwe'
    rw [←heq,jCoord_chart he (hV (hG.2.mapsTo hv))]
    exact hG.2.mapsTo hv
  obtain ⟨D,_,_,_,_,hD⟩:=reciprocal_obstacle he (lowerHemisphere_compact (-z.im))
    (lowerHemisphere_connected (-z.im)) (lowerHemisphere_exterior hFront)
    (pole_mem_lowerHemisphere (-z.im))
  let v (t:ℝ):=if t=0 then p else e.jCoord s (η t)
  obtain ⟨hvc,_,hv₀,hv₁,_,_,_,_⟩:=reciprocal_crosscut he hp hηc hηi hηExt hηH hηim hLaunch hD
  let K:=v '' Icc (0:ℝ) 1
  have hK : IsCompact K:=isCompact_Icc.image_of_continuousOn hvc
  obtain ⟨r₀,hr₀,hR₀⟩:=hCol₀
  obtain ⟨r₁,hr₁,hR₁⟩:=hCol₁
  let O:=V∪ball p r₀∪ball (e.jCoord s (η 1)) r₁
  have hO : IsOpen O:=(hVo.union isOpen_ball).union isOpen_ball
  have hKO : K⊆O := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with h0|h0
    · rw [←h0,show v 0=p from hv₀];exact Or.inl (Or.inr (mem_ball_self hr₀))
    rcases ht.2.eq_or_lt with h1|h1
    · rw [h1,show v 1=e.jCoord s (η 1) from hv₁];exact Or.inr (mem_ball_self hr₁)
    · exact Or.inl (Or.inl (by simpa [v,h0.ne'] using hVtail t ⟨h0,h1⟩))
  have hOW : O∩W⊆T.V := by
    rintro y ⟨(h|h)|h,hW⟩
    · exact h
    · exact hR₀ ⟨h,hW.1.1⟩
    · exact hR₁ ⟨h,hW⟩
  obtain ⟨i,T',hi,hTV⟩:=hcover K hK ⟨T,O,trivial,hO,hKO,hOW⟩
  refine ⟨i,T',hi,fun t ht=>?_⟩
  apply hTV
  refine ⟨⟨t,Ioo_subset_Icc_self ht,by simp [v,ht.1.ne']⟩,
    jCoord_mem he (hηExt ⟨ht.1,ht.2.le⟩),?_⟩
  rw [chart_jCoord he (hηExt ⟨ht.1,ht.2.le⟩)]
  exact hηH t ht

end IGBlueprint.Lib.N25_6
