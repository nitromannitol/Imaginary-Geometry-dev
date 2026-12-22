import IGBlueprint.Lib.N25_6ReciprocalTube
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N25_6TubeBankIntervals

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open QuantumZipper.CA (cayley cayleyInv)
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N21_3
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.WangWu (jordanIn)

/-- Convert the actual image half-collar at the original circle into
a relative ball in the full disk. -/
theorem circle_collar_ball {p : ℂ} (hp : ‖p‖=1) {V : Set ℂ}
    (hCol : ∃ d>0,(fun z=> -p*cayley z) '' (ball (0:ℂ) d∩H)⊆V) :
    ∃ d>0,ball p d∩ball 0 1⊆V := by
  obtain ⟨d,hd,hsub⟩:=hCol
  obtain ⟨r,hr,_,_,_,_,_,_,hJP,hPH,hPc,hP0⟩ :=
    circle_slit_collar (A:=∅) isCompact_empty (empty_subset _) hp
  let P := fun w=>cayleyInv ((-p)⁻¹*w)
  have hNear : ∀ᶠ w in 𝓝 p,P w∈ball 0 d :=
    hPc.eventually (by rw [hP0];exact ball_mem_nhds _ hd)
  obtain ⟨ε,hε,hεP⟩:=Metric.eventually_nhds_iff.1 hNear
  exact ⟨ε,hε,fun w hw=>hsub ⟨P w,⟨hεP hw.1,hPH hw.2⟩,hJP w hw.2⟩⟩

/-- The receiver half-collar gives a relative full neighborhood on
the upper side of the physical receiving line. -/
theorem receiver_collar_ball {e : PlaneRay} {s a : ℝ} {x : ℂ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hx : x.im=a)
    (hxExt : x∈e.exterior s) {V : Set ℂ}
    (hCol : ∃ d>0,(fun z=>e.jCoord s (x+z)) '' (ball (0:ℂ) d∩H)⊆V) :
    ∃ d>0,ball (e.jCoord s x) d∩{w | w∈puncDisc∧a<(chart (e.inv s) w).im}⊆V := by
  obtain ⟨d,hd,hsub⟩:=hCol
  let P := fun w=>chart (e.inv s) w-x
  have hP0 : P (e.jCoord s x)=0 := by simp [P,chart_jCoord hf hxExt]
  have hPc : ContinuousAt P (e.jCoord s x) :=
    ((isConformalBijection_chart hf).1.continuousOn.continuousAt
      (puncDisc.isOpen.mem_nhds (jCoord_mem hf hxExt))).sub_const x
  obtain ⟨ε,hε,hεP⟩:=Metric.eventually_nhds_iff.1
    (hPc.eventually (by rw [hP0];exact ball_mem_nhds _ hd))
  refine ⟨ε,hε,fun w hw=>hsub ⟨P w,⟨hεP hw.1,?_⟩,?_⟩⟩
  · change 0<(chart (e.inv s) w-x).im;rw [sub_im,hx];exact sub_pos.2 hw.2.2
  · change e.jCoord s (x+(chart (e.inv s) w-x))=w
    rw [show x+(chart (e.inv s) w-x)=chart (e.inv s) w by ring,jCoord_chart hf hw.2.1]

/-- The reciprocal tube produces the physical chord chart with actual
old and receiving bank intervals, the entire strict fresh tail and
the reciprocal chart normalization. -/
theorem exists_terminal_tube_chart {e : PlaneRay} {s : ℝ} {z : ℂ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hFront : ∀ w∈e.trace s,-z.im<w.im)
    (hTrace : IsClosed (pt '' e.trace s))
    {η : ℝ→ℂ} {p : ℂ} (hp : ‖p‖=1)
    (hηc : ContinuousOn η (Icc 0 1)) (hηi : InjOn η (Icc 0 1))
    (hηExt : MapsTo η (Ioc 0 1) (e.exterior s))
    (hηH : ∀ t∈Ioo 0 1,-z.im<(η t).im)
    {x : ℝ} (hη₁ : η 1+z=(x:ℂ))
    (hTip : e.inv s (pt p)=pt (η 0))
    (hLaunch : Tendsto (e.jCoord s∘η) (𝓝[>] (0:ℝ)) (𝓝 p)) :
    ∃ G F : SphereMap,∃ V : Set ℂ,
      F=translate z∘e.inv s∘G∧ContinuousOn G (closure half)∧InjOn G (closure half)∧
      G '' closure half=pt '' closure V∧IsConformalBijection (localCoord G) H V∧
      G (pt 0)=pt p∧G pole=pt (e.jCoord s (η 1))∧
      V⊆puncDisc∧IsOpen V∧
      ChordChart F (F '' half) (pt (η 0+z)) (realPt x)∧
      F '' half⊆half\(translate z '' (pt '' e.trace s))∧
      (∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈translate z '' (pt '' e.trace s))∧
      (∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)∧
      (∀ᶠ u:ℝ in 𝓝 (0:ℝ),‖localCoord G (u:ℂ)‖=1)∧
      (∀ t∈Ioo 0 1,pt (η t+z)∈F '' half)∧
      (∀ w∈H,localCoord F w=chart (e.inv s) (localCoord G w)+z)∧
      (∃ d>0,ball p d∩ball 0 1⊆V)∧
      (∃ d>0,ball (e.jCoord s (η 1)) d∩{w | w∈puncDisc∧ -z.im<(chart (e.inv s) w).im}⊆V) := by
  have hηim : (η 1).im= -z.im := by
    have h:=congrArg Complex.im hη₁
    simp at h;linarith
  obtain ⟨v,hvc,hvi,hv₀,hv₁,hVo,hvcl,hVD,hηV,hVeq,hCol₀,hCol₁⟩ :=
    reciprocal_tube hf hFront hp hηc hηi hηExt hηH hηim hLaunch
  let V:=v '' ball (0:ℂ) 1
  have hJ : LQGMetric.JordanMap.IsJordanCurve (v '' sphere (0:ℂ) 1) :=
    ⟨v,hvc.mono sphere_subset_closedBall,hvi.mono sphere_subset_closedBall,rfl⟩
  have hpJ : p∈v '' sphere (0:ℂ) 1 := ⟨-1,by simp [mem_sphere_zero_iff_norm],hv₀⟩
  have hqJ : e.jCoord s (η 1)∈v '' sphere (0:ℂ) 1 := ⟨1,by simp [mem_sphere_zero_iff_norm],hv₁⟩
  have hq := jCoord_mem hf (hηExt (show (1:ℝ)∈Ioc (0:ℝ) 1 by norm_num))
  have hpq : p≠e.jCoord s (η 1) := by
    intro h
    have hh:=hq.1
    rw [←h,mem_ball_zero_iff,hp] at hh
    exact lt_irrefl 1 hh
  obtain ⟨G,hGc,hGi,hGcl,hG₀,hG₁,hG⟩:=exists_two_ended_jordan_chart hJ hpJ hqJ hpq
  rw [←hVeq] at hGcl hG
  have hVd : V⊆puncDisc:=fun w hw=>(hVD w hw).1
  have hVh : ∀ w∈V,-z.im<(chart (e.inv s) w).im :=fun w hw=>(hVD w hw).2
  let F:=translate z∘e.inv s∘G
  have hUpper : ∀ w∈V,chart (e.inv s) w+z∈H := by
    intro w hw;change 0<(chart (e.inv s) w+z).im;rw [add_im];linarith [hVh w hw]
  obtain ⟨hF,hFA,hFcoord⟩:=reciprocal_chordChart hf hVo hVd hGc hGcl hG hUpper
  have hF₀ : F (pt 0)=pt (η 0+z) := by
    unfold F;rw [Function.comp_apply,Function.comp_apply,hG₀,hTip];rfl
  have hF₁ : F pole=realPt x := by
    unfold F;rw [Function.comp_apply,Function.comp_apply,hG₁,chart_spec hf hq,chart_jCoord hf (hηExt (by norm_num))]
    change pt (η 1+z)=_
    rw [hη₁];rfl
  change ChordChart F (F '' half) (F (pt 0)) (F pole) at hF
  rw [hF₀,hF₁] at hF
  have hc₀ := circle_collar_ball hp hCol₀
  have hc₁ := receiver_collar_ball hf hηim (hηExt (by norm_num)) hCol₁
  obtain ⟨hBank₀,hBank₁,hRound⟩:=reciprocal_tube_bank_intervals hf hVd hVh hp hq hGc hGi hGcl hG
    hG₀ hG₁ hc₀ hc₁ (by ring) hTrace
  refine ⟨G,F,V,rfl,hGc,hGi,hGcl,hG,hG₀,hG₁,hVd,hVo,hF,hFA,hBank₀,hBank₁,hRound,?_,hFcoord,hc₀,hc₁⟩
  intro t ht
  have htt : e.jCoord s (η t)∈V := by
    have h:=hηV ⟨t,ht,rfl⟩
    change (if t=0 then p else e.jCoord s (η t))∈V at h
    rwa [if_neg ht.1.ne'] at h
  obtain ⟨w,hw,hwe⟩:=hG.2.surjOn htt
  refine ⟨pt w,N1_1.pt_mem_half_iff.2 hw,?_⟩
  have hfin : G (pt w)≠pole := by
    obtain ⟨u,hu,he⟩:=hGcl ▸ mem_image_of_mem G (subset_closure (N1_1.pt_mem_half_iff.2 hw))
    exact fun hh=>pt_ne_pole u (he.trans hh)
  have hcoord : G (pt w)=pt (e.jCoord s (η t)) := by
    rw [←hwe]
    exact (N4_5.pt_value' hfin).symm
  have hηExt' := hηExt ⟨ht.1,ht.2.le⟩
  unfold F
  rw [Function.comp_apply,Function.comp_apply,hcoord,chart_spec hf (jCoord_mem hf hηExt'),chart_jCoord hf hηExt']
  rfl

end IGBlueprint.Lib.N25_6
