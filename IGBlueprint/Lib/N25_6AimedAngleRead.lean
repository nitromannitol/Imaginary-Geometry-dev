import IGBlueprint.Lib.N25_6AimedReciprocal
import IGBlueprint.Lib.N25_6AimedFinitePath
import IGBlueprint.Lib.N25_6FiniteLaunchExtension
import IGBlueprint.Lib.N25_6FiniteChartAngleRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped unitInterval Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3

/-- The receiving angle of every calibrated Aimed chart is the
literal chart-independent terminal read of its actual fresh tail.
The assumptions are the genuine local collars, the actual inverse
launch access, and the bank normalization of the repaired statement. -/
theorem aimed_angle_read {e : PlaneRay} {s k : ℝ} (hk : flowing k) (hχ : chi k≠0)
    {z : ℂ} {x : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hX : e.X s∈Icc 0 fullTurn)
    (hK : IsCompact (e.trace s)) (hFront : ∀ w∈e.trace s,-z.im<w.im)
    {η : ℝ→ℂ} (hηc : ContinuousOn η unitInterval) (hηi : InjOn η unitInterval)
    (hη₀ : η 0=e.η s) (hη₁ : η 1+z=(x:ℂ))
    (hηExt : MapsTo η (Ioc 0 1) (e.exterior s))
    (hηH : ∀ u∈Ioo 0 1,-z.im<(η u).im)
    {F : SphereMap} {α : ℂ→ℝ}
    (hChord : ChordChart F (F '' half) (pt (e.η s+z)) (realPt x))
    (hUpper : F '' half⊆half\(translate z '' (pt '' e.trace s)))
    (hOldBank : ∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈translate z '' (pt '' e.trace s))
    (hRecBank : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)
    (hα : Lift H (localCoord F) α)
    (hTail : ∀ u∈Ioo 0 1,pt (η u+z)∈F '' half)
    (hLaunch : Tendsto (fun u=>Function.invFunOn (localCoord F) H (η u+z))
      (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 0))
    (hDiskLaunch : Tendsto (e.jCoord s∘η) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (cis (-e.U s))))
    (hBanks : ∃ r>0,∀ side:Side,∀ u∈side.ray,|u|<r→
      Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (localCoord F w-z)-chi k*α w)
        (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k))) :
    let V (u:ℝ):=if u=0 then cis (-e.U s) else e.jCoord s (η u)
    let a:=terminalAngleRead (exteriorPhase e s ((x:ℂ)-z)) (-(e.U s)) V (fun u=>η u+z) x
    Tendsto (fun t:ℝ=>α (t+Complex.I)) atTop (𝓝 a)∧
      Tendsto (fun t:ℝ=>α (t+Complex.I)) atBot (𝓝 (a-fullTurn)) := by
  intro V a
  let P₀:=localCoord F
  let g₀:=fun w=>e.jCoord s (P₀ w-z)
  let Iv (u:ℝ):=Function.invFunOn P₀ H (η u+z)
  have hFin (w:ℂ) (hw:w∈H) : F (pt w)≠pole :=
    fun h=>N17_2Comp.pole_not_mem_half (h ▸ (hUpper ⟨pt w,N1_1.pt_mem_half_iff.2 hw,rfl⟩).1)
  obtain ⟨hFd,hFi,hExt⟩ := aimed_exterior hChord hUpper hRecBank hK hFront
  have hIimg (u:ℝ) (hu:u∈Ioo 0 1) : η u+z∈P₀ '' H := by
    obtain ⟨v,hv,he⟩:=hTail u hu
    obtain ⟨w,hw,rfl⟩:=hv
    exact ⟨w,hw,congrArg value he⟩
  have hIH (u:ℝ) (hu:u∈Ioo 0 1) : Iv u∈H := Function.invFunOn_mem (hIimg u hu)
  have hIeq (u:ℝ) (hu:u∈Ioo 0 1) : P₀ (Iv u)=η u+z :=
    (surjOn_image P₀ H).rightInvOn_invFunOn (hIimg u hu)
  have hIL : Tendsto Iv (𝓝[Ioo (0:ℝ) 1] 0) (𝓝[H] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hLaunch,eventually_mem_nhdsWithin.mono fun u hu=>hIH u hu⟩
  have hTip : Tendsto (fun u=>g₀ (Iv u)) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (cis (-e.U s))) := by
    refine hDiskLaunch.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    dsimp [g₀]
    rw [hIeq u hu,add_sub_cancel_right]
  haveI : NeBot (𝓝[Ioo (0:ℝ) 1] 0) :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)];norm_num)
  obtain ⟨hgd,hgi,hgm,r₀,hr₀,Gd,hGd,hGde,hGdr,hGd₀⟩ :=
    aimed_reciprocal_launch he hChord.1.2 hFd hFi hExt hFin hOldBank hIL hTip
  obtain ⟨δ₀,θ₀,hδ₀,hδa₀,hθ₀,hForm₀,hδL₀,hθL₀⟩ :=
    aimed_normalized_lift hk hχ he hX hr₀ hFd hExt (g:=g₀)
      (fun _ _=>rfl) hgd hgi hgm hGd hGde hGdr hGd₀ hα hBanks
  obtain ⟨b,hbT,hbB,hβL,R,hR,P,hPd,hPe,hP1,_,hPos⟩ :=
    finite_aimed_receiver hChord (hUpper.trans diff_subset) hRecBank hα
  obtain ⟨γ,hγc,hγi,hγ0,hγ1,hγH,hγEq⟩ :=
    aimed_finite_path hChord (hUpper.trans diff_subset) hRecBank
      (hηc.add continuousOn_const)
      (fun u hu v hv h=>hηi hu hv (add_right_cancel h)) hη₁ hTail hLaunch
  let f:=P₀∘poleReceive
  let g:=g₀∘poleReceive
  let β (w:ℂ):=α (poleReceive w)+poleReceiveLift w
  let δ:=δ₀∘poleReceive
  let θ (w:ℂ):=θ₀ (poleReceive w)+poleReceiveLift w
  obtain ⟨hδ,hδa,hθ,hδL,hθL,hForm⟩ :=
    finite_aimed_phase (F:=P₀) hgd hδ₀ hδa₀ hθ₀ hδL₀ hθL₀ hForm₀
  obtain ⟨hpH,hpi,hpd,_⟩:=poleReceive_spec
  have hgf : DifferentiableOn ℂ g H:=hgd.comp hpd hpH
  have hgif : InjOn g H:=hgi.comp hpi hpH
  have hgmf : MapsTo g H puncDisc:=hgm.comp hpH
  have hPeq : EqOn (localCoord (F∘ψ 1)) f H := by
    intro w hw
    change value (F (ψ 1 (pt w)))=_
    rw [pole_mobius_pt hw]
    rfl
  have hPeH : EqOn P f (ball 1 R∩H):=fun w hw=>
    (hPe ⟨hw.1,le_of_lt (show 0<w.im from hw.2)⟩).trans (hPeq hw.2)
  have hx : (x:ℂ)-z∈e.exterior s := by
    rw [←hη₁,add_sub_cancel_right]
    exact hηExt (by norm_num)
  obtain ⟨r,hr,J,hJ,hJe,hJr,hJ0⟩ := finite_launch_extension hr₀ hGd hGde hGdr
  rw [hGd₀] at hJ0
  obtain ⟨U,hU,hUH,h0U,h1U,G,hG,hGe,hG0,hG1,hGa0,hGa1⟩ :=
    aimed_reciprocal_endpoint_extension he hx hr hJ hJe hJr hJ0 hgf hgif hgmf
      (fun _ _=>rfl) hR hPd hPeH hP1 (hPos 1 (mem_ball_self hR) (by simp)).1
  classical
  let P' (w:ℂ):=if w∈ball 1 R then P w else if w=0 then e.η s+z else f w
  have hP'e : EqOn P' P (ball 1 R):=fun w hw=>if_pos hw
  have hP'd : DifferentiableOn ℂ P' (ball 1 R):=hPd.congr hP'e
  have hP'1 : deriv P' 1=deriv P 1:=(eventuallyEq_of_mem (ball_mem_nhds _ hR) hP'e).deriv_eq
  have hP'η (u:ℝ) (hu:u∈unitInterval) : η u+z=P' (γ u) := by
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0,hγ0,hη₀]
      by_cases hB : (0:ℂ)∈ball 1 R
      · rw [hP'e hB,hPe ⟨hB,by simp [Hbar]⟩]
        change e.η s+z=value (F (ψ 1 (pt 0)))
        rw [ψ_zero,hChord.2.1]
        rfl
      · change e.η s+z=(if (0:ℂ)∈ball 1 R then P 0 else if (0:ℂ)=0 then e.η s+z else f 0)
        rw [if_neg hB,if_pos rfl]
    rcases hu.2.eq_or_lt with h1|h1
    · rw [h1,hγ1,hη₁,hP'e (mem_ball_self hR),hP1]
    · by_cases hB : γ u∈ball 1 R
      · rw [hP'e hB,hPeH ⟨hB,hγH u ⟨h0,h1⟩⟩]
        exact (hγEq u ⟨h0,h1⟩).symm
      · have hn : γ u≠0:=fun h=>by have h':=hγH u ⟨h0,h1⟩;rw [h] at h';change 0<(0:ℂ).im at h';simp at h'
        simp only [P',if_neg hB,if_neg hn]
        exact (hγEq u ⟨h0,h1⟩).symm
  have hRead := finite_chart_angle_read he hηc hηi hη₀ hη₁ hηExt hηH
    hγc hγi hγ0 hγ1 hγH hβL hδ hδa hθ hδL hθL
    (f:=fun w=>f w-z) hForm (fun u hu=>by rw [show f (γ u)=η u+z from hγEq u hu,add_sub_cancel_right])
    hU hUH h0U h1U hG hGe hG0 hG1 hGa0 hGa1 hR hP'd hP'η
    (hP'1.symm ▸ (hPos 1 (mem_ball_self hR) (by simp)).1)
    (hP'1.symm ▸ (hPos 1 (mem_ball_self hR) (by simp)).2)
    (fun u hu=>by change e.jCoord s (η u)=e.jCoord s (f (γ u)-z);rw [show f (γ u)=η u+z from hγEq u hu,add_sub_cancel_right])
  change a=b at hRead
  exact hRead.symm ▸ ⟨hbT,hbB⟩

end IGBlueprint.Lib.N25_6
