import IGBlueprint.Lib.N25_6TubeFinitePath
import IGBlueprint.Lib.N25_6ReceivingBankAngle

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- Reflection at an arbitrary Aimed pole receiver becomes a positive real
analytic collar at the finite point 1. Its derivative angle is the
same full positive horizontal limit of the original pole chart. -/
theorem finite_aimed_receiver {F : SphereMap} {c : Sph} {x : ℝ}
    (hChord : ChordChart F (F '' half) c (realPt x))
    (hUpper : F '' half⊆half)
    (hBank : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)
    {α : ℂ→ℝ} (hα : Lift H (localCoord F) α) :
    let f := localCoord (F∘ψ 1)
    let β := fun v=>α (poleReceive v)+poleReceiveLift v
    ∃ a : ℝ,Tendsto (fun t:ℝ=>α (t+Complex.I)) atTop (𝓝 a)∧
      Tendsto (fun t:ℝ=>α (t+Complex.I)) atBot (𝓝 (a-fullTurn))∧
      Tendsto β (𝓝[H] (1:ℂ)) (𝓝 a)∧
      ∃ r>0,∃ P : ℂ→ℂ,DifferentiableOn ℂ P (ball (1:ℂ) r)∧
        EqOn P f (ball (1:ℂ) r∩Hbar)∧P 1=(x:ℂ)∧
        (∀ v∈ball (1:ℂ) r,v.im=0→(P v).im=0)∧
        (∀ v∈ball (1:ℂ) r,v.im=0→0<(deriv P v).re∧(deriv P v).im=0) := by
  intro f β
  obtain ⟨R,hR,G,hG,hGe,hG₀,hd,hdim,hchain,hGr⟩:=
    receiving_reflection hChord hUpper hBank
  obtain ⟨A,_,hA⟩:=receiving_arg_inverted hR hα hG hd hdim hchain
  obtain ⟨ht,hb,hat,hab⟩:=inverted_horizontal R hR
  have hPos := (hA.comp ht).add (hat.const_mul 2)
  have hNeg := (hA.comp hb).add (hab.const_mul 2)
  let a:=A+fullTurn
  have hPos' : Tendsto (fun t:ℝ=>α (t+Complex.I)) atTop (𝓝 a) := by
    change Tendsto _ _ (𝓝 (A+2*π))
    convert hPos using 1
    funext t
    simp only [Function.comp_apply,inv_neg,inv_inv,neg_neg]
    ring
  have hNeg' : Tendsto (fun t:ℝ=>α (t+Complex.I)) atBot (𝓝 (a-fullTurn)) := by
    rw [show a-fullTurn=A+2*0 by dsimp [a];ring]
    convert hNeg using 1
    funext t
    simp only [Function.comp_apply,inv_neg,inv_inv,neg_neg]
    ring
  have hFinite : Tendsto β (𝓝[H] (1:ℂ)) (𝓝 a):=finite_receiving_limit hR hA
  let q (v:ℂ):=(v-1)/v
  have hq1 : q 1=0:=by simp [q]
  have hqc : ContinuousAt q 1:=by
    show ContinuousAt (fun v:ℂ=>(v-1)/v) 1
    exact (continuousAt_id.sub continuousAt_const).div continuousAt_id one_ne_zero
  have hqNear : ∀ᶠ v in 𝓝 (1:ℂ),q v∈ball 0 R :=
    hqc.eventually (by rw [hq1];exact ball_mem_nhds _ hR)
  obtain ⟨d,hd',hnear⟩:=Metric.eventually_nhds_iff.1 hqNear
  let r:=min d (1/2)
  have hr : 0<r:=lt_min hd' (by norm_num)
  have hqB (v:ℂ) (hv:v∈ball (1:ℂ) r) : q v∈ball 0 R:=hnear (ball_subset_ball (min_le_left _ _) hv)
  have hn (v:ℂ) (hv:v∈ball (1:ℂ) r) : v≠0:=by
    intro he
    rw [he,mem_ball,dist_eq_norm,zero_sub,norm_neg,norm_one] at hv
    linarith [min_le_right d (1/2)]
  have hqD : DifferentiableOn ℂ q (ball (1:ℂ) r) :=
    (differentiableOn_id.sub_const _).div differentiableOn_id hn
  have hqIm (v:ℂ) (hv:v≠0) : (q v).im=v.im/Complex.normSq v := by
    unfold q
    rw [Complex.div_im]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
    ring
  let P:=G∘q
  have hPd : DifferentiableOn ℂ P (ball (1:ℂ) r):=
    hG.comp hqD hqB
  have hPe : EqOn P f (ball (1:ℂ) r∩Hbar) := by
    intro v hv
    have hqbar : q v∈Hbar:=by
      change 0≤(q v).im
      rw [hqIm v (hn v hv.1)]
      exact div_nonneg hv.2 (Complex.normSq_nonneg _)
    have hh := hGe ⟨hqbar,hqB v hv.1⟩
    change G (q v)=localCoord (F∘exchange) (q v) at hh
    change G (q v)=localCoord (F∘ψ 1) v
    rw [hh]
    have hqSphere : ψ 1 (pt v)=exchange (pt (q v)) := by
      change exchange (translate 1 (exchange (pt v)))=_
      rw [N17_2Raw.exchange_pt (hn v hv.1)]
      congr 1
      change pt (((-1:ℝ):ℂ)*v⁻¹+1)=pt (q v)
      congr 1
      show _=(v-1)/v
      push_cast
      field_simp [hn v hv.1] <;> ring
    unfold localCoord
    change value (F (exchange (pt (q v))))=value (F (ψ 1 (pt v)))
    rw [hqSphere]
  have hP₁ : P 1=(x:ℂ):=by simp [P,hq1,hG₀]
  have hPr (v:ℂ) (hv:v∈ball (1:ℂ) r) (hvi:v.im=0) : (P v).im=0 :=
    hGr _ (hqB v hv) (by rw [hqIm v (hn v hv),hvi,zero_div])
  have hPm : MapsTo P (ball (1:ℂ) r∩H) H := by
    intro v hv
    rw [hPe ⟨hv.1,le_of_lt (show 0<v.im from hv.2)⟩]
    have hh:=hUpper (mem_image_of_mem F (ψ_half 1 (mem_image_of_mem pt hv.2)))
    obtain ⟨y,hy,he⟩:=hh
    change localCoord (F∘ψ 1) v∈H
    rw [show localCoord (F∘ψ 1) v=y from congrArg value he.symm]
    exact hy
  have hPi : InjOn P (ball (1:ℂ) r∩H) := by
    intro v hv w hw he
    rw [hPe ⟨hv.1,le_of_lt (show 0<v.im from hv.2)⟩,hPe ⟨hw.1,le_of_lt (show 0<w.im from hw.2)⟩] at he
    have hv' := ψ_half 1 (mem_image_of_mem pt hv.2)
    have hw' := ψ_half 1 (mem_image_of_mem pt hw.2)
    apply OnePoint.coe_injective
    apply injective_ψ 1
    apply hChord.1.1.2.2.1.injOn hv' hw'
    exact ((N4_5.pt_value' (fun h=>N17_2Comp.pole_not_mem_half
      (h ▸ hUpper (mem_image_of_mem F hv')))).symm.trans (congrArg pt he)).trans
      (N4_5.pt_value' (fun h=>N17_2Comp.pole_not_mem_half
        (h ▸ hUpper (mem_image_of_mem F hw'))))
  refine ⟨a,hPos',hNeg',hFinite,r,hr,P,hPd,hPe,hP₁,hPr,?_⟩
  intro v hv hvi
  have he : (v.re:ℂ)=v:=Complex.ext rfl (by simp [hvi])
  obtain ⟨l,hl,hsub⟩:=Metric.isOpen_iff.1 isOpen_ball v hv
  have hsub' : ball (v.re:ℂ) l⊆ball (1:ℂ) r:=by rw [he];exact hsub
  obtain ⟨d,hd,hder⟩:=N4_6PositiveReal.reflected_deriv_positive hl (hPd.mono hsub')
    (fun w hw=>hPr w (hsub' hw))
    (hPm.mono_left (inter_subset_inter_left _ hsub'))
    (hPi.mono (inter_subset_inter_left _ hsub'))
  rw [he] at hder
  rw [hder]
  exact ⟨by simpa using hd,by simp⟩

end IGBlueprint.Lib.N25_6
