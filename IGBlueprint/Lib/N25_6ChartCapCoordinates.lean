import IGBlueprint.Lib.N25_6TerminalCapFamily
import IGBlueprint.Lib.N25_6OpeningTransition
import IGBlueprint.Lib.N25_6UpperCollarExtension
import IGBlueprint.Lib.N25_6LaunchReflection
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N5_4ChartCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N5_4

/-- The observation chart has a genuine analytic launch extension
with the usual real increasing orientation. -/
theorem auxiliary_launch_reflection {V : Window} {G : SphereMap} {d : ℝ} (hd : 0<d)
    (hGc : ContinuousOn G (closure half)) (hGi : InjOn G (closure half))
    (hGim : G '' closure half=pt '' closure (points V))
    (hG₀ : G (pt 0)=pt 0) (hG : SupercriticalConformalCovariance.IsConformalBijection (localCoord G) H (points V))
    (hGH : MapsTo G half half)
    (hReal : ∀ t∈Ioo (-d) d,G (realPt t)=realPt (localCoord G t).re) :
    ∃ F : ℂ→ℂ,DifferentiableOn ℂ F (ball 0 d)∧EqOn F (localCoord G) (ball 0 d∩Hbar)∧F 0=0∧
      (∀ z∈ball 0 d,z.im=0→(F z).im=0)∧
      (∀ z∈ball 0 d,z.im=0→∃ a:ℝ,0<a∧deriv F z=(a:ℂ)) := by
  obtain ⟨hCoord,hfc,hfi⟩:=coord_on_closed_half hGc hGi hGim
  let f:=localCoord G
  have hfH : MapsTo f H H:=by
    intro z hz
    have h:=hGH (mem_image_of_mem pt hz)
    rw [hCoord z (show z∈QuantumZipper.Hbar from le_of_lt (show 0<z.im from hz))] at h
    exact N1_1.pt_mem_half_iff.1 h
  have hfR (z:ℂ) (hz:z∈ball 0 d) (hzi:z.im=0) : (f z).im=0 := by
    have he : z=(z.re:ℂ):=Complex.ext rfl (by simp [hzi])
    have hRz : z.re∈Ioo (-d) d:=by
      rw [he,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] at hz
      exact abs_lt.1 hz
    have hh:=hReal z.re hRz
    change G (pt (z.re:ℂ))=pt (((localCoord G (z.re:ℂ)).re:ℝ):ℂ) at hh
    rw [←he,hCoord z (show z∈QuantumZipper.Hbar from le_of_eq hzi.symm)] at hh
    have hh':=congrArg Complex.im (OnePoint.coe_injective hh)
    simpa [f,realPt] using hh'
  obtain ⟨F,hFd,hFe,_⟩:=N4_1.reflection_conj f 0 d hd
    (hfc.mono inter_subset_right) (hG.1.mono inter_subset_right) (by simpa using hfR)
  have hFe' : EqOn F f (ball 0 d∩Hbar):=fun _ hz=>hFe _ (by simpa using hz.1) hz.2
  have hFr (z:ℂ) (hz:z∈ball 0 d) (hzi:z.im=0) : (F z).im=0 := by
    rw [hFe' ⟨hz,by simp [Hbar,hzi]⟩];exact hfR z hz hzi
  have hFm : MapsTo F (ball 0 d∩H) H:=fun z hz=>hFe' ⟨hz.1,show z∈QuantumZipper.Hbar from le_of_lt (show 0<z.im from hz.2)⟩ ▸ hfH hz.2
  have hFi : InjOn F (ball 0 d∩H):=by
    intro x hx y hy he
    have hx' : x∈QuantumZipper.Hbar := le_of_lt (show 0<x.im from hx.2)
    have hy' : y∈QuantumZipper.Hbar := le_of_lt (show 0<y.im from hy.2)
    rw [hFe' ⟨hx.1,hx'⟩,hFe' ⟨hy.1,hy'⟩] at he
    exact hfi hx' hy' he
  refine ⟨F,by simpa using hFd,hFe',?_,hFr,?_⟩
  · rw [hFe' ⟨mem_ball_self hd,by simp [Hbar]⟩]
    exact congrArg value hG₀
  · intro z hz hzi
    have he : (z.re:ℂ)=z := Complex.ext rfl (by simp [hzi])
    obtain ⟨r,hr,hsub⟩:=Metric.isOpen_iff.1 isOpen_ball z hz
    have hsub' : ball (z.re:ℂ) r⊆ball 0 d:=by rw [he];exact hsub
    obtain ⟨a,ha,ha'⟩:=N4_6PositiveReal.reflected_deriv_positive hr
      (hFd.mono hsub') (fun w hw=>hFr w (hsub' hw))
      (hFm.mono_left (inter_subset_inter_left _ hsub'))
      (hFi.mono (inter_subset_inter_left _ hsub'))
    exact ⟨a,ha,he ▸ ha'⟩

/-- A separated actual marked cut supplies the legal lifted word and
a single usable unforced opening choice before the compact caps are
enumerated. -/
theorem separated_opening_choice {e : PlaneRay} {s k : ℝ} (hk : flowing k)
    (hX : e.X s∈Ioo 0 fullTurn) :
    ∃ o : Opening,o.a=e.lifted (Seed.flow k 0 0).ρ s∧o.valid∧o.unforced∧
      ∃ r>0,∀ t∈Ioo (-r) r,t≠0→t∉o.word.marks∧o.word.heights k t=if t<0 then -lam k else lam k := by
  let p:=Seed.flow k 0 0
  have hgap (i : (e.lifted p.ρ s).Idx) : (e.lifted p.ρ s).gap i=fullTurn-e.X s := by
    obtain rfl : i=(⟨0,Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    change -(e.U s+e.X s)+2*π*((1:ℤ):ℝ)-(-e.U s)=_
    unfold fullTurn
    push_cast
    ring
  have hGap (i : (e.lifted p.ρ s).Idx) : (e.lifted p.ρ s).gap i∈Ioo 0 fullTurn := by
    rw [hgap]
    exact ⟨by linarith [hX.2],by linarith [hX.1]⟩
  have hLegal : (e.lifted p.ρ s).legal := by
    refine ⟨⟨fun i j _=>le_of_eq ((hgap i).trans (hgap j).symm),
      fun i=>Ioo_subset_Icc_self (hGap i)⟩,?_⟩
    intro x hx
    change -2<(∑ i:Fin 1,if (e.lifted p.ρ s).gap i≤x then (e.lifted p.ρ s).ρ i else 0)∧
      -2<(∑ i:Fin 1,if x≤(e.lifted p.ρ s).gap i then (e.lifted p.ρ s).ρ i else 0)
    simp only [Fin.sum_univ_one,show (e.lifted p.ρ s).ρ (0:Fin 1)=2-k by
      change p.ρ=2-k
      simp [p,Seed.flow]]
    split_ifs <;> constructor <;> linarith [hk.2]
  obtain ⟨z,_,x,_,hv,hu⟩:=N29_2.exists_small_unforced_opening hLegal
  let o:=PlaneTurn.before (-e.U s) (-e.V s) p.ρ z (1/16) x
  have ho : o.a=e.lifted p.ρ s:=rfl
  have hg (i:o.a.Idx) : o.a.gap i∈Ioo 0 fullTurn:=hGap i
  exact ⟨o,ho,hv,hu,(separated_opening_unforced hv (hg (0:Fin 1))).2.2 k⟩

end IGBlueprint.Lib.N25_6
