import IGBlueprint.Lib.N25_6OpeningInverseChart
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N4_5U

set_option autoImplicit false
noncomputable section
open Set Topology Complex Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The transition from the auxiliary finite upper chart to the
reciprocal opening extends through a genuine short real launch
interval. Interior injectivity and the actual circle access fix the
normalization at zero. -/
theorem opening_transition {o : Opening} (hz : 0<o.z.im)
    {g G f F : ℂ→ℂ} {r R : ℝ} (hr : 0<r) (hR : 0<R)
    (hg : DifferentiableOn ℂ g H) (hgi : InjOn g H) (hgm : MapsTo g H D)
    (hG : DifferentiableOn ℂ G (ball 0 r)) (hGe : EqOn G g (ball 0 r∩H))
    (hGreal : ∀ w∈ball 0 r,w.im=0→‖G w‖=1) (hG₀ : G 0=cis o.a.w)
    (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hfm : MapsTo f H H)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (hFe : EqOn F f (ball 0 R∩H))
    (hFreal : ∀ w∈ball 0 R,w.im=0→(F w).im=0) (hF₀ : F 0=0) :
    let q:=o.inv∘g∘f
    DifferentiableOn ℂ q H∧InjOn q H∧MapsTo q H H∧
    ∃ ε>0,∃ Q : ℂ→ℂ,DifferentiableOn ℂ Q (ball 0 ε)∧
      EqOn Q q (ball 0 ε∩H)∧Q 0=0∧
      (∀ w∈ball 0 ε,w.im=0→(Q w).im=0)∧
      (∀ w∈ball 0 ε,w.im=0→∃ a:ℝ,0<a∧deriv Q w=(a:ℂ)) := by
  intro q
  obtain ⟨hp,_,hod,hoi,hom,horeal,ho₀⟩:=opening_inverse_chart o hz
  have hne (w:ℂ) (hw:w∈D) : w≠o.poleImage := by
    intro he
    have hh:=mem_ball_zero_iff.1 hw
    rw [he,hp] at hh
    exact lt_irrefl _ hh
  have hqd : DifferentiableOn ℂ q H := (hod.comp (hg.comp hf hfm)
    (fun w hw=>hne _ (hgm (hfm hw))))
  have hqi : InjOn q H := fun u hu v hv he=>hfi hu hv (hgi (hfm hu) (hfm hv)
    (hoi (hne _ (hgm (hfm hu))) (hne _ (hgm (hfm hv))) he))
  have hqm : MapsTo q H H := hom.comp (hgm.comp hfm)
  have hFnear : ∀ᶠ w in 𝓝 (0:ℂ),F w∈ball (0:ℂ) r :=
    (hF.continuousOn.continuousAt (ball_mem_nhds _ hR)).eventually
      (by rw [hF₀];exact ball_mem_nhds _ hr)
  have hGtip : G 0≠o.poleImage := by
    rw [hG₀]
    intro he
    have hZ : o.z≠0:=fun h=>by rw [h] at hz;simp at hz
    unfold Opening.poleImage at he
    have he' := (eq_div_iff hZ).1 he
    have h := mul_left_cancel₀ (Complex.exp_ne_zero _) he'
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  have hGnear : ∀ᶠ w in 𝓝 (0:ℂ),G (F w)≠o.poleImage := by
    have hGc₀ : ContinuousAt G (F 0) := by rw [hF₀];exact hG.continuousOn.continuousAt (ball_mem_nhds _ hr)
    have hGc := hGc₀.comp (hF.continuousOn.continuousAt (ball_mem_nhds _ hR))
    exact hGc.eventually_ne (by show G (F 0)≠o.poleImage;rw [hF₀];exact hGtip)
  obtain ⟨d,hd,hnear⟩:=Metric.eventually_nhds_iff.1 (hFnear.and hGnear)
  let ε:=min d R/2
  have hε : 0<ε:=half_pos (lt_min hd hR)
  have hεR : ε≤R:=by dsimp [ε];linarith [min_le_right d R]
  have hεd : ε≤d:=by dsimp [ε];linarith [min_le_left d R]
  let Q:=o.inv∘G∘F
  have hQd : DifferentiableOn ℂ Q (ball 0 ε) :=
    hod.comp (hG.comp (hF.mono (ball_subset_ball hεR))
      (fun w hw=>(hnear (ball_subset_ball hεd hw)).1))
      (fun w hw=>(hnear (ball_subset_ball hεd hw)).2)
  have hQe : EqOn Q q (ball 0 ε∩H) := by
    intro w hw
    have hFball := (hnear (ball_subset_ball hεd hw.1)).1
    have he := hFe ⟨ball_subset_ball hεR hw.1,hw.2⟩
    have hh : F w∈H:=he.symm ▸ hfm hw.2
    change o.inv (G (F w))=o.inv (g (f w))
    rw [hGe ⟨hFball,hh⟩,he]
  have hQ₀ : Q 0=0:=by change o.inv (G (F 0))=0;rw [hF₀,hG₀,ho₀]
  have hQr (w:ℂ) (hw:w∈ball 0 ε) (hwr:w.im=0) : (Q w).im=0 :=
    horeal _ (hGreal _ (hnear (ball_subset_ball hεd hw)).1
      (hFreal _ (ball_subset_ball hεR hw) hwr)) (hnear (ball_subset_ball hεd hw)).2
  have hQm : MapsTo Q (ball 0 ε∩H) H := fun w hw=>hQe hw ▸ hqm hw.2
  have hQi : InjOn Q (ball 0 ε∩H) := by
    intro u hu v hv he
    rw [hQe hu,hQe hv] at he
    exact hqi hu.2 hv.2 he
  refine ⟨hqd,hqi,hqm,ε,hε,Q,hQd,hQe,hQ₀,hQr,?_⟩
  intro w hw hwr
  have hwe : (w.re:ℂ)=w := Complex.ext rfl (by simpa using hwr.symm)
  obtain ⟨d,hd,hsub⟩:=Metric.isOpen_iff.1 isOpen_ball w hw
  have hsub' : ball (w.re:ℂ) d⊆ball 0 ε:=by rw [hwe];exact hsub
  obtain ⟨a,ha,ha'⟩:=N4_6PositiveReal.reflected_deriv_positive hd
    (hQd.mono hsub') (fun u hu=>hQr u (hsub' hu))
    (hQm.mono_left (inter_subset_inter_left _ hsub'))
    (hQi.mono (inter_subset_inter_left _ hsub'))
  exact ⟨a,ha,hwe ▸ ha'⟩

end IGBlueprint.Lib.N25_6
