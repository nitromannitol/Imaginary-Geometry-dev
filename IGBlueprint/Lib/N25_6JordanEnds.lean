import IGBlueprint.Lib.N5_4InverseChart

set_option autoImplicit false
noncomputable section
open Set Topology Metric Filter Function InteractingSLE
open InteractingSLE.WangWu (jordanIn JordanSides)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.Sec7.Lemma71E
open InteractingSLE.Sec7.Lemma71F
open InteractingSLE.Foundations.Schoenflies
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N30_1Disk N5_4

/-- Any two distinct marked points of a genuine Jordan disk can be
sent to the launch and receiving pole of a single closed half-plane
chart. This is the same normalized disk uniformization as the existing
finite receiving-collar chart. -/
theorem exists_two_ended_jordan_chart {Γ : Set ℂ} (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ)
    {a b : ℂ} (ha : a∈Γ) (hb : b∈Γ) (hab : a≠b) :
    let U := jordanIn Γ
    ∃ F : SphereMap,ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧
      F '' closure half=pt '' closure U ∧ F (pt 0)=pt a ∧ F pole=pt b ∧
      IsConformalBijection (localCoord F) H U := by
  intro U
  obtain ⟨hUo,hUc,hUb,hUne,_,_,_,hfr,_⟩ := JordanSides hΓ
  obtain ⟨z,hz⟩ := hUne
  have hzΓ : z∈Γᶜ := hz.1
  have hcomp : connectedComponentIn Γᶜ z=U :=
    InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hΓ hzΓ hz.2
  obtain ⟨φ,hφc,hφi,hφd,-,hφb,hφs⟩ := schoenflies_disc hΓ hzΓ hz.2
  rw [hcomp] at hφb
  have hφbij : IsConformalBijection φ (ball 0 1) U := by
    refine ⟨hφd,?_⟩
    rw [←hφb]
    exact (hφi.mono ball_subset_closedBall).bijOn_image
  have hcl : φ '' closedBall 0 1=closure U := by
    rw [←ball_union_sphere,image_union,hφb,hφs,closure_eq_self_union_frontier,hfr]
  obtain ⟨p,hp,hpa⟩ := hφs.symm ▸ ha
  obtain ⟨q,hq,hqb⟩ := hφs.symm ▸ hb
  have hpq : p≠q := fun he=>hab (hpa.symm.trans ((congrArg φ he).trans hqb))
  let G := invFunOn φ (closedBall (0:ℂ) 1)
  have hGmem (w : ℂ) (hw : w∈closure U) : G w∈closedBall 0 1 ∧ φ (G w)=w := by
    rw [←hcl] at hw
    exact invFunOn_pos hw
  have hGφ (w : ℂ) (hw : w∈closedBall 0 1) : G (φ w)=w := hφi.leftInvOn_invFunOn hw
  have hGc : ContinuousOn G (closure U) := fun w hw=>
    tendsto_inv_of_isCompact (isCompact_closedBall 0 1) hφc hφi
      nhdsWithin_le_nhds (hGmem w hw).1 (hGmem w hw).2
      (eventually_nhdsWithin_of_forall fun v hv=>(hGmem v hv).1)
      (eventually_nhdsWithin_of_forall fun v hv=>(hGmem v hv).2)
  have hGi : InjOn G (closure U) := fun u hu v hv he=>by
    rw [←(hGmem u hu).2,←(hGmem v hv).2,he]
  have hGa : G a=p := hpa ▸ hGφ p (sphere_subset_closedBall hp)
  have hGb : G b=q := hqb ▸ hGφ q (sphere_subset_closedBall hq)
  have hbcl : b∈closure U := frontier_subset_closure (hfr.symm ▸ hb)
  have hacl : a∈closure U := frontier_subset_closure (hfr.symm ▸ ha)
  have hbU : b∉U := by
    have h := hfr.symm ▸ hb
    rw [hUo.frontier_eq] at h
    exact h.2
  have hmaps : MapsTo G (closure U\{b}) {w | w≠q} := fun w hw he=>hw.2 (hGi hw.1 hbcl (he.trans hGb.symm))
  have hq1 : ‖q‖=1 := mem_sphere_zero_iff_norm.1 hq
  let Ψ := bdryMob p q ∘ G
  have hΨ : IsConformalBijection Ψ U H := by
    have hG' := isConformalBijection_invFunOn isOpen_ball hφbij
    have hψ := isConformalBijection_comp (isConformalBijection_bdryMob (p:=p) hq1) hG'
    have heq : EqOn Ψ (bdryMob p q ∘ invFunOn φ (ball (0:ℂ) 1)) U := by
      intro w hw
      have ht := hG'.2.mapsTo hw
      have hφt := invFunOn_eq (hφbij.2.surjOn hw)
      change bdryMob p q (G w)=_
      conv_lhs => rw [←hφt]
      rw [hGφ _ (ball_subset_closedBall ht)]
      rfl
    exact ⟨hψ.1.congr heq,hψ.2.congr heq.symm⟩
  have hΨc := (continuousOn_bdryMob (p:=p) hq1).comp (hGc.mono sdiff_subset) hmaps
  have hΨi := (injOn_bdryMob (p:=p) hq1).comp (hGi.mono sdiff_subset) hmaps
  have hΨlim : Tendsto (fun z=>‖Ψ z‖) (𝓝[closure U\{b}] b) atTop := by
    have hlim : Tendsto G (𝓝[closure U\{b}] b) (𝓝[≠] q) :=
      tendsto_nhdsWithin_iff.2 ⟨hGb ▸ ((hGc b hbcl).mono sdiff_subset).tendsto,
        eventually_nhdsWithin_of_forall hmaps⟩
    exact (tendsto_norm_bdryMob_nhdsNE (p:=p) hq1).comp hlim
  have hΨa : Ψ a=0 := by simp [Ψ,hGa,bdryMob_self (mem_sphere_zero_iff_norm.1 hp) hq1 hpq]
  obtain ⟨F,hFc,hFi,hFcl,hFb,hFconf,hFz⟩ := exists_inverse_chart hUo hUb.isCompact_closure hbcl hbU hΨ hΨc hΨi hΨlim
  exact ⟨F,hFc,hFi,hFcl,by simpa [hΨa] using hFz a hacl hab,hFb,hFconf⟩

end IGBlueprint.Lib.N25_6
