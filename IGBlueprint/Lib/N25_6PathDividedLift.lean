import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N25_6LaunchPair
import IGBlueprint.Lib.N25_6TerminalRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N4_2 N5_3LiftBase N5_3LiftDivide

/-- The divided differences of the actual reciprocal chart along a
simple compact crosscut lift continuously on the entire parameter
square, with the prescribed derivative argument on the diagonal. -/
theorem exists_path_dd_lift {γ V : ℝ→ℂ} {g : ℂ→ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγU : MapsTo γ (Icc 0 1) U)
    (hV : EqOn V (g∘γ) (Icc 0 1)) (hVi : InjOn V (Icc 0 1))
    {θ : ℝ→ℝ} (hθ : ContinuousOn θ (Icc 0 1))
    (hθa : ∀ t∈Icc 0 1,ArgOf (θ t) (deriv g (γ t))) :
    ∃ d : ℝ×ℝ→ℝ,ContinuousOn d (Icc (0:ℝ) 1×ˢ Icc 0 1)∧
      (∀ p∈Icc (0:ℝ) 1×ˢ Icc 0 1,ArgOf (d p) (dd g (γ p.1) (γ p.2)))∧
      ∀ t∈Icc 0 1,d (t,t)=θ t := by
  let S:=Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1
  let f (p:ℝ×ℝ):=dd g (γ p.1) (γ p.2)
  have hfc : ContinuousOn f S := (continuousOn_dd hU hg).comp
    (hγ.prodMap hγ) (fun p hp=>⟨hγU hp.1,hγU hp.2⟩)
  have hV' : ∀ t∈Icc (0:ℝ) 1,g (γ t)=V t := fun t ht=>(hV ht).symm
  have hfn : ∀ p∈S,f p≠0 := by
    intro p hp
    by_cases he : p.1=p.2
    · simpa [f,dd,he] using (hθa _ hp.2).1
    · have hγne : γ p.1≠γ p.2 := fun h=>he (hγi hp.1 hp.2 h)
      have hvne : g (γ p.1)≠g (γ p.2) := by
        rw [hV' _ hp.1,hV' _ hp.2]
        exact fun h=>he (hVi hp.1 hp.2 h)
      simp only [f,dd,if_neg hγne]
      exact div_ne_zero (sub_ne_zero.2 hvne) (sub_ne_zero.2 hγne)
  have h00 : ((0:ℝ),(0:ℝ))∈S := ⟨by norm_num,by norm_num⟩
  have h0arg : ArgOf (θ 0) (f (0,0)) := by simpa [f,dd] using hθa 0 h00.1
  obtain ⟨d,hd,hd0,hda⟩ := exists_arg_lift_convex
    ((convex_Icc (0:ℝ) 1).prod (convex_Icc (0:ℝ) 1)) hfc hfn h00 h0arg
  refine ⟨d,hd,hda,?_⟩
  exact arg_lifts_eqOn (convex_Icc (0:ℝ) 1).isPreconnected
    (hd.comp (continuous_id.prodMk continuous_id).continuousOn (fun t ht=>⟨ht,ht⟩)) hθ
    (fun t ht=>by simpa [f,dd] using hda (t,t) ⟨ht,ht⟩) hθa h00.1 hd0

/-- The reciprocal receiving secant read is normalized by the
same absolute old-circle launch branch. -/
theorem receiving_secant_branch {γ V : ℝ→ℂ} {g : ℂ→ℂ} {d : ℝ×ℝ→ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγ₀ : γ 0=0) (hγ₁ : γ 1=1) (hγH : ∀ t∈Ioo 0 1,0<(γ t).im)
    (hV : EqOn V (g∘γ) (Icc 0 1)) (hVc : ContinuousOn V (Icc 0 1))
    {W : ℝ} (hp : ‖V 0‖=1) (hW : ArgOf W (V 0)) (hVm : ∀ t∈Ioc 0 1,‖V t‖<1)
    (hd : ContinuousOn d (Icc (0:ℝ) 1×ˢ Icc 0 1))
    (hd0 : d (0,0)=W+π/2)
    (hda : ∀ p∈Icc (0:ℝ) 1×ˢ Icc 0 1,ArgOf (d p) (dd g (γ p.1) (γ p.2))) :
    let B (t:ℝ):=d (1,t)+Complex.arg (1-γ t)
    ContinuousOn B (Ico 0 1)∧(∀ t∈Ico 0 1,ArgOf (B t) (V 1-V t))∧
      B 0=launchSecantArg W (V 0) (V 1) := by
  intro B
  have h0 : (0:ℝ)∈Icc 0 1:=by norm_num
  have h1 : (1:ℝ)∈Icc 0 1:=by norm_num
  have hsub : Ico (0:ℝ) 1⊆Icc 0 1:=Ico_subset_Icc_self
  have hV' : ∀ t∈Icc (0:ℝ) 1,g (γ t)=V t := fun t ht=>(hV ht).symm
  have hγslit (t:ℝ) (ht:t∈Ico 0 1) : 1-γ t∈Complex.slitPlane := by
    rcases ht.1.eq_or_lt with he|hlt
    · rw [←he,hγ₀,sub_zero];exact Complex.mem_slitPlane_iff.2 (Or.inl (by simp))
    · exact Complex.mem_slitPlane_iff.2 (Or.inr (by rw [sub_im,one_im,zero_sub];exact neg_ne_zero.2 (hγH t ⟨hlt,ht.2⟩).ne'))
  have hB : ContinuousOn B (Ico 0 1) :=
    (hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨h1,hsub ht⟩)).add
      (Complex.continuousOn_arg.comp ((continuousOn_const.sub (hγ.mono hsub))) hγslit)
  have hBd (t:ℝ) (ht:t∈Ico 0 1) : dd g (γ 1) (γ t)=(V 1-V t)/(1-γ t) := by
    have hn : γ 1≠γ t:=fun h=>ht.2.ne' (hγi h1 (hsub ht) h)
    rw [dd,if_neg hn,hV' _ h1,hV' _ (hsub ht),hγ₁]
  have hBa : ∀ t∈Ico 0 1,ArgOf (B t) (V 1-V t) := by
    intro t ht
    have he:=hda (1,t) ⟨h1,hsub ht⟩
    rw [hBd t ht] at he
    have hn : 1-γ t≠0:=by
      intro hh
      have h:=hγslit t ht
      rw [hh,Complex.mem_slitPlane_iff] at h
      simp at h
    have h:=N4_5X.argOf_mul he (argOf_arg hn)
    rwa [div_mul_cancel₀ _ hn] at h
  have hlaunch := launch_pair_calibration hγ hγ₀ hγ₁ hγH hVc rfl hp hW hVm
    (hd.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,h0⟩)) hd0
    (fun t ht=>by
      have hh:=hda (t,0) ⟨Ioc_subset_Icc_self ht,h0⟩
      have hn : γ t≠γ 0:=fun he=>ht.1.ne' (hγi (Ioc_subset_Icc_self ht) h0 he)
      dsimp only at hh
      rw [dd,if_neg hn,hV' _ (Ioc_subset_Icc_self ht),hV' _ h0,hγ₀,sub_zero] at hh
      exact hh)
  exact ⟨hB,hBa,by simpa [B,hγ₀] using hlaunch⟩

end IGBlueprint.Lib.N25_6
