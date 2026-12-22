import IGBlueprint.Lib.N5_3LiftEdge
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N25_6TerminalSecant

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N4_2 N5_3LiftBase N5_3LiftDivide

/-- The full-turn normalization of the launch divided difference is
read from the canonical disk secant, even when the physical curve
has no tangent at its initial point. -/
theorem launch_pair_calibration {γ V : ℝ→ℂ} {d : ℝ→ℝ} {W : ℝ} {p : ℂ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0=0) (hγ1 : γ 1=1)
    (hγH : ∀ t∈Ioo 0 1,0<(γ t).im)
    (hV : ContinuousOn V (Icc 0 1)) (hV0 : V 0=p)
    (hp : ‖p‖=1) (hW : ArgOf W p)
    (hVD : ∀ t∈Ioc 0 1,‖V t‖<1)
    (hd : ContinuousOn d (Icc 0 1)) (hd0 : d 0=W+π/2)
    (hda : ∀ t∈Ioc 0 1,ArgOf (d t) ((V t-p)/γ t)) :
    d 1=launchSecantArg W p (V 1) := by
  let A := Ioc (0:ℝ) 1
  have hsub : A⊆Icc (0:ℝ) 1 := Ioc_subset_Icc_self
  have hγne (t:ℝ) (ht:t∈A) : γ t≠0 := by
    rcases ht.2.lt_or_eq with hlt|he
    · exact fun hz=>by have hh:=hγH t ⟨ht.1,hlt⟩;rw [hz] at hh;simp at hh
    · rw [he,hγ1];exact one_ne_zero
  have hγslit (t:ℝ) (ht:t∈A) : γ t∈Complex.slitPlane := by
    rcases ht.2.lt_or_eq with hlt|he
    · exact Complex.mem_slitPlane_iff.2 (Or.inr (hγH t ⟨ht.1,hlt⟩).ne')
    · rw [he,hγ1];exact Complex.mem_slitPlane_iff.2 (Or.inl (by simp))
  have hpne : p≠0:=hW.1
  have hVp (t:ℝ) (ht:t∈A) : V t≠p := by
    intro he
    have hh:=hVD t ht
    rw [he,hp] at hh
    exact lt_irrefl 1 hh
  let a (t:ℝ):=d t+Complex.arg (γ t)
  let b (t:ℝ):=launchSecantArg W p (V t)
  have ha : ContinuousOn a A := (hd.mono hsub).add
    (Complex.continuousOn_arg.comp (hγ.mono hsub) hγslit)
  have hb : ContinuousOn b A := by
    unfold b launchSecantArg
    exact continuousOn_const.add (Complex.continuousOn_arg.comp
      (((hV.mono hsub).sub continuousOn_const).div_const (I*p)) (fun t ht=>
        Complex.mem_slitPlane_iff.2 (Or.inr (launch_secant_upper hp (hVD t ht)).ne')))
  have haa (t:ℝ) (ht:t∈A) : ArgOf (a t) (V t-p) := by
    have hh:=N4_5X.argOf_mul (hda t ht) (argOf_arg (hγne t ht))
    rw [div_mul_cancel₀ _ (hγne t ht)] at hh
    exact hh
  have hba (t:ℝ) (ht:t∈A) : ArgOf (b t) (V t-p) :=
    launch_secant_argOf hW (hVp t ht)
  have hlim := (hd 0 (by norm_num)).tendsto
  have hnear : ∀ᶠ t in 𝓝[A] (0:ℝ), |d t-(W+π/2)|<π/2 := by
    have h := hlim.mono_left (nhdsWithin_mono _ hsub)
    rw [hd0] at h
    simpa [Metric.mem_ball,Real.dist_eq] using h.eventually (Metric.ball_mem_nhds (W+π/2) (by positivity : 0<π/2))
  have hcl : (0:ℝ)∈closure A := by
    dsimp [A];rw [closure_Ioc zero_lt_one.ne];norm_num
  haveI : NeBot (𝓝[A] (0:ℝ)) := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨t,ht,hsmall⟩:= ((show ∀ᶠ t in 𝓝[A] (0:ℝ),t∈A from self_mem_nhdsWithin).and hnear).exists
  have hγarg : 0≤Complex.arg (γ t) := Complex.arg_nonneg_iff.2 (by
    rcases ht.2.lt_or_eq with hlt|he
    · exact (hγH t ⟨ht.1,hlt⟩).le
    · rw [he,hγ1];simp)
  have hVarg : 0≤Complex.arg ((V t-p)/(I*p)) :=
    Complex.arg_nonneg_iff.2 (launch_secant_upper hp (hVD t ht)).le
  have hclose : |a t-b t|<2*π := by
    dsimp [a,b,launchSecantArg]
    rw [abs_lt] at hsmall ⊢
    constructor <;> linarith [hsmall.1,hsmall.2,hγarg,hVarg,
      Complex.arg_le_pi (γ t),Complex.arg_le_pi ((V t-p)/(I*p)),Real.pi_pos]
  have he : a t=b t := N5_3LiftEdge.eq_of_argOf_of_abs_sub_lt (haa t ht) (hba t ht) hclose
  have hall := arg_lifts_eqOn (convex_Ioc (0:ℝ) 1).isPreconnected ha hb haa hba ht he
  have h1:=hall (show (1:ℝ)∈A from by dsimp [A];norm_num)
  simpa [a,b,hγ1] using h1

end IGBlueprint.Lib.N25_6
