import IGBlueprint.CompactExits
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N24_5RayCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N24_5Ray StrongMarkov N4_3Rep

/-- A first-exit geometrical observation is read directly from the whole
transient directed curve, independently of the absolute angle lift. -/
theorem exitPath_eq_through {e : PlaneRay} {V : Window} (hV : 0∈points V)
    (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hhit : e.η (e.exitTime V)∉points V) (hprev : ∀ s < e.exitTime V,e.η s∈points V) :
    e.exitPath V=e.path.through (pt '' points V)ᶜ := by
  let T := e.exitTime V
  let β := sig T
  have hβ0 : 0<β := sig_pos T
  have hβ1 : β<1 := sig_lt_one T
  let p := rawPath hg ht
  have hL : 0<Curve.clock p 1 := N6_3.clock_pos_of_ne (u:=1) (by
    change pathFun e 1≠pathFun e 0
    simp only [pathFun,show ¬(1:ℝ)≤0 by norm_num,show ¬(1:ℝ)<1 by norm_num,le_rfl,ite_false,ite_true]
    exact (OnePoint.coe_ne_infty (0:ℂ)).symm)
  have hβ : β∈unitInterval := sig_mem T
  let b : unitInterval := ⟨β,hβ⟩
  have hhit' : p b∈(pt '' points V)ᶜ := by
    change pathFun e β∈(pt '' points V)ᶜ
    rw [show β=sig T from rfl,pathFun_sig]
    rintro ⟨z,hz,hz'⟩
    exact hhit (OnePoint.coe_injective hz' ▸ hz)
  have hbefore (t : unitInterval) (htb : t < b) : p t∈pt '' points V := by
    rcases eq_or_lt_of_le t.2.1 with hz|hz
    · have he : (t:ℝ)=0 := hz.symm
      exact ⟨0,hV,by change pt 0=pathFun e t;rw [he,pathFun_zero]⟩
    · have h1 : (t:ℝ)<1 := lt_trans htb hβ1
      let s := Real.log ((t:ℝ)/(1-t))
      have hs : s<T := by
        apply (Real.log_lt_iff_lt_exp (by positivity)).2
        change (t:ℝ)/(1-t)<Real.exp T
        apply (div_lt_iff₀ (sub_pos.mpr h1)).2
        change (t:ℝ)<sig T at htb
        unfold sig at htb
        have hh := (lt_div_iff₀ (by positivity)).1 htb
        linarith
      refine ⟨e.η s,hprev s hs,?_⟩
      change pt (e.η s)=pathFun e t
      simp only [pathFun,not_le.2 hz,h1,if_false,if_true,s]
  have hτ : (Curve.ofRaw p).firstTime (pt '' points V)ᶜ=Phi p b := by
    unfold Curve.firstTime
    have hx : (Phi p b:ℝ)∈insert 1 {y∈unitInterval | (Curve.ofRaw p).run y∈(pt '' points V)ᶜ} :=
      Or.inr ⟨(Phi p b).2,by rw [N1_2.run_eq_rep,N1_1.rep_ofRaw_Phi hL b];exact hhit'⟩
    have hbdd : BddBelow (insert 1 {y∈unitInterval | (Curve.ofRaw p).run y∈(pt '' points V)ᶜ}) := by
      refine ⟨0,?_⟩
      rintro y (rfl|⟨hy,_⟩)
      · norm_num
      · exact hy.1
    refine le_antisymm (csInf_le hbdd hx) (le_csInf ⟨_,hx⟩ ?_)
    rintro y (rfl|⟨hy,hyx⟩)
    · exact (Phi p b).2.2
    · obtain ⟨w,hw⟩ := Phi_surj p hL ⟨y,hy⟩
      have hpw : p w∈(pt '' points V)ᶜ := by
        rw [←N1_1.rep_ofRaw_Phi hL w,hw]
        rwa [←N1_2.run_eq_rep]
      have hbw : b≤w := le_of_not_gt fun h=>hpw (hbefore w h)
      exact (Phi_mono p hbw).trans_eq hw
  have hpart : (Curve.ofRaw p).part 0 (Phi p b)=Curve.ofFun (fun s=>p (projIcc 0 1 zero_le_one (β*s))) := by
    have h := part_ofRaw hL (α:=0) (β:=β) ⟨le_rfl,zero_le_one⟩ hβ hβ0.le
    rw [phr_zero hL] at h
    simpa only [phr,projIcc_of_mem zero_le_one hβ,sub_zero,zero_add] using h
  have hpart' : (Curve.ofRaw p).part 0 (Phi p b)=Curve.ofFun (fun s=>pathFun e (β*s)) := by
    rw [hpart]
    apply N1_2.ofFun_congr
    intro s hs
    have hbs : β*s∈unitInterval := ⟨mul_nonneg hβ0.le hs.1,by nlinarith [hs.2]⟩
    rw [projIcc_of_mem zero_le_one hbs]
    rfl
  unfold PlaneRay.exitPath Curve.through
  rw [path_eq_ofRaw hg ht,hτ,hpart']
  let F (s : ℝ) := pathFun e (β*s)
  let f (s : ℝ) := (1+Real.exp T)*s/(1+Real.exp T*s)
  have hden (s : ℝ) (hs : s∈unitInterval) : 0<1+Real.exp T*s := by have := hs.1; positivity
  have hfmap (s : ℝ) (hs : s∈unitInterval) : f s∈unitInterval := by
    refine ⟨div_nonneg (by have := hs.1;positivity) (hden s hs).le,?_⟩
    apply (div_le_one (hden s hs)).2
    nlinarith [hs.2]
  have hfc : ContinuousOn f unitInterval :=
    (continuous_const.mul continuous_id).continuousOn.div ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) (fun s hs=>(hden s hs).ne')
  have hfm : MonotoneOn f unitInterval := by
    intro s hs t ht hst
    unfold f
    rw [div_le_div_iff₀ (hden s hs) (hden t ht)]
    have hh := mul_le_mul_of_nonneg_left hst (show 0≤1+Real.exp T by positivity)
    nlinarith
  have hf0 : f 0=0 := by simp [f]
  have hf1 : f 1=1 := by simp [f,show 1+Real.exp T≠0 by positivity]
  have hF : ContinuousOn F unitInterval := ((continuous_pathFun hg ht).comp (continuous_const.mul continuous_id)).continuousOn
  rw [←ofFun_comp' hF hfmap hfc hfm hf0 hf1]
  apply N1_2.ofFun_congr
  intro s hs
  change (if s≤0 then pt 0 else pt (e.η (T+Real.log s)))=pathFun e (β*f s)
  rcases eq_or_lt_of_le hs.1 with he|hs0
  · rw [←he,hf0,mul_zero,pathFun_zero]
    simp
  · have hspos : 0<f s := by unfold f;exact div_pos (mul_pos (by positivity) hs0) (hden s hs)
    have hbs0 : 0<β*f s := mul_pos hβ0 hspos
    have hbs1 : β*f s<1 := lt_of_le_of_lt (mul_le_of_le_one_right hβ0.le (hfmap s hs).2) hβ1
    simp only [pathFun,not_le.2 hs0,not_le.2 hbs0,hbs1,if_false,if_true]
    congr 2
    have he : β*f s/(1-β*f s)=Real.exp T*s := by
      dsimp [β,f,sig]
      field_simp [show 1+Real.exp T≠0 by positivity,(hden s hs).ne']
      ring
    rw [he,Real.log_mul (Real.exp_ne_zero _) hs0.ne',Real.log_exp]

end IGBlueprint.Lib.N22_1
