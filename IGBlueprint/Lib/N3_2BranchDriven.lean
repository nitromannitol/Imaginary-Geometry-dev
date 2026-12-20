import IGBlueprint.Lib.N3_2BranchShore
import InteractingSLE.Spec.Sec6.DrivingSimple

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B

/-- Every nontrivial real interval contains a smaller nontrivial interval
entirely on one open shore. -/
theorem exists_shore_subinterval {u v : ℝ} (huv : u<v) :
    ∃ (s : Side) (a b : ℝ),a<b ∧ Icc a b⊆s.ray ∧ Icc a b⊆Icc u v := by
  by_cases hp : 0<v
  · have h : max 0 u<v := max_lt hp huv
    obtain ⟨a,ha,hav⟩ := exists_between h
    obtain ⟨b,hab,hbv⟩ := exists_between hav
    refine ⟨.right,a,b,hab,?_,?_⟩
    · intro z hz
      change 0<1*z
      linarith [le_max_left 0 u,hz.1]
    · exact Icc_subset_Icc ((le_max_right 0 u).trans ha.le) hbv.le
  · have hv : v≤0 := le_of_not_gt hp
    obtain ⟨a,hua,hav⟩ := exists_between huv
    obtain ⟨b,hab,hbv⟩ := exists_between hav
    refine ⟨.left,a,b,hab,?_,Icc_subset_Icc hua.le hbv.le⟩
    intro z hz
    change 0<(-1)*z
    linarith [hz.2]

/-- No real interval of the normalized branch lies in its contact set.
This uses only the properness, thinness and no-common-arc geometry of the
actual physical paths. -/
theorem branch_real_time_interior_empty {L R : ℝ≥0→ℂ} (hL : IsProperCurve L)
    (hR : IsProperCurve R) (hNo : Sec7.Lemma71I.NoCommonArc L R)
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hy : y.Simple)
    (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} (hp : p.ofChord c) (hf : p.follows y) (hthin : N5_3.SideThin p.side y) :
    interior {t ∈ Ici (0:ℝ) | 0<t ∧ (properParam (p.branch y) t.toNNReal).im=0}=∅ := by
  let B := p.branch y
  have hb : B.Simple ∧ halfChord B := by
    obtain ⟨hbs,h0,h1,htr,-⟩ := N6_6Branch.branch_geometry hp hy hf
    exact ⟨hbs,h0,h1,htr⟩
  obtain ⟨hbP,_⟩ := properParam_proper hb
  let Z : ℝ→ℂ := fun t=>properParam B t.toNNReal
  apply Sec6.interior_eq_empty_of_forall_rat (fun t ht=>ht.2.1)
  intro a b ha hab hsub
  have haq : 0<(a:ℝ) := by exact_mod_cast ha
  have habq : (a:ℝ)<b := by exact_mod_cast hab
  have hbq : 0<(b:ℝ) := haq.trans habq
  let X : ℝ→ℝ := fun t=>(Z t).re
  have hreal (t : ℝ) (ht : t∈Icc (a:ℝ) b) : (Z t).im=0 := (hsub ht).2.2
  have hX : Continuous X := Complex.continuous_re.comp (hbP.1.comp continuous_real_toNNReal)
  have hXinj : InjOn X (Icc (a:ℝ) b) := by
    intro t ht s hs he
    have hZ : Z t=Z s := Complex.ext he (by rw [hreal t ht,hreal s hs])
    have h := congrArg ((↑):ℝ≥0→ℝ) (hbP.2.1 hZ)
    simpa [Real.coe_toNNReal _ (haq.le.trans ht.1),Real.coe_toNNReal _ (haq.le.trans hs.1)] using h
  have hne : X a≠X b := fun he=>habq.ne (hXinj (left_mem_Icc.2 habq.le) (right_mem_Icc.2 habq.le) he)
  have hI : IsPreconnected (X '' Icc (a:ℝ) b) := isPreconnected_Icc.image X hX.continuousOn
  have hmin : min (X a) (X b)∈X '' Icc (a:ℝ) b := by
    rcases le_total (X a) (X b) with h|h
    · rw [min_eq_left h]; exact mem_image_of_mem _ (left_mem_Icc.2 habq.le)
    · rw [min_eq_right h]; exact mem_image_of_mem _ (right_mem_Icc.2 habq.le)
  have hmax : max (X a) (X b)∈X '' Icc (a:ℝ) b := by
    rcases le_total (X a) (X b) with h|h
    · rw [max_eq_right h]; exact mem_image_of_mem _ (right_mem_Icc.2 habq.le)
    · rw [max_eq_left h]; exact mem_image_of_mem _ (left_mem_Icc.2 habq.le)
  obtain ⟨s,l,r,hlr,hshore,hsmall⟩ := exists_shore_subinterval (min_lt_max.mpr hne)
  apply branch_shore_interval_excluded hL hR hNo hc hy hcL hyR hp hf hthin hlr hshore
  intro x hx
  obtain ⟨t,ht,he⟩ := hI.ordConnected.out hmin hmax (hsmall hx)
  have hv : Z t=(x:ℂ) := Complex.ext he (by simpa using hreal t ht)
  change realPt x∈B.trace
  rw [show realPt x=pt (Z t) from congrArg pt hv.symm,show pt (Z t)=B.run (N1_2.psi t.toNNReal) from properParam_pt hb _]
  exact N9_8.run_mem_trace _ _

/-- Actual charted adjacent branches admit the local driver used by the
relative conditional-field law. -/
theorem actual_branch_isDrivenCurve {L R : ℝ≥0→ℂ} (hL : IsProperCurve L)
    (hR : IsProperCurve R) (hNo : Sec7.Lemma71I.NoCommonArc L R)
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hy : y.Simple)
    (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} (hp : p.ofChord c) (hf : p.follows y) (hthin : N5_3.SideThin p.side y) :
    Sec7.PocketTraversal.IsDrivenCurve (fun t : ℝ=>properParam (p.branch y) t.toNNReal) := by
  obtain ⟨hbs,h0,h1,htr,-⟩ := N6_6Branch.branch_geometry hp hy hf
  exact isDrivenCurve_of_properParam ⟨hbs,h0,h1,htr⟩
    (branch_real_time_interior_empty hL hR hNo hc hy hcL hyR hp hf hthin)

end IGBlueprint.Lib.N3_2
