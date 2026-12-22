import IGBlueprint.Lib.Herglotz
import IGBlueprint.Lib.RadialFlow

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- A normalized analytic function with nonnegative real part and
boundary mass concentrated at one circle access is the radial
Loewner driving kernel. The statement uses uniform decay off the
access, as supplied by analytic continuation through free arcs. -/
theorem herglotz_single_access {Q : ℂ→ℂ} (hd : DifferentiableOn ℂ Q D)
    (h0 : Q 0=1) (hpos : ∀ z∈D,0≤(Q z).re)
    {p : ℂ} (hp : ‖p‖=1)
    (hsmall : ∀ ε>0,∀ δ>0,∃ r₀<1,∀ z∈D,r₀<‖z‖→δ≤‖z-p‖→(Q z).re<ε) :
    EqOn Q (fun w=>herglotzRieszKernel 0 w p) D := by
  intro w hw
  let H := herglotzRieszKernel 0 w
  have hw1 : ‖w‖<1 := mem_ball_zero_iff.1 hw
  have hpw : p≠w := fun he=>by rw [←he,hp] at hw1; exact (lt_irrefl _ hw1)
  have hHp : ContinuousAt H p := by
    unfold H herglotzRieszKernel
    exact (continuousAt_id.sub continuousAt_const |>.add (continuousAt_const.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const |>.sub (continuousAt_const.sub continuousAt_const))
      (by simpa using sub_ne_zero.mpr hpw)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨δ,hδ,hHδ⟩ := Metric.continuousAt_iff.1 hHp (ε/4) (by positivity)
  let d := 1-‖w‖
  have hd0 : 0<d := by dsimp [d];linarith
  let M := 4/d+‖H p‖
  have hM : 0<M := by dsimp [M];positivity
  obtain ⟨r₀,hr₀,hsmall'⟩ := hsmall (ε/(4*M)) (by positivity) δ hδ
  let r := max ((r₀+1)/2) ((‖w‖+1)/2)
  have hr1 : r<1 := max_lt (by linarith) (by linarith)
  have hrw : (‖w‖+1)/2≤r := le_max_right _ _
  have hrr₀ : r₀<r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr0 : 0<r := by linarith [norm_nonneg w]
  have hwr : w∈ball (0:ℂ) r := mem_ball_zero_iff.2 (by linarith)
  have hsub : sphere (0:ℂ) r⊆D := sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
  have hQc := (hd.mono hsub).continuousOn
  have hnot : w∉sphere (0:ℂ) |r| := by
    intro h
    rw [abs_of_pos hr0,mem_sphere_zero_iff_norm] at h
    linarith
  have hHc : ContinuousOn H (sphere 0 r) := by
    simpa [H,abs_of_pos hr0] using continuousOn_herglotzRieszKernel_sphere hnot
  let a := fun z=> (Q z).re
  have ha : ContinuousOn a (sphere 0 r) := Complex.continuous_re.comp_continuousOn hQc
  let b := fun z=>(a z:ℂ)
  have hb : ContinuousOn b (sphere 0 r) := Complex.continuous_ofReal.comp_continuousOn ha
  have hai := ha.circleIntegrable hr0.le
  have hbi := hb.circleIntegrable hr0.le
  have hab : Real.circleAverage a 0 r=1 := by
    rw [circleAverage_re_eq hd hr0 hr1,h0,Complex.one_re]
  have hbavg : Real.circleAverage b 0 r=1 := by
    have h := Complex.ofRealCLM.circleAverage_comp_comm hai
    change Real.circleAverage b 0 r=((Real.circleAverage a 0 r : ℝ):ℂ) at h
    rw [hab] at h
    exact h
  have hHavg : Real.circleAverage (fun z=>H p*b z) 0 r=H p := by
    rw [show (fun z=>H p*b z)=(fun z=>H p • b z) from rfl,
      Real.circleAverage_fun_smul,hbavg,smul_eq_mul,mul_one]
  have hDiff : Q w-H p=Real.circleAverage (fun z=>(H z-H p)*b z) 0 r := by
    rw [show (fun z=>(H z-H p)*b z)=(fun z=>H z*b z-H p*b z) from by funext z;ring]
    have hsubavg := Real.circleAverage_fun_sub (f₁:=fun z=>H z*b z)
      (f₂:=fun z=>H p*b z) ((hHc.mul hb).circleIntegrable hr0.le)
      ((continuousOn_const.mul hb).circleIntegrable hr0.le)
    rw [hsubavg,hHavg]
    have h := schwarz_formula hd hr0 hr1 (by rw [h0];simp) hwr
    exact congrArg (fun z=>z-H p) h
  rw [hDiff]
  refine norm_circleAverage_le_avg.trans_lt ?_
  have hmono : Real.circleAverage (fun z=>‖(H z-H p)*b z‖) 0 r ≤
      Real.circleAverage (fun z=>ε/4*a z+ε/4) 0 r := by
    apply Real.circleAverage_mono
    · exact (((hHc.sub continuousOn_const).mul hb).norm).circleIntegrable hr0.le
    · exact ((continuousOn_const.mul ha).add continuousOn_const).circleIntegrable hr0.le
    intro z hz
    rw [abs_of_pos hr0] at hz
    have hzn := mem_sphere_zero_iff_norm.1 hz
    have hzD := hsub hz
    have haz : 0≤a z := hpos z hzD
    rw [norm_mul,show b z=(a z:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg haz]
    by_cases hnear : ‖z-p‖<δ
    · have h := hHδ (show dist z p<δ from (dist_eq_norm z p).symm ▸ hnear)
      rw [dist_eq_norm] at h
      have hh := mul_le_mul_of_nonneg_right h.le haz
      linarith
    · have hdist : d/2≤‖z-w‖ := by
        have hn := norm_sub_norm_le z w
        dsimp [d]
        linarith
      have hnum : ‖z+w‖≤2 := by linarith [norm_add_le z w]
      have hH : ‖H z‖≤4/d := by
        unfold H herglotzRieszKernel
        simp only [sub_zero,norm_div]
        have h := div_le_div₀ (by positivity : (0:ℝ)≤2) hnum (half_pos hd0) hdist
        exact h.trans_eq (by field_simp;ring)
      have hbound : ‖H z-H p‖≤M := (norm_sub_le _ _).trans (by dsimp [M]; linarith)
      have hs := hsmall' z hzD (by rw [hzn];exact hrr₀) (le_of_not_gt hnear)
      have hh := (mul_le_mul_of_nonneg_right hbound haz).trans
        (mul_le_mul_of_nonneg_left hs.le hM.le)
      have hE : M*(ε/(4*M))=ε/4 := by field_simp
      rw [hE] at hh
      linarith [mul_nonneg (show 0≤ε/4 by positivity) haz]
  refine hmono.trans_lt ?_
  have hadd := Real.circleAverage_fun_add (f₁:=fun z=>ε/4*a z) (f₂:=fun _=>ε/4)
    ((continuousOn_const.mul ha).circleIntegrable hr0.le) (continuousOn_const.circleIntegrable hr0.le)
  rw [hadd,Real.circleAverage_const]
  have hscale := Real.circleAverage_fun_smul (a:=ε/4) (f:=a) (c:=0) (R:=r)
  simp only [smul_eq_mul] at hscale
  rw [hscale,hab,mul_one,zero_add]
  linarith

end IGBlueprint.Lib.N24_3
