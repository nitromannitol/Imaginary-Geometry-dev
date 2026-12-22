import IGBlueprint.Lib.N24_3HerglotzFamily

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A positive normalized generator whose boundary real part
vanishes outside a small arc is close to the point-access kernel.
The boundary decay may have a different radial threshold for
each generator. -/
theorem herglotz_near_access {p w : ℂ} (hp : ‖p‖=1) (hw : w∈D)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0,∀ Q : ℂ→ℂ,DifferentiableOn ℂ Q D→ Q 0=1→
      (∀ z∈D,0≤(Q z).re)→
      (∀ η>0,∃ r₀<1,∀ z∈D,r₀<‖z‖→δ≤‖z-p‖→(Q z).re<η)→
      ‖Q w-herglotzRieszKernel 0 w p‖<ε := by
  let H := herglotzRieszKernel 0 w
  have hw1 : ‖w‖<1 := mem_ball_zero_iff.1 hw
  have hpw : p≠w := fun he=>by rw [←he,hp] at hw1; exact (lt_irrefl _ hw1)
  have hHp : ContinuousAt H p := by
    unfold H herglotzRieszKernel
    exact (continuousAt_id.sub continuousAt_const |>.add (continuousAt_const.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const |>.sub (continuousAt_const.sub continuousAt_const))
      (by simpa using sub_ne_zero.mpr hpw)
  obtain ⟨δ,hδ,hHδ⟩ := Metric.continuousAt_iff.1 hHp (ε/4) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro Q hd h0 hpos hsmall
  let d := 1-‖w‖
  have hd0 : 0< d := by dsimp [d];linarith
  let M := 4/d+‖H p‖
  have hM : 0<M := by dsimp [M];positivity
  obtain ⟨r₀,hr₀,hsmall'⟩ := hsmall (ε/(4*M)) (by positivity)
  let r := max ((r₀+1)/2) ((‖w‖+1)/2)
  have hr1 : r<1 := max_lt (by linarith) (by linarith)
  have hrw : (‖w‖+1)/2≤ r := le_max_right _ _
  have hrr₀ : r₀< r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr0 : 0< r := by linarith [norm_nonneg w]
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
    have e := Real.circleAverage_sub (c:=0) (R:=r) ((hHc.mul hb).circleIntegrable hr0.le)
      ((continuousOn_const.mul hb : ContinuousOn (fun z=>H p*b z) (sphere 0 r)).circleIntegrable hr0.le)
    refine (?_ : _=_).trans e.symm
    erw [hHavg]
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
    have haz : 0≤ a z := hpos z hzD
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
      have hbound : ‖H z-H p‖≤M := (norm_sub_le _ _).trans (add_le_add_left hH _)
      have hs := hsmall' z hzD (by rw [hzn];exact hrr₀) (le_of_not_gt hnear)
      have hh := (mul_le_mul_of_nonneg_right hbound haz).trans
        (mul_le_mul_of_nonneg_left hs.le hM.le)
      have hE : M*(ε/(4*M))=ε/4 := by field_simp
      rw [hE] at hh
      linarith [mul_nonneg (show 0≤ε/4 by positivity) haz]
  refine hmono.trans_lt ?_
  have e := Real.circleAverage_add (c:=0) (R:=r)
    ((continuousOn_const.mul ha : ContinuousOn (fun z=>ε/4*a z) (sphere 0 r)).circleIntegrable hr0.le)
    ((continuousOn_const : ContinuousOn (fun _ : ℂ=>ε/4) (sphere 0 r)).circleIntegrable hr0.le)
  refine (show _=_ from e).trans_lt ?_
  rw [Real.circleAverage_const]
  have hscale := Real.circleAverage_fun_smul (a:=ε/4) (f:=a) (c:=0) (R:=r)
  simp only [smul_eq_mul] at hscale
  erw [hscale,hab,mul_one]
  linarith


/-- Shrinking boundary support yields convergence at each interior
point directly from the Schwarz formula. -/
theorem herglotz_shrinking_support {Q : ℕ→ℂ→ℂ} {p : ℂ} (hp : ‖p‖=1)
    (hd : ∀ n,DifferentiableOn ℂ (Q n) D) (h0 : ∀ n,Q n 0=1)
    (hpos : ∀ n z,z∈D→0≤(Q n z).re)
    (hsmall : ∀ δ>0,∀ᶠ n in atTop,∀ η>0,∃ r₀<1,∀ z∈D,
      r₀<‖z‖→δ≤‖z-p‖→(Q n z).re<η) {w : ℂ} (hw : w∈D) :
    Tendsto (fun n=>Q n w) atTop (𝓝 (herglotzRieszKernel 0 w p)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hbound⟩ := herglotz_near_access hp hw hε
  filter_upwards [hsmall δ hδ] with n hn
  rw [dist_eq_norm]
  exact hbound (Q n) (hd n) (h0 n) (hpos n) hn

end IGBlueprint.Lib.N24_3
