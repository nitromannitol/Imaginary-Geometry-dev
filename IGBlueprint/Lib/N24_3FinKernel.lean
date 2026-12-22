import IGBlueprint.Lib.N24_3FinBar
import IGBlueprint.Lib.Herglotz
import IGBlueprint.Lib.RadialHolo

/-! # Node 24.3: radial Loewner evolution from local growth

A family of transitions of the disk whose opened boundary points shrink to a continuous driver
solves the radial Loewner equation, inside the disk and at boundary points off the driver
(`Fam.ode`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib

structure DiskStep (P : ℂ → ℂ) (d : ℝ) : Prop where
  diff : DifferentiableOn ℂ P (ball 0 1)
  cont : ContinuousOn P (closedBall 0 1)
  maps : ∀ y : ℂ, ‖y‖ < 1 → ‖P y‖ < 1
  zero : P 0 = 0
  ne : ∀ y : ℂ, ‖y‖ ≤ 1 → y ≠ 0 → P y ≠ 0
  der : deriv P 0 = (Real.exp (-d) : ℂ)

def kr (x w : ℂ) : ℂ := (x+w)/(x-w)

theorem kr_eq {x w : ℂ} (hx : ‖x‖ = 1) : kr x w = radQ (w * conj x) := by
  have h0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : x * conj x = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hx]; simp
  have h2 : conj x = x⁻¹ := eq_inv_of_mul_eq_one_right h1
  unfold kr radQ
  rw [h2]
  rcases eq_or_ne x w with rfl | hw
  · simp [h0]
  · have h3 : x - w ≠ 0 := sub_ne_zero.2 hw
    have h4 : 1 - w*x⁻¹ ≠ 0 := by
      intro h; apply h3
      have : (1 - w*x⁻¹)*x = x - w := by field_simp
      rw [← this,h,zero_mul]
    field_simp

theorem kr_sub {x x' w : ℂ} (h : x ≠ w) (h' : x' ≠ w) :
    kr x w - kr x' w = 2*w*(x'-x)/((x-w)*(x'-w)) := by
  have h1 := sub_ne_zero.2 h
  have h2 := sub_ne_zero.2 h'
  unfold kr; field_simp; ring

namespace DiskStep
variable {P : ℂ → ℂ} {d : ℝ} (s : DiskStep P d)
include s

theorem le {y : ℂ} (hy : ‖y‖ ≤ 1) : ‖P y‖ ≤ 1 := by
  have h1 : MapsTo P (closure (ball 0 1)) (closure (ball 0 1)) :=
    MapsTo.closure_of_continuousOn (fun y hy => by simpa using s.maps y (by simpa using hy))
      (by rw [closure_ball _ one_ne_zero]; exact s.cont)
  rw [closure_ball _ one_ne_zero] at h1
  simpa using h1 (show y ∈ closedBall 0 1 by simpa using hy)

theorem schwarz {y : ℂ} (hy : ‖y‖ < 1) : ‖P y‖ ≤ ‖y‖ := by
  have := Complex.dist_le_dist_of_mapsTo_ball (f := P) (c := 0) (R := 1) (z := y) s.diff
    (fun y hy => by rw [s.zero]; simpa using (s.maps y (by simpa using hy)).le) (by simpa using hy)
  simpa [s.zero] using this

theorem nonneg : 0 ≤ d := by
  have h := Complex.norm_deriv_le_one_of_mapsTo_ball (f := P) (c := 0) (R := 1) s.diff
    (fun y hy => by rw [s.zero]; simpa using (s.maps y (by simpa using hy)).le) one_pos
  rw [s.der,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at h
  linarith [Real.exp_le_one_iff.1 h]

theorem exists_log : ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (ball 0 1) ∧ Q 0 = d ∧
    (∀ w ∈ ball (0 : ℂ) 1, P w = w * Complex.exp (-Q w)) ∧ ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (Q w).re := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let p : ℂ → ℂ := fun w => (Real.exp d : ℂ) * dslope P 0 w
  have hE : (Real.exp d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hp : DifferentiableOn ℂ p (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, p w ≠ 0) ∧ p 0 = 1 := by
    refine ⟨((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 s.diff).const_mul _,fun w hw => ?_,?_⟩
    · refine mul_ne_zero hE ?_
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [dslope_same,s.der]; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
      · rw [dslope_of_ne _ hw0,slope_def_field,s.zero,sub_zero,sub_zero]
        exact div_ne_zero (s.ne w (by simpa using ball_subset_closedBall hw) hw0) hw0
    · show (Real.exp d : ℂ) * dslope P 0 0 = 1
      rw [dslope_same,s.der,← Complex.ofReal_mul,← Real.exp_add]; simp
  obtain ⟨hd,hz,he⟩ := logD_spec hp
  have hP : ∀ w ∈ ball (0 : ℂ) 1, P w = w * Complex.exp (-(d - logD p w)) := fun w hw => by
    rw [neg_sub,Complex.exp_sub,he w hw,← Complex.ofReal_exp]
    show P w = w*((Real.exp d : ℂ) * dslope P 0 w/_)
    rw [mul_div_cancel_left₀ _ hE]
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [s.zero,zero_mul]
    · rw [dslope_of_ne _ hw0,slope_def_field,s.zero,sub_zero,sub_zero,mul_div_cancel₀ _ hw0]
  refine ⟨fun w => d - logD p w,hd.const_sub _,by simp [hz],hP,fun w hw => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simpa [hz] using s.nonneg
  · have h1 := s.schwarz (y := w) (by simpa using hw)
    rw [hP w hw,norm_mul,Complex.norm_exp] at h1
    have h2 : Real.exp (-((d : ℂ) - logD p w)).re ≤ 1 := by
      have := norm_pos_iff.2 hw0
      by_contra! h; nlinarith
    have h3 := Real.exp_le_one_iff.1 h2
    rw [Complex.neg_re] at h3
    linarith

/-- Uniform smallness of the real part near the circle, off the opened points. -/
theorem small {Q : ℂ → ℂ} (hP : ∀ w ∈ ball (0 : ℂ) 1, P w = w * Complex.exp (-Q w)) {x₀ : ℂ} {ε : ℝ}
    (hsupp : ∀ x : ℂ, ‖x‖ = 1 → ‖P x‖ < 1 → ‖x-x₀‖ < ε) {η : ℝ} (hη : 0 < η) :
    ∃ r < 1, ∀ ζ ∈ ball (0 : ℂ) 1, r < ‖ζ‖ → ε ≤ ‖ζ-x₀‖ → (Q ζ).re < η := by
  let Z : Set ℂ := {x ∈ closedBall (0 : ℂ) 1 | ‖P x‖ ≤ Real.exp (-η)} ∩ {x | ε ≤ ‖x-x₀‖}
  have hZ : IsCompact Z := by
    have h1 : IsClosed ({x ∈ closedBall (0 : ℂ) 1 | ‖P x‖ ≤ Real.exp (-η)}) :=
      s.cont.norm.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
    exact (isCompact_closedBall _ _).of_isClosed_subset
      (h1.inter (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)) fun x hx => hx.1.1
  have key : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → ε ≤ ‖ζ-x₀‖ → η ≤ (Q ζ).re → ζ ∈ Z := fun ζ hζ h0 he h => by
    refine ⟨⟨ball_subset_closedBall hζ,?_⟩,he⟩
    show ‖P ζ‖ ≤ _
    rw [hP ζ hζ,norm_mul,Complex.norm_exp,Complex.neg_re]
    have h1 : ‖ζ‖ ≤ 1 := by simpa using ball_subset_closedBall hζ
    calc _ ≤ 1*Real.exp (-(Q ζ).re) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ _ := by rw [one_mul]; exact Real.exp_le_exp.2 (neg_le_neg h)
  rcases Z.eq_empty_or_nonempty with hE | hne
  · refine ⟨0,one_pos,fun ζ hζ h1 he => ?_⟩
    by_contra! h
    have := key ζ hζ (norm_pos_iff.1 h1) he h
    rw [hE] at this; exact this
  · obtain ⟨x,hx,hmax⟩ := hZ.exists_isMaxOn hne continuous_norm.continuousOn
    have hx1 : ‖x‖ < 1 := by
      refine lt_of_le_of_ne (by simpa using hx.1.1) fun h1 => ?_
      have h2 : ‖P x‖ < 1 := (show ‖P x‖ ≤ Real.exp (-η) from hx.1.2).trans_lt (Real.exp_lt_one_iff.2 (by linarith))
      exact absurd (hsupp x h1 h2) (not_lt.2 hx.2)
    refine ⟨‖x‖,hx1,fun ζ hζ h1 he => ?_⟩
    by_contra! h
    exact absurd (hmax (key ζ hζ (norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)) he h)) (not_le.2 h1)

/-- The logarithm is close to the Loewner kernel at interior points. -/
theorem kernel_in {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (ball 0 1)) (h0 : Q 0 = d)
    (hP : ∀ w ∈ ball (0 : ℂ) 1, P w = w * Complex.exp (-Q w)) (hre : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (Q w).re)
    {x₀ : ℂ} (hx₀ : ‖x₀‖ = 1) {ε : ℝ} (hε : 0 < ε) (hsupp : ∀ x : ℂ, ‖x‖ = 1 → ‖P x‖ < 1 → ‖x-x₀‖ < ε)
    {w : ℂ} (hw : ‖w‖ < 1) {r₀ : ℝ} (hr₀ : 0 < r₀) (hwx : r₀ ≤ ‖w-x₀‖) (hεr : 2*ε ≤ r₀) :
    ‖Q w - d*kr x₀ w‖ ≤ 4*ε/r₀^2*d := by
  have hd := s.nonneg
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ := 1-‖w‖ with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨r₁,hr₁,hr₁'⟩ := s.small hP hsupp (η := η*(δ*r₀)/8) (by positivity)
  obtain ⟨r,hr1,hrr,hrw⟩ : ∃ r < 1, r₁ < r ∧ ‖w‖ + δ/2 < r := by
    obtain ⟨r,h1,h2⟩ := exists_between (max_lt hr₁ (show ‖w‖+δ/2 < 1 by linarith))
    exact ⟨r,h2,(le_max_left _ _).trans_lt h1,(le_max_right _ _).trans_lt h1⟩
  have hr0 : 0 < r := by linarith [norm_nonneg w]
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 1 := fun ζ hζ => by
    rw [mem_sphere_zero_iff_norm] at hζ; simpa [hζ] using hr1
  have hQc : ContinuousOn Q (sphere 0 r) := (hQ.mono hsub).continuousOn
  have hrec : ContinuousOn (fun ζ => (((Q ζ).re : ℝ) : ℂ)) (sphere 0 r) :=
    Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hQc)
  have hne : ∀ ζ ∈ sphere (0 : ℂ) r, δ/2 ≤ ‖ζ-w‖ := fun ζ hζ => by
    have := norm_sub_norm_le ζ w
    rw [mem_sphere_zero_iff_norm] at hζ; linarith
  have hnw : ∀ ζ ∈ sphere (0 : ℂ) r, ζ ≠ w := fun ζ hζ h => by
    have := hne ζ hζ; rw [h] at this; simp at this; linarith
  have hx₀w : x₀ ≠ w := by rintro rfl; linarith
  have hKc : ContinuousOn (fun ζ => kr ζ w) (sphere 0 r) :=
    ((continuous_id.add continuous_const).continuousOn).div ((continuous_id.sub continuous_const).continuousOn)
      fun ζ hζ => sub_ne_zero.2 (hnw ζ hζ)
  have h1 := schwarz_formula hQ hr0 hr1 (by rw [h0]; simp) (w := w) (by simp; linarith)
  have h2 := circleAverage_re_eq hQ hr0 hr1
  have hker : ∀ ζ : ℂ, herglotzRieszKernel 0 w ζ = kr ζ w := fun ζ => by
    rw [herglotzRieszKernel_def]; simp [kr]
  have h3 : Real.circleAverage (fun ζ => kr x₀ w * (((Q ζ).re : ℝ) : ℂ)) 0 r = d * kr x₀ w := by
    have h4 : Real.circleAverage (fun ζ => (((Q ζ).re : ℝ) : ℂ)) 0 r = d := by
      have h5 := Complex.ofRealCLM.circleAverage_comp_comm (f := fun ζ => (Q ζ).re) (c := 0) (R := r)
        (ContinuousOn.circleIntegrable hr0.le (Complex.continuous_re.comp_continuousOn hQc))
      rw [h2,h0] at h5
      exact h5.trans (by simp)
    have h6 := Real.circleAverage_fun_smul (a := kr x₀ w) (f := fun ζ => (((Q ζ).re : ℝ) : ℂ)) (c := 0) (R := r)
    simp only [smul_eq_mul] at h6
    rw [h6,h4,mul_comm]
  have hi1 : CircleIntegrable (fun ζ => kr ζ w * (((Q ζ).re : ℝ) : ℂ)) 0 r :=
    ContinuousOn.circleIntegrable hr0.le (hKc.mul hrec)
  have hi2 : CircleIntegrable (fun ζ => kr x₀ w * (((Q ζ).re : ℝ) : ℂ)) 0 r :=
    ContinuousOn.circleIntegrable hr0.le (continuousOn_const.mul hrec)
  have h7 : Q w - d*kr x₀ w = Real.circleAverage (fun ζ => (kr ζ w - kr x₀ w) * (((Q ζ).re : ℝ) : ℂ)) 0 r := by
    simp only [hker,smul_eq_mul] at h1
    rw [h1,← h3,← Real.circleAverage_fun_sub hi1 hi2]
    simp only [sub_mul]
  rw [h7]
  refine norm_circleAverage_le_avg.trans ?_
  have h8 : Real.circleAverage (fun ζ => 4*ε/r₀^2*(Q ζ).re + η) 0 r = 4*ε/r₀^2*d + η := by
    have hrei : CircleIntegrable (fun ζ => 4*ε/r₀^2*(Q ζ).re) 0 r :=
      ContinuousOn.circleIntegrable hr0.le (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hQc))
    rw [Real.circleAverage_fun_add hrei (circleIntegrable_const _ _ _),Real.circleAverage_const]
    have h6 := Real.circleAverage_fun_smul (a := 4*ε/r₀^2) (f := fun ζ => (Q ζ).re) (c := 0) (R := r)
    simp only [smul_eq_mul] at h6
    rw [h6,h2,h0,Complex.ofReal_re]
  rw [← h8]
  refine Real.circleAverage_mono (ContinuousOn.circleIntegrable hr0.le ((hKc.sub continuousOn_const).mul hrec).norm)
    (ContinuousOn.circleIntegrable hr0.le ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hQc)).add
      continuousOn_const)) fun ζ hζ => ?_
  rw [abs_of_pos hr0] at hζ
  have hζn : ‖ζ‖ = r := mem_sphere_zero_iff_norm.1 hζ
  have hx := hre ζ (hsub hζ)
  have h9 := norm_pos_iff.2 (sub_ne_zero.2 (hnw ζ hζ))
  have hx₀n : r₀ ≤ ‖x₀-w‖ := by rwa [norm_sub_rev]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,kr_sub (hnw ζ hζ) hx₀w,norm_div,norm_mul,norm_mul,norm_mul,
    Complex.norm_ofNat]
  rcases lt_or_ge ‖ζ-x₀‖ ε with hc | hc
  · have h10 : r₀/2 ≤ ‖ζ-w‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub w ζ x₀
      rw [norm_sub_rev w ζ] at this
      linarith
    have h11 : 2*‖w‖*‖x₀-ζ‖/(‖ζ-w‖*‖x₀-w‖) ≤ 4*ε/r₀^2 := by
      rw [norm_sub_rev x₀ ζ]
      calc _ ≤ 2*1*ε/(r₀/2*r₀) := by gcongr
        _ = _ := by field_simp; ring
    have := mul_le_mul_of_nonneg_right h11 hx
    linarith
  · have h10 := hr₁' ζ (hsub hζ) (hζn ▸ hrr) hc
    have h11 : 2*‖w‖*‖x₀-ζ‖/(‖ζ-w‖*‖x₀-w‖) ≤ 8/(δ*r₀) := by
      have h12 : ‖x₀-ζ‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      calc _ ≤ 2*1*2/(δ/2*r₀) := by gcongr; exact hne ζ hζ
        _ = _ := by field_simp; ring
    have h13 : 8/(δ*r₀)*(η*(δ*r₀)/8) = η := by field_simp
    have h14 : 0 ≤ 4*ε/r₀^2*(Q ζ).re := by positivity
    have := mul_le_mul h11 h10.le hx (by positivity)
    linarith

/-- **Kernel estimate on the closed disk.** -/
theorem kernel {x₀ : ℂ} (hx₀ : ‖x₀‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hsupp : ∀ x : ℂ, ‖x‖ = 1 → ‖P x‖ < 1 → ‖x-x₀‖ < ε) {w : ℂ} (hw : ‖w‖ ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hwx : r₀ ≤ ‖w-x₀‖) (hεr : 4*ε ≤ r₀) :
    ∃ q : ℂ, P w = w*Complex.exp (-q) ∧ ‖q - d*kr x₀ w‖ ≤ 16*ε/r₀^2*d := by
  obtain ⟨Q,hQ,h0,hP,hre⟩ := s.exists_log
  let u : ℕ → ℂ := fun n => ((1-1/((n : ℝ)+1) : ℝ) : ℂ)*w
  have hu1 : Tendsto u atTop (𝓝 w) := by
    have h1 : Tendsto (fun n : ℕ => 1-1/((n : ℝ)+1)) atTop (𝓝 (1-0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub 1
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const w
    simpa [u] using h2
  have hub : ∀ n, ‖u n‖ < 1 := fun n => by
    have h1 : 0 < 1/((n : ℝ)+1) := by positivity
    have h2 : 1/((n : ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg w]
  have hev : ∀ᶠ n in atTop, r₀/2 ≤ ‖u n-x₀‖ :=
    (((hu1.sub_const x₀).norm).eventually (Ioi_mem_nhds (show r₀/2 < ‖w-x₀‖ by linarith))).mono fun n hn => le_of_lt hn
  have hest : ∀ᶠ n in atTop, ‖Q (u n) - d*kr x₀ (u n)‖ ≤ 16*ε/r₀^2*d := by
    filter_upwards [hev] with n hn
    refine (s.kernel_in hQ h0 hP hre hx₀ hε hsupp (hub n) (half_pos hr₀) hn (by linarith)).trans (le_of_eq ?_)
    field_simp; ring
  have hxw : x₀ - w ≠ 0 := fun h => by
    rw [sub_eq_zero] at h; rw [h] at hwx; simp at hwx; linarith
  have hkr : Tendsto (fun n => d*kr x₀ (u n)) atTop (𝓝 (d*kr x₀ w)) :=
    ((hu1.const_add x₀).div (hu1.const_sub x₀) hxw).const_mul _
  -- a convergent subsequence of the logarithms
  obtain ⟨B,hB⟩ : ∃ B, ∃ᶠ n in atTop, Q (u n) ∈ closedBall (0 : ℂ) B := by
    refine ⟨16*ε/r₀^2*d+(‖(d : ℂ)*kr x₀ w‖+1),Eventually.frequently ?_⟩
    filter_upwards [hest,hkr.norm.eventually (Iio_mem_nhds (lt_add_one _))] with n h1 h2
    have h3 := norm_add_le (Q (u n) - d*kr x₀ (u n)) (d*kr x₀ (u n))
    rw [sub_add_cancel] at h3
    simp only [mem_closedBall_zero_iff]
    have h4 : ‖(d : ℂ)*kr x₀ (u n)‖ < ‖(d : ℂ)*kr x₀ w‖+1 := h2
    linarith
  obtain ⟨q,-,φ,hφ,hq⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq' hB
  refine ⟨q,?_,?_⟩
  · have h1 : Tendsto (fun n => P (u (φ n))) atTop (𝓝 (P w)) :=
      (s.cont w (by simpa using hw)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hu1.comp hφ.tendsto_atTop,Eventually.of_forall fun n => by simpa using (hub (φ n)).le⟩)
    have h2 : Tendsto (fun n => u (φ n)*Complex.exp (-Q (u (φ n)))) atTop (𝓝 (w*Complex.exp (-q))) :=
      (hu1.comp hφ.tendsto_atTop).mul ((Complex.continuous_exp.tendsto _).comp hq.neg)
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact (hP _ (by simpa using hub (φ n))).symm
  · exact le_of_tendsto (hq.sub (hkr.comp hφ.tendsto_atTop)).norm (hφ.tendsto_atTop.eventually hest)

end DiskStep

end IGBlueprint.Lib.N24_3Fin
