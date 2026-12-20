import IGBlueprint.Lib.N29_4ArgRead
import IGBlueprint.Lib.N29_4TimeGeometry
import InteractingSLE.Foundations.Loewner.ConformalImage

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Uniform derivative estimate on the high imaginary axis, depending only
on a bound for the physical filled hull. -/
theorem high_deriv_bound {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R r : ℝ} (hR : 0 < R)
    (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < r) :
    ‖deriv (a.g t) (r*I)-1‖ ≤ 2*R/r := by
  have hK0 := prefix_hull ha t
  have hg := actual_mapOut ha t
  have hr0 : 0 < r := (by positivity : 0 < 8*R).trans hr
  let z := (r : ℂ)*I
  have hzN : ‖z‖ = r := by simp [z,norm_mul,abs_of_pos hr0]
  have hzIm : z.im = r := by simp [z,mul_im]
  have hnear (u : ℂ) (hu : u ∈ closedBall z (r/2)) : u ∈ H ∧ 4*R ≤ ‖u‖ := by
    rw [mem_closedBall,dist_eq_norm] at hu
    have h1 := norm_sub_norm_le z (z-u)
    rw [sub_sub_cancel,norm_sub_rev,hzN] at h1
    have h2 := abs_im_le_norm (u-z)
    rw [sub_im,hzIm,abs_le] at h2
    exact ⟨by change 0 < u.im; linarith [h2.1],by linarith⟩
  have hsub : closedBall z (r/2) ⊆ a.exterior t := fun u hu => by
    obtain ⟨hH,hN⟩ := hnear u hu
    rw [exterior_eq_fill ha]
    exact ⟨hH,ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hK) (by simp; linarith)⟩
  have hd : DifferentiableOn ℂ (a.g t) (a.exterior t) := by
    rw [exterior_eq_fill ha]; exact hg.1.1
  have hD : ‖deriv (fun u => a.g t u-u) z‖ ≤ R/(r/2) := by
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
    · refine ((hd.sub differentiableOn_id).mono ?_).diffContOnCl
      rw [closure_ball z (show r/2 ≠ 0 by positivity)]
      exact hsub
    · intro u hu
      obtain ⟨hH,hN⟩ := hnear u (sphere_subset_closedBall hu)
      exact hg.norm_sub_le_of_four_mul_le hK0 (x := 0) hR (by simpa using hK) hH (by simpa using hN)
  have hde : deriv (fun u => a.g t u-u) z = deriv (a.g t) z-1 :=
    ((hd.differentiableAt ((exterior_open ha t).mem_nhds (hsub (mem_closedBall_self (by positivity))))).hasDerivAt.sub
      (hasDerivAt_id z)).deriv
  rw [hde] at hD
  convert hD using 1 <;> ring

/-- The calibrated argument is the principal argument uniformly on the
high imaginary ray whenever the hull is bounded by the stated radius. -/
theorem high_arg_eq {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ} (hR : 0 < R)
    (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) {r : ℝ} (hr : 8*R < r) :
    a.argDeriv t (r*I) = (deriv (a.g t) (r*I)).arg := by
  let U : Set ℝ := Ioi (8*R)
  let Z := fun r : ℝ => (r : ℂ)*I
  have hU : IsPreconnected U := isPreconnected_Ioi
  have hZ : Continuous Z := continuous_ofReal.mul continuous_const
  have hsub : MapsTo Z U (a.exterior t) := by
    intro v hv
    have hv' : 8*R < v := hv
    have hv0 : 0 < v := (by positivity : 0 < 8*R).trans hv'
    rw [exterior_eq_fill ha]
    exact ⟨by change 0 < (Z v).im; simpa [Z,mul_im] using hv0,
      ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hK) (by
        change R < ‖Z v-(0 : ℝ)‖
        simp [Z,norm_mul,abs_of_pos hv0]
        linarith)⟩
  have hpos (v : ℝ) (hv : v ∈ U) : 0 < (deriv (a.g t) (Z v)).re := by
    have hv' : 8*R < v := hv
    have hv0 : 0 < v := (by positivity : 0 < 8*R).trans hv'
    have h1 := high_deriv_bound ha t hR hK hv
    have h2 : 2*R/v < 1/2 := (div_lt_iff₀ hv0).2 (by linarith)
    have hh := abs_re_le_norm (deriv (a.g t) (Z v)-1)
    rw [sub_re,one_re,abs_le] at hh
    exact lt_of_lt_of_le (by linarith) (by linarith [hh.1] : 1-‖deriv (a.g t) (Z v)-1‖ ≤ (deriv (a.g t) (Z v)).re)
  have hd : DifferentiableOn ℂ (deriv (a.g t)) (a.exterior t) := by
    rw [exterior_eq_fill ha]; exact (actual_mapOut ha t).1.1.deriv (prefix_hull ha t).isOpen
  have harg : ContinuousOn (fun v => (deriv (a.g t) (Z v)).arg) U :=
    continuousOn_arg.comp (hd.continuousOn.comp hZ.continuousOn hsub) (fun v hv => Or.inl (hpos v hv))
  have hs := (actual_arg_spec ha t).1
  have hL := hs.1.comp hZ.continuousOn hsub
  obtain ⟨B,hB,hfar⟩ := actual_arg_far ha t
  let v₀ := max B (8*R)+1
  have hv₀ : v₀ ∈ U := by change 8*R < v₀; dsimp [v₀]; linarith [le_max_right B (8*R)]
  have hv₀pos : 0 < v₀ := (by positivity : 0 < 8*R).trans hv₀
  have h0 : a.argDeriv t (Z v₀) = (deriv (a.g t) (Z v₀)).arg :=
    hfar _ (by change 0 < (Z v₀).im; simpa [Z,mul_im] using hv₀pos)
      (by simp [Z,norm_mul,abs_of_pos hv₀pos]; dsimp [v₀]; linarith [le_max_left B (8*R)])
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hphase (v : ℝ) (hv : v ∈ U) : Circle.exp (a.argDeriv t (Z v)) = Circle.exp (deriv (a.g t) (Z v)).arg := by
    apply Subtype.ext
    rw [Circle.coe_exp,Circle.coe_exp]
    have h1 := hs.2 (Z v) (hsub hv)
    exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 h1.1 : (‖deriv (a.g t) (Z v)‖ : ℂ) ≠ 0)
      (h1.2.symm.trans (norm_mul_exp_arg_mul_I _).symm)
  have h : (fun v : U => a.argDeriv t (Z v)) = fun v : U => (deriv (a.g t) (Z v)).arg :=
    Circle.isCoveringMap_exp.eq_of_comp_eq hL.domRestrict harg.domRestrict
      (funext fun v => hphase v v.2) ⟨v₀,hv₀⟩ h0
  exact congrFun h ⟨r,hr⟩

/-- High points stay in the exterior on a bounded physical-prefix window,
where the actual chart and the calibrated argument vary continuously in time. -/
theorem high_read_continuous {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < r) :
    ContinuousOn (fun t => a.g t (r*I)) (Iic T) ∧
      ContinuousOn (fun t => a.argDeriv t (r*I)) (Iic T) := by
  have hr0 : 0 < r := (by positivity : 0 < 8*R).trans hr
  let z := (r : ℂ)*I
  have hzN : ‖z‖ = r := by simp [z,norm_mul,abs_of_pos hr0]
  have hzH : z ∈ H := by change 0 < z.im; simpa [z,mul_im] using hr0
  have hb (t : ℝ≥0) (ht : t ≤ T) : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
    (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
  have hE (t : ℝ≥0) (ht : t ≤ T) : z ∈ a.exterior t := by
    rw [exterior_eq_fill ha]
    exact ⟨hzH,ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hb t ht)
      (by rw [ofReal_zero,sub_zero,hzN]; linarith)⟩
  have hseq (t : ℝ≥0) (ht : t ≤ T) (s : ℕ → ℝ≥0) (hs : Tendsto s atTop (𝓝 t))
      (hsT : ∀ n, s n ≤ T) :
      Tendsto (fun n => a.g (s n) z) atTop (𝓝 (a.g t z)) ∧
        Tendsto (fun n => a.argDeriv (s n) z) atTop (𝓝 (a.argDeriv t z)) := by
    have h := actual_kernel_seq ha ht hs hsT
    refine ⟨h.2.1.tendsto_at (hE t ht),?_⟩
    have h1 := h.2.2.tendsto_at (hE t ht)
    have hp : 0 < (deriv (a.g t) z).re := by
      have hh := abs_re_le_norm (deriv (a.g t) z-1)
      rw [sub_re,one_re,abs_le] at hh
      have hbound := high_deriv_bound ha t hR (hb t ht) hr
      have hsmall : 2*R/r < 1 := (div_lt_iff₀ hr0).2 (by linarith)
      change ‖deriv (a.g t) z-1‖ ≤ 2*R/r at hbound
      linarith [hh.1]
    have h2 := (continuousAt_arg (Or.inl hp)).tendsto.comp h1
    rw [high_arg_eq ha t hR (hb t ht) hr]
    refine h2.congr ?_
    intro n
    exact (high_arg_eq ha (s n) hR (hb _ (hsT n)) hr).symm
  constructor <;> intro t ht
  · rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
    rw [ContinuousAt,tendsto_iff_seq_tendsto]
    intro s hs
    exact (hseq t ht (fun n => (s n : ℝ≥0)) ((continuous_subtype_val.tendsto _).comp hs) (fun n => (s n).2)).1
  · rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
    rw [ContinuousAt,tendsto_iff_seq_tendsto]
    intro s hs
    exact (hseq t ht (fun n => (s n : ℝ≥0)) ((continuous_subtype_val.tendsto _).comp hs) (fun n => (s n).2)).2

/-- A compact filled prefix admits a common radius for all its earlier cuts. -/
theorem bounded_prefix_radius {a : HalfPath} (ha : a.valid) (T : ℝ≥0) :
    ∃ R : ℝ, 0 < R ∧ fillH (a.track T) ⊆ closedBall (0 : ℂ) R := by
  obtain ⟨B,hB⟩ := (prefix_hull ha T).2.1.subset_closedBall (0 : ℂ)
  exact ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),hB.trans (closedBall_subset_closedBall (le_max_left _ _))⟩

/-- The derivative read at any fixed surviving point is continuous in the original clock. -/
theorem surviving_deriv_continuous {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {z : ℂ}
    (hz : z ∈ a.exterior T) : ContinuousOn (fun t => deriv (a.g t) z) (Iic T) := by
  intro t ht
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht,ContinuousAt,tendsto_iff_seq_tendsto]
  intro s hs
  have h := actual_kernel_seq ha (show t ≤ T from ht) ((continuous_subtype_val.tendsto _).comp hs) (fun n => (s n).2)
  exact h.2.2.tendsto_at (exterior_antitone ha ht hz)

end IGBlueprint.Lib.N29_4
