import IGBlueprint.Lib.N50_2FinEsc
import IGBlueprint.Lib.N29_5FinUnif

/-!
# Node 50.2: the lift of a chart to the logarithm of a disk

`A` is a full open region on which `exp` is injective, `M` a chart of the disk, injective on the closed disk, with `M 0 = 0`. `lift_disc`: a chart
`G` of the region `A ∩ exp ⁻¹' M(ball)` has a lift `T` with `M (exp (T z)) = exp (G z)`. It is injective on the closed disk, and its boundary
values in the open half-plane are over points off `exp A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open Complex (exp)

/-- The retraction of the plane onto the closed left half-plane. -/
def lft (z : ℂ) : ℂ := ⟨min z.re 0, z.im⟩

theorem lft_cont : Continuous lft := by
  have : lft = fun z => ((min z.re 0 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [lft]
  rw [this]; fun_prop

theorem lft_mem (z : ℂ) : (lft z).re ≤ 0 := min_le_right _ _
theorem lft_eq {z : ℂ} (h : z.re ≤ 0) : lft z = z := Complex.ext (min_eq_left h) rfl

/-- The retraction of the plane onto the closed disk. -/
def dsc (z : ℂ) : ℂ := ((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ * z

theorem dsc_cont : Continuous dsc := by
  unfold dsc
  refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun z => ?_) continuous_id
  exact_mod_cast (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem dsc_mem (z : ℂ) : dsc z ∈ closedBall (0:ℂ) 1 := by
  have h : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, dsc, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact le_max_right _ _

theorem dsc_eq {z : ℂ} (h : z ∈ closedBall (0:ℂ) 1) : dsc z = z := by
  rw [dsc, max_eq_left (mem_closedBall_zero_iff.1 h)]; simp

theorem exp_ball {t : ℂ} (h : t.re < 0) : exp t ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 h

theorem exp_cball {t : ℂ} (h : t.re ≤ 0) : exp t ∈ closedBall (0:ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_exp]; exact Real.exp_le_one_iff.2 h

section Lft

variable {f : SphereMap} {A : Set ℂ} {M G : ℂ → ℂ}

/-- **The lift.** -/
theorem lift_disc (hA : Full A) (hAo : IsOpen A) (hAi : InjOn exp A)
    (hM : ContinuousOn M (closedBall 0 1)) (hMi : InjOn M (closedBall 0 1)) (hMd : DifferentiableOn ℂ M (ball 0 1)) (hM0 : M 0 = 0)
    (hMo : IsOpen (M '' ball 0 1))
    (hf : Extended f disc (pt '' (A ∩ exp ⁻¹' (M '' ball 0 1)))) (hg : ∀ z ∈ closedBall (0:ℂ) 1, f (pt z) = pt (G z))
    {e : ℂ} (he : e ∈ closedBall (0:ℂ) 1) (hG : exp (G e) = M 1) :
    ∃ T : ℂ → ℂ, ContinuousOn T (closedBall 0 1) ∧ InjOn T (closedBall 0 1) ∧ DifferentiableOn ℂ T (ball 0 1) ∧ T e = 0 ∧
      (∀ z ∈ closedBall (0:ℂ) 1, (T z).re ≤ 0 ∧ M (exp (T z)) = exp (G z)) ∧ (∀ z ∈ ball (0:ℂ) 1, (T z).re < 0) ∧
      ∀ z ∈ sphere (0:ℂ) 1, (T z).re < 0 → exp (G z) ∉ exp '' A := by
  set W := M '' ball 0 1 with hW
  set S := M '' closedBall 0 1 with hS
  have hK : IsCompact (closedBall (0:ℂ) 1) := isCompact_closedBall _ _
  have hSc : IsClosed S := (hK.image_of_continuousOn hM).isClosed
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := mem_closedBall_self zero_le_one
  have hGc := g_cont hf hg
  have hGcl : ∀ z ∈ closedBall (0:ℂ) 1, G z ∈ closure (A ∩ exp ⁻¹' W) := by
    intro z hz
    have h2 : ContinuousWithinAt G (ball 0 1) z := (hGc z hz).mono ball_subset_closedBall
    have h3 : z ∈ closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hz
    exact h2.mem_closure h3 fun w hw => g_mem hf hg hw
  have hGS : ∀ z ∈ closedBall (0:ℂ) 1, exp (G z) ∈ S := fun z hz =>
    closure_minimal (s := A ∩ exp ⁻¹' W) (t := exp ⁻¹' S) (fun w hw => image_mono ball_subset_closedBall hw.2)
      (hSc.preimage Complex.continuous_exp) (hGcl z hz)
  let R := Function.invFunOn M (closedBall 0 1)
  have hRm : ∀ w ∈ S, R w ∈ closedBall (0:ℂ) 1 := fun w hw => Function.invFunOn_mem hw
  have hRe : ∀ w ∈ S, M (R w) = w := fun w hw => Function.invFunOn_eq hw
  have hRc : ContinuousOn R S := N29_5Fin.continuousOn_invFunOn hK hM hMi
  have hrc : ContinuousOn (fun z => R (exp (G z))) (closedBall 0 1) :=
    hRc.comp (Complex.continuous_exp.comp_continuousOn hGc) hGS
  have hr0 : ∀ z ∈ closedBall (0:ℂ) 1, R (exp (G z)) ≠ 0 := fun z hz h => by
    have := hRe _ (hGS z hz)
    rw [h, hM0] at this
    exact Complex.exp_ne_zero _ this.symm
  have h1 : (1:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  have hre : R (exp (G e)) = 1 := hMi (hRm _ (hGS e he)) h1 ((hRe _ (hGS e he)).trans hG)
  obtain ⟨T, hTc, hTe, hT⟩ := exp_lift dsc_cont dsc_mem (fun z hz => dsc_eq hz) hrc hr0 he (e := 0) (by rw [Complex.exp_zero]; exact hre.symm)
  have hTM : ∀ z ∈ closedBall (0:ℂ) 1, M (exp (T z)) = exp (G z) := fun z hz => by rw [hT z hz]; exact hRe _ (hGS z hz)
  have hTr : ∀ z ∈ closedBall (0:ℂ) 1, (T z).re ≤ 0 := fun z hz => by
    have := hRm _ (hGS z hz)
    rw [← hT z hz, mem_closedBall_zero_iff, Complex.norm_exp] at this
    exact Real.exp_le_one_iff.1 this
  have hTb : ∀ z ∈ ball (0:ℂ) 1, (T z).re < 0 := fun z hz => by
    obtain ⟨w, hw, e1⟩ := (g_mem hf hg hz).2
    have h2 : exp (T z) = w := hMi (exp_cball (hTr z (ball_subset_closedBall hz))) (ball_subset_closedBall hw)
      ((hTM z (ball_subset_closedBall hz)).trans e1.symm)
    rw [← h2, mem_ball_zero_iff, Complex.norm_exp] at hw
    exact Real.exp_lt_one_iff.1 hw
  -- the logarithm of `M`
  obtain ⟨Φ, hΦc, -, hΦ⟩ := exp_lift (S := {t : ℂ | t.re ≤ 0}) (f := fun t => M (exp t)) lft_cont lft_mem (fun z hz => lft_eq hz)
    (hM.comp Complex.continuous_exp.continuousOn fun t ht => exp_cball ht)
    (fun t ht h => Complex.exp_ne_zero t (hMi (exp_cball ht) h0 (h.trans hM0.symm))) (a := 0) (e := Complex.log (M (exp 0))) (by simp)
    (Complex.exp_log fun h => Complex.exp_ne_zero 0 (hMi (exp_cball (by simp)) h0 (h.trans hM0.symm)))
  obtain ⟨n, hn⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq (convex_closedBall (0:ℂ) 1).isPreconnected
    (hΦc.comp_continuousOn hTc.continuousOn) hGc (fun z hz => (hΦ _ (hTr z hz)).trans (hTM z hz))
  have hfull : Full (A ∩ exp ⁻¹' W) :=
    full_inter hA (full_of_esc (esc_of_ray (ray_exp (ray_disc hM hMi hMo) ⟨0, mem_ball_self one_pos, hM0⟩)))
  have hGi := inj_closed hf hg hfull
  refine ⟨T, hTc.continuousOn, fun x hx y hy e1 => hGi hx hy ?_, fun z hz => ?_, hTe, fun z hz => ⟨hTr z hz, hTM z hz⟩, hTb, ?_⟩
  · have h2 := hn x hx
    have h3 := hn y hy
    simp only [Function.comp] at h2 h3
    rw [e1, h3] at h2
    exact (add_right_cancel h2).symm
  · have hz' := ball_subset_closedBall hz
    have hEb := exp_ball (hTb z hz)
    have hMa : AnalyticAt ℂ M (exp (T z)) := (hMd.analyticOnNhd isOpen_ball) _ hEb
    have hφ : HasStrictDerivAt (fun t => M (exp t)) (deriv M (exp (T z)) * exp (T z)) (T z) :=
      hMa.hasStrictDerivAt.comp (T z) (Complex.hasStrictDerivAt_exp _)
    have hne : deriv M (exp (T z)) * exp (T z) ≠ 0 := mul_ne_zero
      (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hMd (hMi.mono ball_subset_closedBall) hEb) (Complex.exp_ne_zero _)
    have hl := hφ.eventually_left_inverse hne
    have hli := (hφ.to_localInverse hne).hasDerivAt.differentiableAt
    have hGd : DifferentiableAt ℂ G z := by
      have h2 := hf.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [hg z hz']; exact OnePoint.coe_ne_infty _)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      show G w = value (f (pt w))
      rw [hg w (ball_subset_closedBall hw)]; rfl
    refine DifferentiableAt.differentiableWithinAt ?_
    have h3 : DifferentiableAt ℂ (fun w => hφ.localInverse _ _ _ hne (exp (G w))) z := by
      refine DifferentiableAt.comp (g := hφ.localInverse _ _ _ hne) z ?_ hGd.cexp
      rw [← hTM z hz']; exact hli
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hTc.continuousAt.eventually hl, isOpen_ball.mem_nhds hz] with w hw hwb
    rw [← hTM w (ball_subset_closedBall hwb)]; exact hw.symm
  · rintro z hz hr ⟨a, ha, e1⟩
    have hz' := sphere_subset_closedBall hz
    have h2 : exp (G z) ∈ W := by rw [← hTM z hz']; exact ⟨_, exp_ball hr, rfl⟩
    have h3 : G z ∉ A := fun h => g_off hf hg hz ⟨h, h2⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1.symm
    have h4 : ContinuousAt (fun w : ℂ => w - m * (2 * π * Complex.I)) (G z) := by fun_prop
    have h5 : ∀ᶠ w in 𝓝 (G z), w - m * (2 * π * Complex.I) ∈ A := h4 (by
      show A ∈ 𝓝 (G z - m * (2 * π * Complex.I))
      rw [hm, add_sub_cancel_right]; exact hAo.mem_nhds ha)
    obtain ⟨w, hw, hwA⟩ := mem_closure_iff_nhds.1 (hGcl z hz') _ h5
    have h6 : w - m * (2 * π * Complex.I) = w := hAi hw hwA.1 (by
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, by push_cast; ring⟩)
    have h7 : (m:ℂ) * (2 * π * Complex.I) = 0 := by linear_combination -h6
    exact h3 (by rw [hm, h7, add_zero]; exact ha)

end Lft

end IGBlueprint.Lib.N50_2Fin
