import IGBlueprint.Lib.PrintedP16CutoffK3

/-!
# Components cut off by the path: the angle along an arc of good points

`arc_angle`: a holomorphic injective map near an arc of the circle, inside to inside and circle to
circle, turns in increasing order. The angle is the integral of `cis u * deriv f / f`, which is real
on the circle and positive. `arcLift` is the piece `ArcLift`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N74_1Collar (V collar_with_norm)
open IGBlueprint.Lib.N24_3Fin (hull_trace trans_e)

theorem hasDerivAt_cis (u : ℝ) : HasDerivAt cis (cis u * Complex.I) u := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).cexp
  refine (h.congr_deriv ?_ : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I)) _ u)
  simp [cis]

theorem cont_cis : Continuous cis := by unfold cis; fun_prop

theorem cis_mul_neg (u : ℝ) : cis u * cis (-u) = 1 := by
  rw [cis, cis, ← Complex.exp_add]; simp

/-- On the circle `z * deriv f z / f z` is real and positive. -/
theorem angular_pos {f : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hd : DifferentiableOn ℂ f O)
    (hi : InjOn f O) (h1 : ∀ z ∈ O, ‖z‖ < 1 → ‖f z‖ < 1) (h2 : ∀ z ∈ O, ‖z‖ = 1 → ‖f z‖ = 1)
    {u : ℝ} (hu : cis u ∈ O) :
    ∃ a : ℝ, 0 < a ∧ cis u * deriv f (cis u) = a * f (cis u) := by
  have hfd : HasDerivAt f (deriv f (cis u)) (cis u) :=
    (hd.differentiableAt (hO.mem_nhds hu)).hasDerivAt
  have hf1 : ‖f (cis u)‖ = 1 := h2 _ hu (norm_cis_one u)
  have hf0 : f (cis u) ≠ 0 := norm_ne_zero_iff.1 (by rw [hf1]; exact one_ne_zero)
  have hd0 : deriv f (cis u) ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hO hd hi hu
  have hc0 : cis u ≠ 0 := Complex.exp_ne_zero _
  set q : ℂ := cis u * deriv f (cis u) / f (cis u) with hq
  have hqf : cis u * deriv f (cis u) = q * f (cis u) := (div_mul_cancel₀ _ hf0).symm
  have hq0 : q ≠ 0 := div_ne_zero (mul_ne_zero hc0 hd0) hf0
  have hsq : (f (cis u)).re ^ 2 + (f (cis u)).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (f (cis u))
    rw [hf1, Complex.normSq_apply] at this
    linarith
  -- along the circle the modulus is constant, so `q` is real
  have him : q.im = 0 := by
    have hc : HasDerivAt (fun s : ℝ => f (cis s)) (q * Complex.I * f (cis u)) u := by
      have h := hfd.comp_of_eq u (hasDerivAt_cis u) rfl
      refine h.congr_deriv ?_
      linear_combination Complex.I * hqf
    have hn := hc.norm_sq
    have hconst : (fun s : ℝ => ‖f (cis s)‖ ^ 2) =ᶠ[𝓝 u] fun _ => 1 := by
      filter_upwards [(hO.preimage cont_cis).mem_nhds hu] with s hs
      rw [h2 _ hs (norm_cis_one s), one_pow]
    have h0 := hn.unique ((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hconst)
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im] at h0
    ring_nf at h0
    nlinarith [hsq, h0]
  -- along the radius the modulus is at most one inside, so `q` is not negative
  have hre : 0 ≤ q.re := by
    have hr : HasDerivAt (fun s : ℝ => f (s * cis u)) (q * f (cis u)) 1 := by
      have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * cis u) (1 * cis u) 1 :=
        (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const (cis u)
      have h := hfd.comp_of_eq (1 : ℝ) h3 (by simp)
      refine h.congr_deriv ?_
      rw [← hqf]; ring
    have hn := hr.norm_sq
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio (1 : ℝ)) (by simp)).1
      hn.hasDerivWithinAt
    have h4 : (0 : ℝ) ≤ 2 * inner ℝ (f (((1 : ℝ) : ℂ) * cis u)) (q * f (cis u)) := by
      refine ge_of_tendsto hs ?_
      have hcs : Continuous fun s : ℝ => (s : ℂ) * cis u := by fun_prop
      have h5 : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), (s : ℂ) * cis u ∈ O :=
        (hcs.tendsto 1).mono_left nhdsWithin_le_nhds (hO.mem_nhds (by simpa using hu))
      filter_upwards [h5, self_mem_nhdsWithin, Ioo_mem_nhdsLT zero_lt_one] with s hs1 hs2 hs3
      have h6 : ‖(s : ℂ) * cis u‖ < 1 := by
        rw [norm_mul, norm_cis_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hs3.1]
        exact hs2
      have h7 := h1 _ hs1 h6
      rw [slope_def_field]
      refine div_nonneg_of_nonpos ?_ (sub_nonpos.2 (le_of_lt hs2))
      simp only [Complex.ofReal_one, one_mul, hf1]
      nlinarith [norm_nonneg (f ((s : ℂ) * cis u))]
    simp only [Complex.ofReal_one, one_mul, Complex.inner, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] at h4
    ring_nf at h4
    nlinarith [hsq, h4]
  refine ⟨q.re, lt_of_le_of_ne hre fun h => hq0 (Complex.ext h.symm him), ?_⟩
  rw [hqf]
  congr 1
  exact Complex.ext rfl him

theorem arc_angle {f : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hd : DifferentiableOn ℂ f O)
    (hi : InjOn f O) (h1 : ∀ z ∈ O, ‖z‖ < 1 → ‖f z‖ < 1) (h2 : ∀ z ∈ O, ‖z‖ = 1 → ‖f z‖ = 1)
    {α β : ℝ} (hαβ : α ≤ β) (hJ : ∀ u ∈ Icc α β, cis u ∈ O) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc α β) ∧ StrictMonoOn x (Icc α β) ∧
      ∀ u ∈ Icc α β, f (cis u) = cis (x u) := by
  have hf0 : ∀ u ∈ Icc α β, f (cis u) ≠ 0 := fun u hu => norm_ne_zero_iff.1 (by
    rw [h2 _ (hJ u hu) (norm_cis_one u)]; exact one_ne_zero)
  set a : ℝ → ℝ := fun u => (cis u * deriv f (cis u) / f (cis u)).re with ha
  have hap : ∀ u ∈ Icc α β, 0 < a u ∧ cis u * deriv f (cis u) = a u * f (cis u) := fun u hu => by
    obtain ⟨r, hr, he⟩ := angular_pos hO hd hi h1 h2 (hJ u hu)
    have h3 : a u = r := by
      rw [ha]; simp only [he, mul_div_cancel_right₀ _ (hf0 u hu), Complex.ofReal_re]
    rw [h3]; exact ⟨hr, he⟩
  have hac : ContinuousOn a (Icc α β) := by
    have hg : ContinuousOn (fun u : ℝ => cis u) (Icc α β) := cont_cis.continuousOn
    have h3 : ContinuousOn (fun u : ℝ => deriv f (cis u)) (Icc α β) :=
      (hd.deriv hO).continuousOn.comp hg hJ
    have h4 : ContinuousOn (fun u : ℝ => f (cis u)) (Icc α β) := hd.continuousOn.comp hg hJ
    exact Complex.continuous_re.comp_continuousOn ((hg.mul h3).div h4 hf0)
  set A : ℝ → ℝ := IccExtend hαβ ((Icc α β).domRestrict a) with hA
  have hAc : Continuous A := (continuousOn_iff_continuous_domRestrict.1 hac).Icc_extend'
  have hAa : ∀ u ∈ Icc α β, A u = a u := fun u hu => by
    rw [hA]; exact IccExtend_of_mem hαβ _ hu
  set x : ℝ → ℝ := fun u => (f (cis α)).arg + ∫ s in α..u, A s with hx
  have hxd : ∀ u, HasDerivAt x (A u) u := fun u =>
    (hAc.integral_hasStrictDerivAt α u).hasDerivAt.const_add _
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun u => (hxd u).continuousAt
  refine ⟨x, hxc.continuousOn, strictMonoOn_of_deriv_pos (convex_Icc α β) hxc.continuousOn
    fun u hu => ?_, ?_⟩
  · have hu' := interior_subset hu
    rw [(hxd u).deriv, hAa u hu']
    exact (hap u hu').1
  have hα : α ∈ Icc α β := left_mem_Icc.2 hαβ
  have hstart : f (cis α) * cis (-x α) = 1 := by
    have h3 := Complex.norm_mul_exp_arg_mul_I (f (cis α))
    rw [h2 _ (hJ α hα) (norm_cis_one α), Complex.ofReal_one, one_mul] at h3
    have h4 : x α = (f (cis α)).arg := by simp [hx]
    rw [h4, ← cis_mul_neg (f (cis α)).arg]
    congr 1
    exact h3.symm
  have hder : ∀ u ∈ Icc α β, HasDerivAt (fun s : ℝ => f (cis s) * cis (-x s)) 0 u := by
    intro u hu
    have h3 := (hd.differentiableAt (hO.mem_nhds (hJ u hu))).hasDerivAt.comp_of_eq u
      (hasDerivAt_cis u) rfl
    have h4 : HasDerivAt (fun s : ℝ => cis (-x s)) ((-A u) • (cis (-x u) * Complex.I)) u := by
      have h6 : HasDerivAt (fun s => -x s) (-A u) u := (hxd u).neg
      exact HasDerivAt.scomp (g₁ := cis) (h := fun s => -x s) u (hasDerivAt_cis (-x u)) h6
    refine (h3.mul h4).congr_deriv ?_
    have h5 := (hap u hu).2
    rw [hAa u hu, Complex.real_smul]
    simp only [Function.comp_apply]
    push_cast
    linear_combination (Complex.I * cis (-x u)) * h5
  intro u hu
  have h3 := constant_of_has_deriv_right_zero
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt) u hu
  simp only [hstart] at h3
  have h4 := cis_mul_neg (x u)
  have h5 : cis (-x u) ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ h5 (h3.trans h4.symm)

theorem tip_mem_rest {e : PlaneRay} {S t : ℝ} (hg : e.geometricTo S) (ht : t < S) :
    cis (-e.U t) ∈ rest e t S := by
  refine ⟨0, show t + ((0 : ℝ≥0) : ℝ) ≤ S by simpa using ht.le, ?_⟩
  have h2 : (e.inward t).tip 0 = N24_3Fin.psi e t (t + 0) (cis (-e.U (t + 0))) := by
    show radialInv (e.inward t).W 0 (cis ((e.inward t).W 0)) = _
    rw [N24_3Fin.cis_inward, N24_3Fin.psi]
    simp
  rw [h2, add_zero]
  exact (trans_e hg le_rfl ht.le).unique (hull_trace hg ht.le) (N24_3Fin.Trans.refl _)
    (norm_cis_one _).le

theorem arcLift : ArcLift := by
  intro e F S t α β h ht hαβ hlen hgood
  have hJc : IsCompact (cis '' Icc α β) := isCompact_Icc.image cont_cis
  -- the union of the neighbourhoods on which `psi` extends
  set U : Set ℂ := ⋃₀ {N | IsOpen N ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G N ∧
    EqOn G (psi e F t) (N ∩ D) ∧ ∀ x ∈ N ∩ circle, G x ∈ circle} with hU
  have hUo : IsOpen U := isOpen_sUnion fun N hN => hN.1
  have hJU : cis '' Icc α β ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨-, N, G, hN, huN, hG, hE, hG1, -⟩ := hgood u hu
    exact ⟨N, ⟨hN, G, hG, hE, hG1⟩, huN⟩
  obtain ⟨r, hr, hrU⟩ := hJc.exists_thickening_subset_open hUo hJU
  have h2 : 2 * (r / 2) = r := by ring
  have hVU : V α β r ⊆ U := fun z hz => by
    obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.1 hz
    exact hrU (mem_thickening_iff.2 ⟨cis θ, mem_image_of_mem _ hθ, hzθ⟩)
  obtain ⟨Ψ, hΨd, hΨi, hΨe, hΨn⟩ := collar_with_norm (T := psi e F t) (α := α) (β := β)
    (δ := r / 2) (half_pos hr) ((h.psi_diff ht).mono inter_subset_left)
    (fun x hx => mem_D.2 (h.psi_mem ht hx.1).1.1) ((h.psi_inj ht).mono inter_subset_left)
    (fun x hx => (h.psi_mem ht hx.1).1.2) fun W hW hWV => by
      rw [h2] at hWV
      obtain ⟨N, ⟨hN, G, hG, hE, hG1⟩, hWN⟩ := hVU hWV
      exact ⟨G W, mem_sphere_zero_iff_norm.1 (hG1 W ⟨hWN, mem_sphere_zero_iff_norm.2 hW⟩),
        tendsto_ext hN hG hE hWN⟩
  have hVo : IsOpen (V α β (r / 2)) := N74_1Collar.isOpen_V _ _ _
  have hJV : ∀ u ∈ Icc α β, cis u ∈ V α β (r / 2) := fun u hu =>
    N74_1Collar.ball_subset_V hu (mem_ball_self (half_pos hr))
  have hE : EqOn Ψ (psi e F t) (V α β (r / 2) ∩ D) := fun x hx => hΨe ⟨hx.2, hx.1⟩
  refine ⟨⟨_, Ψ, hVo, image_subset_iff.2 hJV, hΨd, hΨi, hE⟩, ?_⟩
  obtain ⟨x, hxc, hxm, hxe⟩ := arc_angle hVo hΨd hΨi (fun z hz => (hΨn z hz).1)
    (fun z hz => (hΨn z hz).2.1) hαβ hJV
  refine ⟨x, hxc, hxm, ?_, fun u hu => ⟨?_, ?_⟩⟩
  · by_contra hge
    have hα := left_mem_Icc.2 hαβ
    obtain ⟨u, hu, hxu⟩ := intermediate_value_Icc hαβ hxc
      (show x α + fullTurn ∈ Icc (x α) (x β) from
        ⟨le_add_of_nonneg_right (by unfold fullTurn; positivity), not_lt.1 hge⟩)
    have h3 : cis (x u) = cis (x α) := by rw [hxu]; exact N74_1Full.cis_add_two_pi _
    rw [← hxe u hu, ← hxe α hα] at h3
    have h4 := hΨi (hJV u hu) (hJV α hα) h3
    rcases hu.1.eq_or_lt with h5 | h5
    · rw [← h5] at hxu
      have : 0 < fullTurn := by unfold fullTurn; positivity
      linarith
    · exact N74_1Full.eq_of_cis_eq ⟨h5, hu.2.trans_lt hlen⟩ h4
  · rw [← hxe u hu]
    exact tendsto_ext hVo hΨd hE (hJV u hu)
  · intro h3
    obtain ⟨hZc, N, G, hN, huN, hG, hGe, -, hoff⟩ := hgood u hu
    have := neBot_circle hZc
    have h4 : G (cis u) = cis (x u) := by
      rw [← hxe u hu]
      exact tendsto_nhds_unique (tendsto_ext hN hG hGe huN) (tendsto_ext hVo hΨd hE (hJV u hu))
    rw [h4, h3] at hoff
    exact hoff (tip_mem_rest h.1 ht)

end IGBlueprint.PrintedIV.Cutoff
