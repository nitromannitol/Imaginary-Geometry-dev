import IGBlueprint.Lib.N62_4ImReflection
import IGBlueprint.DiskWindow
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Foundations.Loewner.HullKernel
import InteractingSLE.Foundations.Topology.SimplyConnected

/-! 27.5 banks: a disk map of a plane domain extends continuously to an arc of
the circle when a second disk map into the domain sends an arc to its boundary.
The proof reflects the composition of the two maps across the circle. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped ComplexConjugate
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N27_5

/-! ### Existence of the normalized disk map -/

theorem exists_diskMap {V : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V) {a : ℂ} (ha : a ∈ V)
    (hne : V ≠ univ) (hcomp : ∀ b ∉ V, ¬ Bornology.IsBounded (connectedComponentIn Vᶜ b)) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ BijOn φ (ball 0 1) V ∧ φ 0 = a ∧
      0 < (deriv φ 0).re ∧ (deriv φ 0).im = 0 := by
  obtain ⟨φ₀, hbij, hd, ψ, hψbij, hψd, hinv⟩ :=
    QuantumZipper.CA.RMT.riemann_mapping_of_hasHoloSqrt hVo hVc ⟨a, ha⟩ hne
      (QuantumZipper.CA.RMT.hasHoloSqrt_of_unbounded_compl hVo hVc hcomp)
  have hright : ∀ y ∈ ball (0 : ℂ) 1, φ₀ (ψ y) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    rw [hinv hx]
  let e : V ≃ₜ ball (0 : ℂ) 1 :=
    { toFun := fun x => ⟨φ₀ x, hbij.mapsTo x.2⟩
      invFun := fun y => ⟨ψ y, hψbij.mapsTo y.2⟩
      left_inv := fun x => Subtype.ext (hinv x.2)
      right_inv := fun y => Subtype.ext (hright y y.2)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1
        hd.continuousOn).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.1
        hψd.continuousOn).subtype_mk _ }
  haveI : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  haveI : ContractibleSpace V := e.contractibleSpace
  have hsc : IsSimplyConnected V := (inferInstance : SimplyConnectedSpace V)
  obtain ⟨f, hf, hf0, hf'⟩ := InteractingSLE.exists_isConformalBijection_ball_onto hVo
    ⟨⟨a, ha⟩, hVc⟩ hsc hne ha
  have h := Complex.pos_iff.1 hf'
  exact ⟨f, hf.1, hf.2, hf0, h.1, h.2.symm⟩

/-! ### The Möbius map of the half disk chart -/

def halfMob (rot sc : ℝ) (w : ℂ) : ℂ :=
  exp ((rot : ℂ) * I) * (((sc : ℂ) * w - I) / ((sc : ℂ) * w + I))

theorem halfMob_den {sc : ℝ} (hsc : 0 < sc) {w : ℂ} (hw : 0 ≤ w.im) :
    (sc : ℂ) * w + I ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  have h2 : 0 ≤ sc * w.im := mul_nonneg hsc.le hw
  linarith

theorem norm_halfMob_eq (rot sc : ℝ) (w : ℂ) :
    ‖halfMob rot sc w‖ = ‖(sc : ℂ) * w - I‖ / ‖(sc : ℂ) * w + I‖ := by
  rw [halfMob, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_div]

theorem norm_sub_I_sq (z : ℂ) : ‖z - I‖ ^ 2 = ‖z + I‖ ^ 2 - 4 * z.im := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  ring

theorem halfMob_mem_ball {rot sc : ℝ} (hsc : 0 < sc) {w : ℂ} (hw : 0 < w.im) :
    halfMob rot sc w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_halfMob_eq]
  have hd := norm_pos_iff.2 (halfMob_den hsc hw.le)
  rw [div_lt_one hd]
  have h1 := norm_sub_I_sq ((sc : ℂ) * w)
  have h2 : 0 < ((sc : ℂ) * w).im := by
    rw [im_ofReal_mul]; exact mul_pos hsc hw
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

theorem norm_halfMob_real {rot sc : ℝ} (hsc : 0 < sc) (x : ℝ) : ‖halfMob rot sc x‖ = 1 := by
  rw [norm_halfMob_eq]
  have hd := norm_pos_iff.2 (halfMob_den hsc (show 0 ≤ (x : ℂ).im by simp))
  rw [div_eq_one_iff_eq hd.ne']
  have h1 := norm_sub_I_sq ((sc : ℂ) * x)
  have h2 : ((sc : ℂ) * x).im = 0 := by simp
  rw [h2, mul_zero, sub_zero] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem halfMob_differentiableAt {rot sc : ℝ} (hsc : 0 < sc) {w : ℂ} (hw : 0 ≤ w.im) :
    DifferentiableAt ℂ (halfMob rot sc) w := by
  have h := halfMob_den hsc hw
  unfold halfMob
  fun_prop (disch := exact h)

theorem halfMob_injOn {rot sc : ℝ} (hsc : 0 < sc) :
    InjOn (halfMob rot sc) {w : ℂ | 0 ≤ w.im} := by
  intro x hx y hy h
  have hdx := halfMob_den hsc (show 0 ≤ x.im from hx)
  have hdy := halfMob_den hsc (show 0 ≤ y.im from hy)
  have h1 := mul_left_cancel₀ (exp_ne_zero _) h
  rw [div_eq_div_iff hdx hdy] at h1
  have h2 : (2 * I * (sc : ℂ)) * (x - y) = 0 := by linear_combination h1
  have h3 : (2 * I * (sc : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.2 hsc.ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3)

/-! ### A reflected map has nonzero derivative -/

/-- A function analytic at a real point, real on the line near it and with
negative imaginary part above the line, has a nonzero derivative there. -/
theorem deriv_ne_zero_of_im_neg {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (ball 0 r)) (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (G z).im = 0)
    (hneg : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → (G z).im < 0) : deriv G 0 ≠ 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hA : AnalyticAt ℂ G 0 := hG.analyticAt (isOpen_ball.mem_nhds h0)
  have hG0 : (G 0).im = 0 := hreal 0 h0 (by simp)
  have hF : AnalyticAt ℂ (fun z => G z - G 0) 0 := hA.sub analyticAt_const
  have htop : analyticOrderAt (fun z => G z - G 0) 0 ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 (h.and (isOpen_ball.mem_nhds h0))
    set w : ℂ := (ε / 2 : ℝ) * I with hw
    have hwn : dist w 0 < ε := by
      rw [dist_zero_right, hw, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    obtain ⟨h1, h2⟩ := hsub hwn
    have h3 := hneg w h2 (by rw [hw]; simp; linarith)
    rw [sub_eq_zero.1 h1, hG0] at h3
    exact lt_irrefl _ h3
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨u, hu, hu0, heq⟩ := hF.analyticOrderAt_eq_natCast.1 hn.symm
  have hn0 : n ≠ 0 := by
    intro h
    have h1 := heq.self_of_nhds
    rw [h, pow_zero, one_smul] at h1
    exact hu0 (by rw [← h1, sub_self])
  have key : ∀ᶠ z in 𝓝 (0 : ℂ), G z = G 0 + z ^ n * u z := by
    filter_upwards [heq] with z hz
    rw [sub_zero, smul_eq_mul] at hz
    rw [← hz]; ring
  have hray : ∀ e : ℂ, Tendsto (fun t : ℝ => (t : ℂ) * e) (𝓝[>] 0) (𝓝 0) := by
    intro e
    have : Continuous (fun t : ℝ => (t : ℂ) * e) := by fun_prop
    have h := this.tendsto 0
    rw [ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  -- the leading coefficient is real
  have hreal0 : (u 0).im = 0 := by
    have h1 : Tendsto (fun t : ℝ => (u ((t : ℂ) * 1)).im) (𝓝[>] 0) (𝓝 (u 0).im) :=
      (continuous_im.tendsto _).comp (hu.continuousAt.tendsto.comp (hray 1))
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, (u ((t : ℂ) * 1)).im = 0 := by
      filter_upwards [(hray 1).eventually key, (hray 1).eventually (isOpen_ball.mem_nhds h0),
        self_mem_nhdsWithin] with t ht htb htp
      have h3 := hreal _ htb (by simp)
      rw [ht, mul_one, add_im, hG0, zero_add, ← ofReal_pow, im_ofReal_mul] at h3
      rw [mul_one]
      exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ (ne_of_gt htp))
    exact tendsto_nhds_unique_of_eventuallyEq h1 tendsto_const_nhds h2
  have hre0 : (u 0).re ≠ 0 := fun h => hu0 (Complex.ext (by simpa using h) (by simpa using hreal0))
  -- the order is one
  have hn1 : n = 1 := by
    by_contra h1
    have hn2 : 2 ≤ n := by omega
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    set θ : ℝ := Real.pi / (2 * n) with hθ
    have hθ0 : 0 < θ := div_pos Real.pi_pos (by linarith)
    have hθπ : 3 * θ < Real.pi := by
      rw [hθ, mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    have hsign : ∀ (c : ℝ) (s : ℂ), 0 < c → c < Real.pi → exp ((c : ℂ) * I) ^ n = s →
        ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ n * (s * u ((t : ℂ) * exp ((c : ℂ) * I))).im < 0 := by
      intro c s hc hcπ hs
      filter_upwards [(hray (exp ((c : ℂ) * I))).eventually key,
        (hray (exp ((c : ℂ) * I))).eventually (isOpen_ball.mem_nhds h0),
        self_mem_nhdsWithin] with t ht htb htp
      have him : 0 < ((t : ℂ) * exp ((c : ℂ) * I)).im := by
        rw [im_ofReal_mul, exp_ofReal_mul_I_im]
        exact mul_pos htp (Real.sin_pos_of_pos_of_lt_pi hc hcπ)
      have h3 := hneg _ htb him
      rw [ht, add_im, hG0, zero_add, mul_pow, hs, mul_assoc, ← ofReal_pow, im_ofReal_mul] at h3
      exact h3
    have hpow : exp ((θ : ℂ) * I) ^ n = I := by
      rw [← Complex.exp_nat_mul]
      have : (n : ℂ) * ((θ : ℂ) * I) = (Real.pi / 2 : ℝ) * I := by
        have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        rw [hθ]; push_cast; field_simp
      rw [this, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    have hpow3 : exp (((3 * θ : ℝ) : ℂ) * I) ^ n = -I := by
      have : exp (((3 * θ : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) ^ 3 := by
        rw [← Complex.exp_nat_mul]; push_cast; ring_nf
      rw [this, ← pow_mul, mul_comm 3 n, pow_mul, hpow, pow_succ, I_sq]
      ring
    have hlim : ∀ (c : ℝ) (s : ℂ), Tendsto (fun t : ℝ => (s * u ((t : ℂ) * exp ((c : ℂ) * I))).im)
        (𝓝[>] 0) (𝓝 (s * u 0).im) := fun c s =>
      (continuous_im.tendsto _).comp
        ((hu.continuousAt.tendsto.comp (hray _)).const_mul s)
    have h4 : (I * u 0).im ≤ 0 := by
      refine le_of_tendsto (hlim θ I) ?_
      filter_upwards [hsign θ I hθ0 (by linarith) hpow, self_mem_nhdsWithin] with t ht htp
      exact (neg_of_mul_neg_right ht (pow_nonneg (le_of_lt htp) _)).le
    have h5 : (-I * u 0).im ≤ 0 := by
      refine le_of_tendsto (hlim (3 * θ) (-I)) ?_
      filter_upwards [hsign (3 * θ) (-I) (by linarith) hθπ hpow3, self_mem_nhdsWithin] with t ht htp
      exact (neg_of_mul_neg_right ht (pow_nonneg (le_of_lt htp) _)).le
    simp at h4 h5
    exact hre0 (le_antisymm h4 h5)
  have hd : HasDerivAt (fun z => G 0 + z ^ n * u z) (u 0) 0 := by
    rw [hn1]
    simp only [pow_one]
    have h := ((hasDerivAt_id (0 : ℂ)).mul hu.differentiableAt.hasDerivAt).const_add (G 0)
    simpa using h
  rw [(hd.congr_of_eventuallyEq key).deriv]
  exact hu0

/-! ### The boundary extension -/

/-- A holomorphic map which keeps the circle and sends the inside to the inside turns
counterclockwise on the circle. -/
theorem angular_deriv_pos {S : ℂ → ℂ} {ξ d : ℂ} (hξ : ‖ξ‖ = 1) (hd : HasDerivAt S d ξ) (hd0 : d ≠ 0)
    (hS : ‖S ξ‖ = 1) (hin : ∀ᶠ z in 𝓝 ξ, ‖z‖ < 1 → ‖S z‖ < 1)
    (hon : ∀ᶠ z in 𝓝 ξ, ‖z‖ = 1 → ‖S z‖ = 1) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt S (k * S ξ / ξ) ξ := by
  set q : ℂ := d * ξ * conj (S ξ) with hq
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.1 (by rw [hξ]; exact one_ne_zero)
  have hS0 : S ξ ≠ 0 := norm_ne_zero_iff.1 (by rw [hS]; exact one_ne_zero)
  have hSS : S ξ * conj (S ξ) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hS]; norm_num
  have hre : 0 ≤ q.re := by
    have h1 : HasDerivAt (fun z : ℂ => S (z * ξ)) (d * ξ) ((1 : ℝ) : ℂ) := by
      have h0 : HasDerivAt (fun z : ℂ => z * ξ) ξ ((1 : ℝ) : ℂ) := by
        simpa using (hasDerivAt_id ((1 : ℝ) : ℂ)).mul_const ξ
      have hd1 : HasDerivAt S d (((1 : ℝ) : ℂ) * ξ) := by rwa [ofReal_one, one_mul]
      exact HasDerivAt.comp ((1 : ℝ) : ℂ) hd1 h0
    have h3 := h1.comp_ofReal.norm_sq
    have h4 : Tendsto (slope (fun t : ℝ => ‖S ((t : ℂ) * ξ)‖ ^ 2) 1) (𝓝[<] 1)
        (𝓝 (2 * inner ℝ (S (((1 : ℝ) : ℂ) * ξ)) (d * ξ))) :=
      (hasDerivAt_iff_tendsto_slope.1 h3).mono_left
        (nhdsWithin_mono _ fun t (ht : t < 1) => ne_of_lt ht)
    have hc : Tendsto (fun t : ℝ => (t : ℂ) * ξ) (𝓝 1) (𝓝 ξ) := by
      have h : Continuous fun t : ℝ => (t : ℂ) * ξ := by fun_prop
      simpa using h.tendsto 1
    have h5 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 ≤ slope (fun t : ℝ => ‖S ((t : ℂ) * ξ)‖ ^ 2) 1 t := by
      filter_upwards [(hc.eventually hin).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with t ht ht1 ht0
      have htn : ‖(t : ℂ) * ξ‖ < 1 := by
        rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        exact ht1
      have h6 : ‖S ((t : ℂ) * ξ)‖ < 1 := ht htn
      rw [slope_def_field, ofReal_one, one_mul, hS]
      refine div_nonneg_of_nonpos ?_ (sub_nonpos.2 (le_of_lt ht1))
      nlinarith [norm_nonneg (S ((t : ℂ) * ξ))]
    have h6 := ge_of_tendsto h4 h5
    rw [Complex.inner, ofReal_one, one_mul, ← hq] at h6
    linarith
  have him : q.im = 0 := by
    have h1 : HasDerivAt (fun z : ℂ => S (ξ * exp (z * I))) (d * (ξ * I)) ((0 : ℝ) : ℂ) := by
      have h0 : HasDerivAt (fun z : ℂ => ξ * exp (z * I)) (ξ * I) ((0 : ℝ) : ℂ) := by
        simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const I).cexp.const_mul ξ
      have hd1 : HasDerivAt S d (ξ * exp (((0 : ℝ) : ℂ) * I)) := by
        rwa [ofReal_zero, zero_mul, exp_zero, mul_one]
      exact HasDerivAt.comp ((0 : ℝ) : ℂ) hd1 h0
    have h3 := h1.comp_ofReal.norm_sq
    have hc : Tendsto (fun t : ℝ => ξ * exp ((t : ℂ) * I)) (𝓝 0) (𝓝 ξ) := by
      have h : Continuous fun t : ℝ => ξ * exp ((t : ℂ) * I) := by fun_prop
      simpa using h.tendsto 0
    have h4 : (fun t : ℝ => ‖S (ξ * exp ((t : ℂ) * I))‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [hc.eventually hon] with t ht
      rw [ht (by rw [norm_mul, hξ, one_mul, norm_exp_ofReal_mul_I]), one_pow]
    have h5 := h3.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq h4)
    rw [Complex.inner, ofReal_zero, zero_mul, exp_zero, mul_one,
      show d * (ξ * I) * conj (S ξ) = q * I by rw [hq]; ring, mul_I_re] at h5
    linarith
  have hq0 : q ≠ 0 := mul_ne_zero (mul_ne_zero hd0 hξ0) ((map_ne_zero _).2 hS0)
  have hqr : ((q.re : ℝ) : ℂ) = q := Complex.ext (by simp) (by simp [him])
  refine ⟨q.re, lt_of_le_of_ne hre fun h => hq0 (by rw [← hqr, ← h, ofReal_zero]), ?_⟩
  have : (q.re : ℂ) * S ξ / ξ = d := by
    rw [hqr, hq, div_eq_iff hξ0]
    linear_combination (d * ξ) * hSS
  rwa [this]

/-- A disk map `φ` onto `V` extends to an arc of the circle when another disk
map `g` into `V` sends an arc to the complement of `V`. -/
theorem exists_boundary_arc {V : Set ℂ} {φ g : ℂ → ℂ} (hVo : IsOpen V)
    (hφd : DifferentiableOn ℂ φ (ball 0 1)) (hφ : BijOn φ (ball 0 1) V)
    (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgm : MapsTo g (ball 0 1) V)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {O : Set ℂ} (hO : O ∈ 𝓝 ζ)
    (hout : ∀ z ∈ O, ‖z‖ = 1 → g z ∉ V) :
    ∃ (T : Set ℂ) (σ : ℂ → ℂ), IsOpen T ∧ (∃ ξ ∈ T, ‖ξ‖ = 1) ∧
      ContinuousOn σ T ∧ InjOn σ T ∧
      ∀ ξ ∈ T, ‖ξ‖ = 1 → σ ξ ∈ O ∧ ‖σ ξ‖ = 1 ∧
        Tendsto φ (𝓝[ball 0 1] ξ) (𝓝 (g (σ ξ))) ∧
        ∃ k : ℝ, 0 < k ∧ HasDerivAt σ (k * σ ξ / ξ) ξ := by
  set c : ℂ → ℂ := fun w => ζ * ((I - w) / (I + w)) with hc
  have hden : ∀ w : ℂ, 0 ≤ w.im → I + w ≠ 0 := by
    intro w hw h
    have h1 := congrArg Complex.im h
    simp at h1
    linarith
  have hcform : ∀ w : ℂ, ‖c w‖ = ‖w - I‖ / ‖w + I‖ := by
    intro w
    simp only [hc]
    rw [norm_mul, hζ, one_mul, norm_div, norm_sub_rev, add_comm I w]
  have hcin : ∀ w : ℂ, 0 < w.im → c w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff, hcform]
    have hd : 0 < ‖w + I‖ := by
      rw [add_comm]; exact norm_pos_iff.2 (hden w hw.le)
    rw [div_lt_one hd]
    have h1 := norm_sub_I_sq w
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hcre : ∀ w : ℂ, w.im = 0 → ‖c w‖ = 1 := by
    intro w hw
    rw [hcform]
    have hd : 0 < ‖w + I‖ := by
      rw [add_comm]; exact norm_pos_iff.2 (hden w hw.ge)
    rw [div_eq_one_iff_eq hd.ne']
    have h1 := norm_sub_I_sq w
    rw [hw, mul_zero, sub_zero] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  have hcd : ∀ w : ℂ, 0 ≤ w.im → DifferentiableAt ℂ c w := by
    intro w hw
    have h := hden w hw
    simp only [hc]
    fun_prop (disch := exact h)
  have hc0 : c 0 = ζ := by simp [hc, I_ne_zero]
  have hgζ : g ζ ∉ V := hout ζ (mem_of_mem_nhds hO) hζ
  have hL : IsCompact (φ '' closedBall (0 : ℂ) (1 / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hφd.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  have hLV : φ '' closedBall (0 : ℂ) (1 / 2) ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hφ.mapsTo (closedBall_subset_ball (by norm_num) hz)
  -- radius on which the image of `g ∘ c` stays near the boundary of `V`
  have hgζb : ζ ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hζ]
  have hnear : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] ζ, g z ∉ φ '' closedBall (0 : ℂ) (1 / 2) :=
    (hgc ζ hgζb).preimage_mem_nhdsWithin (hL.isClosed.isOpen_compl.mem_nhds fun h => hgζ (hLV h))
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  have hcat : ContinuousAt c 0 := (hcd 0 (by simp)).continuousAt
  have hmem : c ⁻¹' (O ∩ ball ζ δ) ∈ 𝓝 (0 : ℂ) :=
    hcat.preimage_mem_nhds (by rw [hc0]; exact inter_mem hO (ball_mem_nhds _ hδ))
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhds_iff.1 hmem
  set r : ℝ := min r₀ (1 / 2) with hr
  have hr0 : 0 < r := lt_min hr₀ (by norm_num)
  have hcO : ∀ w ∈ ball (0 : ℂ) r, c w ∈ O ∧ c w ∈ ball ζ δ := fun w hw =>
    hr₀s (ball_subset_ball (min_le_left _ _) hw)
  set D : Set ℂ := ball (0 : ℂ) r ∩ QuantumZipper.H with hD
  have hDo : IsOpen D := isOpen_ball.inter QuantumZipper.isOpen_H
  have hDball : ∀ w ∈ D, c w ∈ ball (0 : ℂ) 1 := fun w hw => hcin w hw.2
  have hinv := InteractingSLE.isConformalBijection_invFunOn (V := V) isOpen_ball
    (g := φ) ⟨hφd, hφ⟩
  set h : ℂ → ℂ := invFunOn φ (ball 0 1) ∘ g with hh
  have hhm : MapsTo h (ball 0 1) (ball 0 1) := fun z hz => hinv.2.mapsTo (hgm hz)
  have hφh : ∀ z ∈ ball (0 : ℂ) 1, φ (h z) = g z := fun z hz => hφ.surjOn.rightInvOn_invFunOn (hgm hz)
  have hhi : InjOn h (ball 0 1) := fun x hx y hy e =>
    hgi (ball_subset_closedBall hx) (ball_subset_closedBall hy) (by rw [← hφh x hx, ← hφh y hy, e])
  have hhd : DifferentiableOn ℂ h (ball 0 1) := hinv.1.comp hgd hgm
  set P : ℂ → ℂ := h ∘ c with hP
  have hPd : DifferentiableOn ℂ P D := hhd.comp
    (fun w hw => (hcd w (le_of_lt hw.2)).differentiableWithinAt) hDball
  have hP1 : ∀ w ∈ D, ‖P w‖ < 1 := fun w hw => mem_ball_zero_iff.1 (hhm (hDball w hw))
  have hP0 : ∀ w ∈ D, P w ≠ 0 := by
    intro w hw h0
    have h1 : g (c w) ∈ φ '' closedBall (0 : ℂ) (1 / 2) := by
      refine ⟨0, by simp, ?_⟩
      have := hφh _ (hDball w hw)
      rwa [show h (c w) = 0 from h0] at this
    exact hδs ⟨(hcO w hw.1).2, ball_subset_closedBall (hDball w hw)⟩ h1
  have hsc : IsSimplyConnected D := by
    have hne : D.Nonempty := by
      refine ⟨(r / 2 : ℝ) * I, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith
      · change 0 < (((r / 2 : ℝ) : ℂ) * I).im
        simp; linarith
    have hcv : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
    haveI : ContractibleSpace D := hcv.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace D)
  obtain ⟨Lg, hLg, hexp⟩ :=
    InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected hDo hsc hPd hP0
  have hnorm : ∀ w ∈ D, Real.exp (Lg w).re = ‖P w‖ := fun w hw => by
    rw [← norm_exp, hexp w hw]
  set Q : ℂ → ℂ := fun w => I * Lg w with hQ
  have hQim : ∀ w, (Q w).im = (Lg w).re := fun w => by simp [hQ]
  have hlim : ∀ y : ℝ, (y : ℂ) ∈ ball ((0 : ℝ) : ℂ) r →
      Tendsto (fun z => (Q z).im) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 0) := by
    intro y hy
    rw [ofReal_zero] at hy
    have hcy : ‖c y‖ = 1 := hcre y (by simp)
    have hcyO : c y ∈ O := (hcO y hy).1
    have hgy : g (c y) ∉ V := hout _ hcyO hcy
    have hD' : ∀ᶠ z in 𝓝[QuantumZipper.H] (y : ℂ), z ∈ D :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy)) self_mem_nhdsWithin
    have hPlim : Tendsto (fun z => ‖P z‖) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 1) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · set ρ : ℝ := max a 0 with hρ
        have hρ1 : ρ < 1 := max_lt ha zero_lt_one
        have hK : IsCompact (φ '' closedBall (0 : ℂ) ρ) :=
          (isCompact_closedBall _ _).image_of_continuousOn
            (hφd.continuousOn.mono (closedBall_subset_ball hρ1))
        have hKV : g (c y) ∉ φ '' closedBall (0 : ℂ) ρ := by
          rintro ⟨z, hz, e⟩
          exact hgy (e ▸ hφ.mapsTo (closedBall_subset_ball hρ1 hz))
        have hyb : c y ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hcy]
        have hev : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] (c y), g z ∉ φ '' closedBall (0 : ℂ) ρ :=
          (hgc _ hyb).preimage_mem_nhdsWithin (hK.isClosed.isOpen_compl.mem_nhds hKV)
        have hct : Tendsto c (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝[closedBall (0 : ℂ) 1] (c y)) := by
          refine tendsto_nhdsWithin_iff.2
            ⟨(hcd y (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact ball_subset_closedBall (hcin z hz)
        filter_upwards [hct.eventually hev, hD'] with z hz hzD
        by_contra hcon
        refine hz ⟨P z, ?_, hφh _ (hDball z hzD)⟩
        rw [mem_closedBall_zero_iff]
        exact (not_lt.1 hcon).trans (le_max_left _ _)
      · filter_upwards [hD'] with z hz
        exact (hP1 z hz).trans ha
    have hlog := hPlim.log one_ne_zero
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [hD'] with z hz
    rw [hQim, ← hnorm z hz, Real.log_exp]
  have hQd : DifferentiableOn ℂ Q (ball ((0 : ℝ) : ℂ) r ∩ QuantumZipper.H) := by
    rw [ofReal_zero]
    exact hLg.const_mul I
  obtain ⟨G, hGd, hGQ, hGr⟩ := IGBlueprint.Lib.N62_4.reflection_of_im_limit hr0 hQd hlim
  rw [ofReal_zero] at hGd hGQ hGr
  have hGim : ∀ w ∈ D, (G w).im = (Lg w).re := fun w hw => by rw [hGQ hw, hQim]
  have hGneg : ∀ w ∈ ball (0 : ℂ) r, 0 < w.im → (G w).im < 0 := by
    intro w hw hwi
    have hwD : w ∈ D := ⟨hw, hwi⟩
    rw [hGim w hwD, ← Real.exp_lt_one_iff, hnorm w hwD]
    exact hP1 w hwD
  have hG' : deriv G 0 ≠ 0 := deriv_ne_zero_of_im_neg hr0 hGd hGr hGneg
  -- the extension of `P` across the line
  set R : ℂ → ℂ := fun w => exp (-I * G w) with hR
  have hRP : ∀ w ∈ D, R w = P w := by
    intro w hw
    have : -I * G w = Lg w := by
      rw [hGQ hw]
      simp only [hQ]
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    simp only [hR, this, hexp w hw]
  have hRn : ∀ w, ‖R w‖ = Real.exp (G w).im := fun w => by
    simp [hR, norm_exp]
  -- symmetry of `G`
  have hsym : ∀ w ∈ ball (0 : ℂ) r, G (conj w) = conj (G w) := by
    have hcb : ∀ w ∈ ball (0 : ℂ) r, conj w ∈ ball (0 : ℂ) r := fun w hw => by
      rwa [mem_ball_zero_iff, RCLike.norm_conj, ← mem_ball_zero_iff]
    have hG2 : DifferentiableOn ℂ (fun w => conj (G (conj w))) (ball 0 r) := by
      intro w hw
      have h1 := (hGd.differentiableAt (isOpen_ball.mem_nhds (hcb w hw))).conj_conj
      rw [starRingEnd_self_apply] at h1
      exact h1.differentiableWithinAt
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = conj (G (conj z)) := by
      have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := continuous_ofReal.tendsto 0
          rw [ofReal_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact ofReal_ne_zero.2 ht
      have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, G t = conj (G (conj (t : ℂ))) := by
        have hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, (t : ℂ) ∈ ball (0 : ℂ) r :=
          (ht.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds h0)
        filter_upwards [hb] with t htb
        rw [conj_ofReal, eq_comm, conj_eq_iff_im]
        exact hGr _ htb (by simp)
      exact ht.frequently hev.frequently
    have heq := (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hG2.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected h0 hfreq
    intro w hw
    have h1 : G (conj w) = conj (G (conj (conj w))) := heq (hcb w hw)
    rwa [starRingEnd_self_apply] at h1
  have hsign : ∀ w ∈ ball (0 : ℂ) r, (‖R w‖ < 1 → 0 < w.im) ∧ (‖R w‖ = 1 → w.im = 0) := by
    intro w hw
    rw [hRn, Real.exp_lt_one_iff, Real.exp_eq_one_iff]
    rcases lt_trichotomy w.im 0 with hwi | hwi | hwi
    · have hcw : conj w ∈ ball (0 : ℂ) r := by
        rwa [mem_ball_zero_iff, RCLike.norm_conj, ← mem_ball_zero_iff]
      have h1 := hGneg _ hcw (by rw [conj_im]; linarith)
      rw [hsym w hw, conj_im] at h1
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    · have h1 := hGr w hw hwi
      exact ⟨fun h => by rw [h1] at h; exact (lt_irrefl _ h).elim, fun _ => hwi⟩
    · exact ⟨fun _ => hwi, fun h => absurd h (hGneg w hw hwi).ne⟩
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
  have hGa : AnalyticAt ℂ G 0 := hGd.analyticAt (isOpen_ball.mem_nhds h0b)
  have hRa : AnalyticAt ℂ R 0 := (analyticAt_const.mul hGa).cexp
  have hRd : deriv R 0 = R 0 * (-I * deriv G 0) :=
    ((hGa.differentiableAt.hasDerivAt.const_mul (-I)).cexp).deriv
  have hRd0 : deriv R 0 ≠ 0 := by
    rw [hRd]
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hG')
  have hstrict : HasStrictDerivAt R (deriv R 0) 0 := hRa.hasStrictDerivAt
  set e := (hstrict.hasStrictFDerivAt_equiv hRd0).toOpenPartialHomeomorph R with he
  have hecoe : (e : ℂ → ℂ) = R := (hstrict.hasStrictFDerivAt_equiv hRd0).toOpenPartialHomeomorph_coe
  have h0e : (0 : ℂ) ∈ e.source :=
    (hstrict.hasStrictFDerivAt_equiv hRd0).mem_toOpenPartialHomeomorph_source
  have hRdiff : DifferentiableOn ℂ R (ball 0 r) := (hGd.const_mul (-I)).cexp
  have hRdc : ContinuousOn (deriv R) (ball 0 r) :=
    (hRdiff.analyticOnNhd isOpen_ball).deriv.continuousOn
  set S : Set ℂ := e.source ∩ (ball 0 r ∩ deriv R ⁻¹' {0}ᶜ) with hS
  have hSo : IsOpen S := e.open_source.inter
    (hRdc.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton)
  set T : Set ℂ := e.target ∩ e.symm ⁻¹' S with hT
  have hTo : IsOpen T := e.isOpen_inter_preimage_symm hSo
  have hR0 : R 0 ∈ T := by
    rw [← hecoe]
    refine ⟨e.map_source h0e, ?_⟩
    change e.symm (e 0) ∈ S
    rw [e.left_inv h0e]
    exact ⟨h0e, h0b, hRd0⟩
  have hR01 : ‖R 0‖ = 1 := by
    rw [hRn, hGr 0 h0b (by simp), Real.exp_zero]
  have hRs : ∀ ξ ∈ T, R (e.symm ξ) = ξ := fun ξ hξ => by
    rw [← hecoe]; exact e.right_inv hξ.1
  have hsymmc : ContinuousOn e.symm T := e.continuousOn_symm.mono inter_subset_left
  refine ⟨T, fun ξ => c (e.symm ξ), hTo, ⟨R 0, hR0, hR01⟩, ?_, ?_, ?_⟩
  · intro ξ hξ
    have him : ∀ η ∈ T, ‖η‖ ≤ 1 → 0 ≤ (e.symm η).im := by
      intro η hη hη1
      have h1 := hsign _ hη.2.2.1
      rw [hRs η hη] at h1
      rcases hη1.lt_or_eq with h2 | h2
      · exact (h1.1 h2).le
      · exact (h1.2 h2).ge
    by_cases hξi : -1 < (e.symm ξ).im
    · have hI : I + e.symm ξ ≠ 0 := by
        intro h
        have h1 : ‖e.symm ξ‖ < r := mem_ball_zero_iff.1 hξ.2.2.1
        rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_I] at h1
        exact absurd h1 (not_lt.2 ((min_le_right _ _).trans (by norm_num)))
      have hcc : ContinuousAt c (e.symm ξ) := by
        simp only [hc]
        fun_prop (disch := exact hI)
      exact hcc.comp_continuousWithinAt (hsymmc ξ hξ)
    · have h1 : ‖e.symm ξ‖ < r := mem_ball_zero_iff.1 hξ.2.2.1
      have h2 := (abs_le.1 (abs_im_le_norm (e.symm ξ))).1
      have h3 : r ≤ 1 / 2 := min_le_right _ _
      exact absurd (show -1 < (e.symm ξ).im by linarith) hξi
  · intro x hx y hy hxy
    have hI : ∀ η ∈ T, I + e.symm η ≠ 0 := by
      intro η hη h
      have h1 : ‖e.symm η‖ < r := mem_ball_zero_iff.1 hη.2.2.1
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_I] at h1
      exact absurd h1 (not_lt.2 ((min_le_right _ _).trans (by norm_num)))
    have hζ0 : ζ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hζ
      exact zero_ne_one hζ
    have h1 := mul_left_cancel₀ hζ0 hxy
    rw [div_eq_div_iff (hI x hx) (hI y hy)] at h1
    have h2 : (2 * I) * (e.symm y - e.symm x) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    rw [← hRs x hx, ← hRs y hy, sub_eq_zero.1 h3]
  · intro ξ hξ hξ1
    have hξS : e.symm ξ ∈ ball (0 : ℂ) r := hξ.2.2.1
    have hre : (e.symm ξ).im = 0 := (hsign _ hξS).2 (by rw [hRs ξ hξ]; exact hξ1)
    refine ⟨(hcO _ hξS).1, hcre _ hre, ?_, ?_⟩
    swap
    · have hξ0 : HasDerivAt e.symm (deriv R (e.symm ξ))⁻¹ ξ := by
        refine e.hasDerivAt_symm hξ.1 hξ.2.2.2 ?_
        rw [hecoe]
        exact (hRdiff.differentiableAt (isOpen_ball.mem_nhds hξS)).hasDerivAt
      have hI : I + e.symm ξ ≠ 0 := by
        intro h
        have h1 : ‖e.symm ξ‖ < r := mem_ball_zero_iff.1 hξS
        rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_I] at h1
        exact absurd h1 (not_lt.2 ((min_le_right _ _).trans (by norm_num)))
      have hζ0 : ζ ≠ 0 := by
        intro h
        rw [h, norm_zero] at hζ
        exact zero_ne_one hζ
      have hcd' : HasDerivAt c (ζ * ((-1 * (I + e.symm ξ) - (I - e.symm ξ) * 1) /
          (I + e.symm ξ) ^ 2)) (e.symm ξ) := by
        have h1 : HasDerivAt (fun w : ℂ => I - w) (-1) (e.symm ξ) := by
          simpa using (hasDerivAt_id (e.symm ξ)).const_sub I
        have h2 : HasDerivAt (fun w : ℂ => I + w) 1 (e.symm ξ) := by
          simpa using (hasDerivAt_id (e.symm ξ)).const_add I
        exact (h1.div h2 hI).const_mul ζ
      have hcomp := hcd'.comp ξ hξ0
      have hd0 : ζ * ((-1 * (I + e.symm ξ) - (I - e.symm ξ) * 1) / (I + e.symm ξ) ^ 2) *
          (deriv R (e.symm ξ))⁻¹ ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero hζ0 (div_ne_zero ?_ (pow_ne_zero _ hI)))
          (inv_ne_zero hξ.2.2.2)
        rw [show -1 * (I + e.symm ξ) - (I - e.symm ξ) * 1 = -(2 * I) by ring]
        exact neg_ne_zero.2 (mul_ne_zero two_ne_zero I_ne_zero)
      refine angular_deriv_pos hξ1 hcomp hd0 (hcre _ hre) ?_ ?_
      · filter_upwards [hTo.mem_nhds hξ] with η hη hη1
        have hd : e.symm η ∈ D := by
          refine ⟨hη.2.2.1, (hsign _ hη.2.2.1).1 ?_⟩
          rw [hRs η hη]; exact hη1
        exact mem_ball_zero_iff.1 (hDball _ hd)
      · filter_upwards [hTo.mem_nhds hξ] with η hη hη1
        exact hcre _ ((hsign _ hη.2.2.1).2 (by rw [hRs η hη]; exact hη1))
    have hev : ∀ᶠ η in 𝓝[ball 0 1] ξ, η ∈ T ∧ η ∈ ball (0 : ℂ) 1 :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hTo.mem_nhds hξ)) self_mem_nhdsWithin
    have hD' : ∀ η ∈ T, ‖η‖ < 1 → e.symm η ∈ D := by
      intro η hη hη1
      refine ⟨hη.2.2.1, (hsign _ hη.2.2.1).1 ?_⟩
      rw [hRs η hη]; exact hη1
    have hval : ∀ η ∈ T, ‖η‖ < 1 → φ η = g (c (e.symm η)) := by
      intro η hη hη1
      have hd := hD' η hη hη1
      have h1 : P (e.symm η) = η := by rw [← hRP _ hd, hRs η hη]
      have h2 := hφh _ (hDball _ hd)
      rwa [show h (c (e.symm η)) = η from h1] at h2
    have hcc : ContinuousAt c (e.symm ξ) := (hcd _ hre.ge).continuousAt
    have hsa : ContinuousAt e.symm ξ := hsymmc.continuousAt (hTo.mem_nhds hξ)
    have hlimc : Tendsto (fun η => c (e.symm η)) (𝓝[ball 0 1] ξ)
        (𝓝[closedBall 0 1] (c (e.symm ξ))) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(hcc.tendsto.comp hsa.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hev] with η hη
      exact ball_subset_closedBall (hDball _ (hD' η hη.1 (mem_ball_zero_iff.1 hη.2)))
    have hcξ : c (e.symm ξ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hcre _ hre]
    refine ((hgc _ hcξ).tendsto.comp hlimc).congr' ?_
    filter_upwards [hev] with η hη
    exact (hval η hη.1 (mem_ball_zero_iff.1 hη.2)).symm

/-! ### The half disk chart -/

/-- A half disk chart of `V` whose flat side follows an arc of the boundary. -/
theorem exists_boundary_chart {V : Set ℂ} {φ g : ℂ → ℂ} (hVo : IsOpen V)
    (hφd : DifferentiableOn ℂ φ (ball 0 1)) (hφ : BijOn φ (ball 0 1) V)
    (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgm : MapsTo g (ball 0 1) V)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {O : Set ℂ} (hO : O ∈ 𝓝 ζ)
    (hout : ∀ z ∈ O, ‖z‖ = 1 → g z ∉ V) :
    ∃ rot sc : ℚ, 0 < sc ∧ ∃ σ : ℝ → ℂ, ContinuousOn σ (Ioo (-1) 1) ∧ InjOn σ (Ioo (-1) 1) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, σ x ∈ O ∧ ‖σ x‖ = 1) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto (fun w => φ (halfMob rot sc w))
        (𝓝[IGBlueprint.halfDisk 1] (x : ℂ)) (𝓝 (g (σ x)))) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ k : ℝ, 0 < k ∧ HasDerivAt σ (σ x * (k * I)) x := by
  obtain ⟨T, σ, hTo, ⟨ξ, hξT, hξ1⟩, hσc, hσi, hσ⟩ :=
    exists_boundary_arc hVo hφd hφ hgc hgi hgd hgm hζ hO hout
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 hTo ξ hξT
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, exp ((θ : ℂ) * I) = -ξ := by
    refine ⟨arg (-ξ), ?_⟩
    have h := norm_mul_exp_arg_mul_I (-ξ)
    rwa [norm_neg, hξ1, ofReal_one, one_mul] at h
  have hcont : Continuous fun t : ℝ => exp ((t : ℂ) * I) := by fun_prop
  have hopen : IsOpen ((fun t : ℝ => exp ((t : ℂ) * I)) ⁻¹' ball (-ξ) (ε / 2)) :=
    isOpen_ball.preimage hcont
  obtain ⟨rot, hrot⟩ := Rat.denseRange_cast.exists_mem_open hopen
    ⟨θ, by simp [hθ, mem_ball_self (half_pos hε)]⟩
  obtain ⟨sc, hsc0, hsc⟩ := exists_rat_btwn (lt_min (by linarith : (0 : ℝ) < ε / 4) zero_lt_one)
  have hsc0' : (0 : ℝ) < sc := hsc0
  have hsc' : 0 < sc := by exact_mod_cast hsc0'
  have hM : ∀ x ∈ Ioo (-1 : ℝ) 1, halfMob rot sc x ∈ T := by
    intro x hx
    apply hεT
    set a : ℝ := (rot : ℝ)
    have hd := halfMob_den hsc0' (show 0 ≤ (x : ℂ).im by simp)
    have h1 : ‖halfMob a sc x + exp ((a : ℂ) * I)‖ ≤ 2 * sc := by
      have h2 : halfMob a sc x + exp ((a : ℂ) * I) =
          exp ((a : ℂ) * I) * (2 * ((sc : ℝ) : ℂ) * x / (((sc : ℝ) : ℂ) * x + I)) := by
        unfold halfMob
        field_simp
        ring
      rw [h2, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_div]
      have h3 : 1 ≤ ‖((sc : ℝ) : ℂ) * x + I‖ := by
        have := abs_im_le_norm (((sc : ℝ) : ℂ) * x + I)
        simpa using this
      have h4 : ‖2 * ((sc : ℝ) : ℂ) * x‖ ≤ 2 * sc := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hsc0', Complex.norm_two]
        have : |x| ≤ 1 := abs_le.2 ⟨hx.1.le, hx.2.le⟩
        nlinarith
      exact (div_le_self (norm_nonneg _) h3).trans h4
    rw [mem_ball]
    have h5 : dist (-exp ((a : ℂ) * I)) ξ < ε / 2 := by
      have h6 := mem_ball.1 hrot
      rw [dist_eq_norm] at h6 ⊢
      rw [show -exp ((a : ℂ) * I) - ξ = -(exp ((a : ℂ) * I) - -ξ) by ring, norm_neg]
      exact h6
    have h7 : dist (halfMob a sc x) (-exp ((a : ℂ) * I)) ≤ 2 * sc := by
      rw [dist_eq_norm, sub_neg_eq_add]; exact h1
    have h8 : (sc : ℝ) < ε / 4 := hsc.trans_le (min_le_left _ _)
    linarith [dist_triangle (halfMob a sc x) (-exp ((a : ℂ) * I)) ξ]
  have hM1 : ∀ x : ℝ, ‖halfMob rot sc x‖ = 1 := fun x => norm_halfMob_real hsc0' x
  have hMc : ContinuousOn (fun x : ℝ => halfMob rot sc x) (Ioo (-1) 1) := fun x _ =>
    ((halfMob_differentiableAt hsc0' (show 0 ≤ (x : ℂ).im by simp)).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  refine ⟨rot, sc, hsc', fun x => σ (halfMob rot sc x), hσc.comp hMc hM, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 := hσi (hM x hx) (hM y hy) hxy
    have h2 := halfMob_injOn hsc0' (show 0 ≤ (x : ℂ).im by simp)
      (show 0 ≤ (y : ℂ).im by simp) h1
    exact ofReal_injective h2
  · intro x hx
    exact ⟨(hσ _ (hM x hx) (hM1 x)).1, (hσ _ (hM x hx) (hM1 x)).2.1⟩
  · intro x hx
    refine (hσ _ (hM x hx) (hM1 x)).2.2.1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (halfMob_differentiableAt hsc0'
        (show 0 ≤ (x : ℂ).im by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact halfMob_mem_ball hsc0' hw.1
  · intro x hx
    obtain ⟨k, hk, hd⟩ := (hσ _ (hM x hx) (hM1 x)).2.2.2
    have hw : 0 ≤ (x : ℂ).im := by simp
    have hden := halfMob_den hsc0' hw
    have hden' : ((sc : ℝ) : ℂ) * x - I ≠ 0 := by
      intro h
      have h1 := congrArg Complex.im h
      simp at h1
    have hq : (0 : ℝ) < (sc : ℝ) ^ 2 * x ^ 2 + 1 := by positivity
    set m : ℝ := 2 * sc / ((sc : ℝ) ^ 2 * x ^ 2 + 1) with hm
    have hm0 : 0 < m := div_pos (by positivity) hq
    have hM' : HasDerivAt (halfMob rot sc) (halfMob rot sc x * (I * m)) (x : ℂ) := by
      have h1 : HasDerivAt (fun w : ℂ => ((sc : ℝ) : ℂ) * w - I) ((sc : ℝ) : ℂ) (x : ℂ) := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul ((sc : ℝ) : ℂ)).sub_const I
      have h2 : HasDerivAt (fun w : ℂ => ((sc : ℝ) : ℂ) * w + I) ((sc : ℝ) : ℂ) (x : ℂ) := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul ((sc : ℝ) : ℂ)).add_const I
      have h3 := (h1.div h2 hden).const_mul (exp (((rot : ℝ) : ℂ) * I))
      refine h3.congr_deriv ?_
      have hmc : (m : ℂ) = 2 * ((sc : ℝ) : ℂ) /
          ((((sc : ℝ) : ℂ) * x - I) * (((sc : ℝ) : ℂ) * x + I)) := by
        rw [hm]
        push_cast
        congr 1
        linear_combination ((1 : ℂ)) * I_sq
      unfold halfMob
      rw [hmc]
      field_simp
      ring
    have h4 := (hd.comp (x : ℂ) hM').comp_ofReal
    have h5 : halfMob rot sc x ≠ 0 := by
      intro h
      have := hM1 x
      rw [h, norm_zero] at this
      exact zero_ne_one this
    refine ⟨k * m, mul_pos hk hm0, h4.congr_deriv ?_⟩
    push_cast
    field_simp

end IGBlueprint.Lib.N27_5
