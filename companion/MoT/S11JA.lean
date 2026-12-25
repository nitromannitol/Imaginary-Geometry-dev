import IGBlueprint.Lib.KoebeAreaBound

/-! # 11-J, the elementary bound for univalent maps on a large disk

`univalent_bound`: `g` univalent on `B(0,R)`, `R ≥ 32`, `g(0) = 0`, `g(e) = e` for one `|e| = 1`. Then `|g(z) - z| ≤ 32 |z| (1+|z|) / R`
for `|z| ≤ R/4`. From `|a₂| ≤ 2` by the omitted value transform and the maximum principle for `1/g(z) - 1/z`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open IGBlueprint.Lib

namespace MoT.S11J

/-- `|a₂| ≤ 2` in the form `|f''(0)| ≤ 4`. -/
theorem second_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1)) (h0 : f 0 = 0)
    (h1 : deriv f 0 = 1) : ‖deriv (deriv f) 0‖ ≤ 4 :=
  KoebeBieberbach.secondCoeffBound_of_exterior KoebeAreaBound.norm_first_exterior_coefficient_le_one f hd hi h0 h1

/-- Omitted value transform: `|a₂ + 1/w| ≤ 2` if `w` is not a value. -/
theorem omitted_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hi : InjOn f (ball 0 1)) (h0 : f 0 = 0) (h1 : deriv f 0 = 1)
    {w : ℂ} (hw : w ∉ f '' ball 0 1) : ‖deriv (deriv f) 0 + 2 / w‖ ≤ 4 := by
  have h0D : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hw0 : w ≠ 0 := fun e => hw ⟨0, h0D, h0.trans e.symm⟩
  let d : ℂ → ℂ := fun z => 1 - f z / w
  let g : ℂ → ℂ := fun z => f z / d z
  have hd0 : ∀ z ∈ ball 0 1, d z ≠ 0 := by
    intro z hz e
    apply hw
    refine ⟨z, hz, ?_⟩
    exact (div_eq_iff hw0).mp ((sub_eq_zero.mp e).symm) |>.trans (one_mul w)
  have hdd : DifferentiableOn ℂ d (ball 0 1) := fun z hz => ((hd z hz).div_const w).const_sub 1
  have hgd : DifferentiableOn ℂ g (ball 0 1) := hd.div hdd hd0
  have hgi : InjOn g (ball 0 1) := by
    intro z hz u hu e
    apply hi hz hu
    have he : f z * d u = f u * d z := (div_eq_div_iff (hd0 z hz) (hd0 u hu)).mp e
    dsimp [d] at he
    linear_combination he
  have hd0val : d 0 = 1 := by simp [d, h0]
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hder : ∀ z ∈ ball 0 1, deriv g z = deriv f z / d z ^ 2 := by
    intro z hz
    have hfz := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdz : HasDerivAt d (0 - deriv f z / w) z :=
      (hasDerivAt_const z (1 : ℂ)).sub (hfz.div_const w)
    have hgz := hfz.fun_div hdz (hd0 z hz)
    refine hgz.deriv.trans ?_
    congr 1
    dsimp [d]
    ring
  have hg1 : deriv g 0 = 1 := by rw [hder 0 h0D, h1, hd0val]; norm_num
  have hnf := isOpen_ball.mem_nhds h0D
  have hdf := ((hd.deriv isOpen_ball).differentiableAt hnf).hasDerivAt
  have hdz : HasDerivAt d (-(1 : ℂ) / w) 0 := by
    have hf0 := (hd.differentiableAt hnf).hasDerivAt
    rw [h1] at hf0
    have h := HasDerivAt.const_sub 1 (hf0.div_const w)
    rw [neg_div] at *
    exact h
  have hq := hdf.fun_div (hdz.fun_pow 2) (pow_ne_zero 2 (hd0 0 h0D))
  have heq : deriv g =ᶠ[𝓝 0] fun z => deriv f z / d z ^ 2 := by
    filter_upwards [hnf] with z hz
    exact hder z hz
  have hsec : deriv (deriv g) 0 = deriv (deriv f) 0 + 2 / w := by
    rw [heq.deriv_eq, hq.deriv, h1, hd0val]
    norm_num
    ring
  rw [← hsec]
  exact second_le hgd hgi hg0 hg1

/-- `|1/f(w) + a₂| ≤ 2/|w|` for a normalized univalent map. -/
theorem inv_add_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hi : InjOn f (ball 0 1)) (h0 : f 0 = 0) (h1 : deriv f 0 = 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) :
    ‖deriv (deriv f) 0 / 2 + (f w)⁻¹‖ ≤ 2 / ‖w‖ := by
  set r := ‖w‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hw0
  have hr1 : r < 1 := by simpa using hw
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  let g : ℂ → ℂ := fun z => f (r * z) / r
  have hm : MapsTo (fun z : ℂ => (r : ℂ) * z) (ball 0 1) (ball 0 1) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg z]
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hd.comp (differentiableOn_id.const_mul (r : ℂ)) hm).div_const _
  have hgi : InjOn g (ball 0 1) := fun a ha b hb e =>
    mul_left_cancel₀ hrc (hi (hm ha) (hm hb) (by simpa [g, div_left_inj' hrc] using e))
  have hg' : ∀ z ∈ ball (0 : ℂ) 1, deriv g z = deriv f (r * z) := fun z hz => by
    have h2 := (hd.differentiableAt (isOpen_ball.mem_nhds (hm hz))).hasDerivAt
    have h3 : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) z := by simpa using (hasDerivAt_id z).const_mul (r : ℂ)
    have h4 := (h2.comp z h3).div_const (r : ℂ)
    rw [mul_div_assoc, div_self hrc, mul_one] at h4
    exact h4.deriv
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg'' : deriv (deriv g) 0 = r * deriv (deriv f) 0 := by
    have heq : deriv g =ᶠ[𝓝 0] fun z => deriv f (r * z) := by
      filter_upwards [isOpen_ball.mem_nhds h0D] with z hz using hg' z hz
    rw [heq.deriv_eq, deriv_comp_mul_left (r : ℂ) (deriv f) 0, mul_zero, smul_eq_mul]
  have hom : f w / r ∉ g '' ball 0 1 := by
    rintro ⟨z, hz, e⟩
    have h2 := hi (hm hz) hw (by simpa [g, div_left_inj' hrc] using e)
    have h3 : r * ‖z‖ = r := by
      have := congrArg norm h2
      simpa [abs_of_pos hr0] using this
    have h4 : ‖z‖ < 1 := by simpa using hz
    nlinarith
  have h := omitted_le hgd hgi (by simp [g, h0]) (by rw [hg' 0 h0D, mul_zero, h1]) hom
  have e : deriv (deriv g) 0 + 2 / (f w / r) = (2 * r : ℝ) * (deriv (deriv f) 0 / 2 + (f w)⁻¹) := by
    rw [hg'', div_div_eq_mul_div, div_eq_mul_inv]; push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  rw [le_div_iff₀ hr0]
  linarith

/-- `|f(w) - w| ≤ 16 |w|²` for `|w| ≤ 1/4` and a normalized univalent map `f`. -/
theorem norm_sub_le_sq {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hi : InjOn f (ball 0 1)) (h0 : f 0 = 0) (h1 : deriv f 0 = 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ‖f w - w‖ ≤ 16 * ‖w‖ ^ 2 := by
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn : ball (0 : ℂ) 1 ∈ 𝓝 0 := isOpen_ball.mem_nhds h0D
  set φ := dslope f 0 with hφ
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := Koebe.differentiableOn_phi hd
  have hφ0 : φ 0 = 1 := Koebe.phi_zero h1
  have hfφ : ∀ z, f z = z * φ z := Koebe.eq_mul_dslope h0
  have hφne : ∀ z ∈ ball (0 : ℂ) 1, φ z ≠ 0 := fun z hz e => by
    have h2 : z = 0 := hi hz h0D (by rw [hfφ z, e, mul_zero, h0])
    rw [h2, hφ0] at e; exact one_ne_zero e
  have hφ' : DifferentiableAt ℂ φ 0 := hφd.differentiableAt hn
  have hφ'' : DifferentiableAt ℂ (deriv φ) 0 := (hφd.deriv isOpen_ball).differentiableAt hn
  have hsec : deriv (deriv f) 0 = 2 * deriv φ 0 := by
    have heq : deriv f =ᶠ[𝓝 0] fun z => φ z + z * deriv φ z := by
      filter_upwards [hn] with z hz using Koebe.deriv_eq hd h0 hz
    have h2 := hφ'.hasDerivAt.add ((hasDerivAt_id (0 : ℂ)).mul hφ''.hasDerivAt)
    rw [heq.deriv_eq]
    refine (HasDerivAt.deriv h2).trans ?_
    simp; ring
  set ψ : ℂ → ℂ := fun z => (φ z)⁻¹ with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := hφd.inv hφne
  have hψ0 : ψ 0 = 1 := by simp [hψ, hφ0]
  have hψ' : deriv ψ 0 = -deriv φ 0 := by
    have := (hφ'.hasDerivAt.inv (hφne 0 h0D)).deriv
    rw [hφ0] at this
    simp only [one_pow, div_one] at this
    exact this
  set a := deriv φ 0 with ha
  set E : ℂ → ℂ := fun z => dslope ψ 0 z + a with hE
  have hEd : DifferentiableOn ℂ E (ball 0 1) := (Koebe.differentiableOn_phi hψd).add_const _
  have hE0 : E 0 = 0 := by simp [hE, dslope_same, hψ']
  have hEv : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → E z = (deriv (deriv f) 0 / 2 + (f z)⁻¹) - z⁻¹ := fun z hz hz0 => by
    have h3 := hφne z hz
    simp only [hE]
    rw [dslope_of_ne ψ hz0, slope_def_field, hψ0, sub_zero, hsec, hfφ z]
    simp only [hψ]; field_simp; ring
  -- the maximum principle
  have hE3 : ∀ z ∈ ball (0 : ℂ) 1, ‖E z‖ ≤ 3 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have key : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖E z‖ ≤ 3 / r := by
      filter_upwards [Ioo_mem_nhdsLT (show max ‖z‖ (1/2) < 1 from max_lt hz1 (by norm_num))] with r hr
      have hzr : ‖z‖ < r := (le_max_left _ _).trans_lt hr.1
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) ((le_max_right ‖z‖ (1/2)).trans hr.1.le)
      have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
      have hcl : closure (ball (0 : ℂ) r) = closedBall 0 r := closure_ball _ hr0.ne'
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
        ⟨hEd.mono (ball_subset_closedBall.trans hsub), hcl ▸ (hEd.mono hsub).continuousOn⟩ ?_
        (subset_closure (by simpa using hzr))
      intro v hv
      rw [frontier_ball _ hr0.ne', mem_sphere_zero_iff_norm] at hv
      have hv0 : v ≠ 0 := by rintro rfl; simp at hv; linarith
      have hvb : v ∈ ball (0 : ℂ) 1 := by simpa [hv] using hr.2
      rw [hEv v hvb hv0]
      refine (norm_sub_le _ _).trans ?_
      have h3 := inv_add_le hd hi h0 h1 hvb hv0
      rw [norm_inv, hv] at *
      have : 3 / r = 2 / r + r⁻¹ := by field_simp; norm_num
      linarith
    have hlim : Tendsto (fun r : ℝ => 3 / r) (𝓝[<] 1) (𝓝 (3 / 1)) :=
      ((continuousAt_const.div continuousAt_id one_ne_zero).tendsto).mono_left nhdsWithin_le_nhds
    simpa using ge_of_tendsto hlim key
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [h0]
  have hwb : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hS : ‖E w‖ ≤ 3 * ‖w‖ := by
    have h2 : MapsTo E (ball 0 1) (closedBall (E 0) 3) := fun z hz => by
      rw [hE0, mem_closedBall_zero_iff]; exact hE3 z hz
    have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hEd h2 hwb
    rw [hE0] at h3
    simpa using h3
  have ha2 : ‖a‖ ≤ 2 := by
    have := second_le hd hi h0 h1
    rw [hsec, norm_mul] at this
    norm_num at this; linarith
  set e := dslope ψ 0 w with he
  have hee : ‖e‖ ≤ 11 / 4 := by
    have h2 : e = E w - a := by simp [hE, he]
    rw [h2]; refine (norm_sub_le _ _).trans ?_; linarith
  have hφe : (φ w)⁻¹ = 1 + w * e := by
    have := sub_smul_dslope ψ 0 w
    rw [sub_zero, hψ0, smul_eq_mul] at this
    linear_combination -this
  have hden : 5 / 16 ≤ ‖1 + w * e‖ := by
    have h2 : ‖w * e‖ ≤ 11 / 16 := by
      rw [norm_mul]; nlinarith [norm_nonneg w, norm_nonneg e]
    have h3 := norm_sub_norm_le (1 : ℂ) (-(w * e))
    rw [norm_neg, norm_one, sub_neg_eq_add] at h3
    linarith
  have hdne : 1 + w * e ≠ 0 := norm_pos_iff.1 (by linarith)
  have hval : f w - w = -(w ^ 2 * e) / (1 + w * e) := by
    rw [hfφ w, ← inv_inv (φ w), hφe]; field_simp; ring
  rw [hval, norm_div, norm_neg, norm_mul, norm_pow, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hee (sq_nonneg ‖w‖), mul_le_mul_of_nonneg_left hden (sq_nonneg ‖w‖)]

/-- **The explicit bound.** -/
theorem univalent_bound {g : ℂ → ℂ} {R : ℝ} (hR : 32 ≤ R) (hd : DifferentiableOn ℂ g (ball 0 R)) (hi : InjOn g (ball 0 R))
    (h0 : g 0 = 0) {e : ℂ} (he : ‖e‖ = 1) (hge : g e = e) {z : ℂ} (hz : ‖z‖ ≤ R / 4) :
    ‖g z - z‖ ≤ 32 * ‖z‖ * (1 + ‖z‖) / R := by
  have hR0 : 0 < R := by linarith
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  set c := deriv g 0 with hc
  have hc0 : c ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi (mem_ball_self hR0)
  let f : ℂ → ℂ := fun w => g (R * w) / (R * c)
  have hRc' : (R : ℂ) * c ≠ 0 := mul_ne_zero hRc hc0
  have hm : MapsTo (fun w : ℂ => (R : ℂ) * w) (ball 0 1) (ball 0 R) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    nlinarith [norm_nonneg w]
  have hfd : DifferentiableOn ℂ f (ball 0 1) := (hd.comp (differentiableOn_id.const_mul (R : ℂ)) hm).div_const _
  have hfi : InjOn f (ball 0 1) := fun a ha b hb h =>
    mul_left_cancel₀ hRc (hi (hm ha) (hm hb) (by simpa [f, div_left_inj' hRc'] using h))
  have hf1 : deriv f 0 = 1 := by
    have h2 : HasDerivAt g c ((R : ℂ) * 0) := by
      rw [mul_zero]; exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR0))).hasDerivAt
    have h3 : HasDerivAt (fun z : ℂ => (R : ℂ) * z) (R : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)
    have h4 := ((h2.comp 0 h3).div_const ((R : ℂ) * c)).deriv
    refine h4.trans ?_
    rw [mul_comm c, div_self hRc']
  -- the bound in the variables of `g`
  have key : ∀ v : ℂ, ‖v‖ ≤ R / 4 → ‖g v - c * v‖ ≤ 16 * ‖c‖ * ‖v‖ ^ 2 / R := by
    intro v hv
    have hn : ‖v / R‖ = ‖v‖ / R := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    have h2 := norm_sub_le_sq hfd hfi (by simp [f, h0]) hf1 (w := v / R) (by
      rw [hn, div_le_iff₀ hR0]; linarith)
    have h3 : g v - c * v = (R * c) * (f (v / R) - v / R) := by
      simp only [f]; rw [mul_div_cancel₀ _ hRc]; field_simp
    rw [h3, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    rw [hn] at h2
    calc R * ‖c‖ * _ ≤ R * ‖c‖ * (16 * (‖v‖ / R) ^ 2) := by gcongr
      _ = _ := by field_simp
  have h1 := key e (by rw [he]; linarith)
  rw [hge, he] at h1
  have h2 : ‖1 - c‖ ≤ 16 * ‖c‖ / R := by
    have : e - c * e = (1 - c) * e := by ring
    rw [this, norm_mul, he, mul_one] at h1
    simpa using h1
  have h3 : 16 * ‖c‖ / R ≤ ‖c‖ / 2 := by
    rw [div_le_iff₀ hR0]; nlinarith [norm_nonneg c]
  have hc2 : ‖c‖ ≤ 2 := by
    have := norm_sub_norm_le c (c - 1)
    rw [sub_sub_cancel, norm_one, ← norm_neg (c - 1), neg_sub] at this
    linarith
  have h4 := key z hz
  have h5 : g z - z = (g z - c * z) - (1 - c) * z := by ring
  rw [h5]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h6 : 16 * ‖c‖ * ‖z‖ ^ 2 / R ≤ 32 * ‖z‖ ^ 2 / R := by
    gcongr; nlinarith [sq_nonneg ‖z‖]
  have h7 : ‖1 - c‖ * ‖z‖ ≤ 32 * ‖z‖ / R := by
    calc _ ≤ 16 * ‖c‖ / R * ‖z‖ := by gcongr
      _ = 16 * ‖c‖ * ‖z‖ / R := by ring
      _ ≤ _ := by gcongr; nlinarith [norm_nonneg z]
  have h8 : 32 * ‖z‖ * (1 + ‖z‖) / R = 32 * ‖z‖ ^ 2 / R + 32 * ‖z‖ / R := by ring
  linarith

end MoT.S11J
