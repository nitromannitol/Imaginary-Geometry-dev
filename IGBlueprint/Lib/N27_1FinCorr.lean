import IGBlueprint.Lib.N27_1FinFlatB

/-!
# Node 27.1: the half-plane chart of a slit domain, flat at two boundary points

`exists_two_flat`: a simply connected domain `Ω` with two local flat boundary charts at distinct
boundary points has a conformal map from `H` that is flat at `0` and at `1` (or `-1`), over the two
points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

/-- A local boundary chart of `Ω` at the point `b`: the upper half of a disk about `x` goes into
`Ω`, the real diameter into the complement. -/
structure BdChart (Ω : Set ℂ) (σ : ℂ → ℂ) (x r : ℝ) : Prop where
  rpos : 0 < r
  diff : DifferentiableOn ℂ σ (ball (x : ℂ) r)
  inj : InjOn σ (ball (x : ℂ) r)
  up : MapsTo σ (H ∩ ball (x : ℂ) r) Ω
  real : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → σ t ∉ Ω

theorem disk_proper {Ω : Set ℂ} (hΩ : IsOpen Ω) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hb : BijOn φ Ω (ball 0 1)) {b : ℂ} (hbΩ : b ∉ Ω) {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᶠ p in 𝓝[Ω] b, ρ < ‖φ p‖ := by
  let e := QuantumZipper.CA.univalentOPH hΩ hφ hb.injOn
  have ht : e.target = ball (0 : ℂ) 1 := hb.image_eq
  have hs := QuantumZipper.CA.differentiableOn_univalentOPH_symm hΩ hφ hb.injOn
  have hc : IsCompact (e.symm '' closedBall (0 : ℂ) ρ) := by
    refine (isCompact_closedBall _ _).image_of_continuousOn (hs.continuousOn.mono ?_)
    rw [hb.image_eq]; exact closedBall_subset_ball hρ
  have hnot : b ∉ e.symm '' closedBall (0 : ℂ) ρ := by
    rintro ⟨w, hw, he⟩
    apply hbΩ
    have h1 : w ∈ e.target := by rw [ht]; exact closedBall_subset_ball hρ hw
    have := e.map_target h1
    rw [he] at this; exact this
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hnot)]
    with p hp hpc
  by_contra h
  exact hpc ⟨φ p, mem_closedBall_zero_iff.2 (not_lt.1 h), e.left_inv hp⟩

/-- The logarithm of the disk map is flat along a local boundary chart. -/
theorem log_flat {Ω : Set ℂ} (hΩ : IsOpen Ω) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hb : BijOn φ Ω (ball 0 1)) {σ : ℂ → ℂ} {x r : ℝ} (hσ : BdChart Ω σ x r) :
    ∃ r' > 0, r' ≤ r ∧ ∃ Λ : ℂ → ℂ, FlatAt Λ x r' ∧
      ∀ z ∈ H ∩ ball (x : ℂ) r', E (Λ z) = φ (σ z) := by
  -- near the real point the disk map is large
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hσ.rpos
  have hten : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r →
      Tendsto σ (𝓝[ball (x : ℂ) r ∩ H] (t : ℂ)) (𝓝[Ω] (σ t)) := fun t ht => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (hσ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using hσ.up ⟨hz.2, hz.1⟩
  have h1 := (hten x hx).eventually (disk_proper hΩ hφ hb (hσ.real x hx) (ρ := 1 / 2) (by norm_num))
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set r' := min r₁ r with hr'
  have hr'0 : 0 < r' := lt_min hr₁ hσ.rpos
  have hsub : ball (x : ℂ) r' ⊆ ball (x : ℂ) r := ball_subset_ball (min_le_right _ _)
  have hne : ∀ z ∈ H ∩ ball (x : ℂ) r', φ (σ z) ≠ 0 := fun z hz h => by
    have := hb₁ z (ball_subset_ball (min_le_left _ _) hz.2) ⟨hsub hz.2, hz.1⟩
    rw [h, norm_zero] at this; norm_num at this
  have hBo : IsOpen (H ∩ ball (x : ℂ) r') := isOpen_H.inter isOpen_ball
  have hBc : Convex ℝ (H ∩ ball (x : ℂ) r') := convex_H.inter (convex_ball _ _)
  have hBn : (H ∩ ball (x : ℂ) r').Nonempty := by
    refine ⟨x + (r' / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · show 0 < ((x : ℂ) + (r' / 2 : ℝ) * Complex.I).im
      simp; linarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hBs : IsSimplyConnected (H ∩ ball (x : ℂ) r') := by
    have : ContractibleSpace (H ∩ ball (x : ℂ) r' : Set ℂ) := hBc.contractibleSpace hBn
    exact (inferInstance : SimplyConnectedSpace (H ∩ ball (x : ℂ) r' : Set ℂ))
  have hcomp : DifferentiableOn ℂ (fun z => φ (σ z)) (H ∩ ball (x : ℂ) r') :=
    hφ.comp (hσ.diff.mono (inter_subset_right.trans hsub)) fun z hz => hσ.up ⟨hz.1, hsub hz.2⟩
  obtain ⟨l, hl, hle⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected
    hBo hBs hcomp hne
  let Λ₀ : ℂ → ℂ := fun z => -Complex.I * l z
  have hE : ∀ z ∈ H ∩ ball (x : ℂ) r', E (Λ₀ z) = φ (σ z) := fun z hz => by
    show Complex.exp (-Complex.I * l z * Complex.I) = _
    rw [show -Complex.I * l z * Complex.I = l z by
      rw [mul_right_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]]
    exact hle z hz
  have hnorm : ∀ z ∈ H ∩ ball (x : ℂ) r', ‖φ (σ z)‖ = Real.exp (-(Λ₀ z).im) := fun z hz => by
    rw [← hE z hz, norm_E]
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_flat_ext (φ := Λ₀) hr'0 (hl.const_mul _) (fun z hz w hw h => by
      have h2 : φ (σ z) = φ (σ w) := by rw [← hE z hz, ← hE w hw, h]
      exact hσ.inj (hsub hz.2) (hsub hw.2)
        (hb.injOn (hσ.up ⟨hz.1, hsub hz.2⟩) (hσ.up ⟨hw.1, hsub hw.2⟩) h2)) (fun z hz => by
      have h2 := mem_ball_zero_iff.1 (hb.mapsTo (hσ.up ⟨hz.1, hsub hz.2⟩))
      rw [hnorm z hz, Real.exp_lt_one_iff] at h2
      show 0 < (Λ₀ z).im
      linarith) (fun t ht => by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h3 : Real.exp (-ε) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      have h4 := ((hten t (hsub ht)).mono_left (nhdsWithin_mono _
        (inter_subset_inter_left H hsub))).eventually
        (disk_proper hΩ hφ hb (hσ.real t (hsub ht)) h3)
      filter_upwards [h4, self_mem_nhdsWithin] with z hz hzm
      have hzm' : z ∈ H ∩ ball (x : ℂ) r' := ⟨hzm.2, hzm.1⟩
      have h5 := mem_ball_zero_iff.1 (hb.mapsTo (hσ.up ⟨hzm.2, hsub hzm.1⟩))
      rw [hnorm z hzm'] at hz h5
      rw [Real.exp_lt_exp] at hz
      rw [Real.exp_lt_one_iff] at h5
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith)
  exact ⟨r', hr'0, min_le_right _ _, Λ, hΛ, fun z hz => by rw [hΛe hz]; exact hE z hz⟩

/-- The Möbius map is flat in the angular coordinate. -/
theorem ang_flat {θ t : ℝ} (h : t - θ ∈ Ioo (-(2 * π)) 0) : ∃ r > 0, FlatAt (ang θ) t r ∧
    ∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r → s - θ ∈ Ioo (-(2 * π)) 0 := by
  have hden : 1 - cis (-θ) * E t ≠ 0 := fun h0 => by
    have h1 : cis (-θ) * E t = E ((t - θ : ℝ) : ℂ) := by
      rw [E_ofReal, E_ofReal]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1] at h0
    have h2 : E ((t - θ : ℝ) : ℂ) = E 0 := by
      rw [show E 0 = 1 by unfold E; simp]; exact (sub_eq_zero.1 h0).symm
    obtain ⟨n, hn⟩ := E_eq h2
    have h3 : t - θ = n * (2 * π) := by
      rw [zero_add] at hn; exact_mod_cast hn
    have hp := Real.pi_pos
    have h4 : (-1 : ℝ) < n := by by_contra h5; nlinarith [h.1, not_lt.1 h5]
    have h5 : (n : ℝ) < 0 := by by_contra h5; nlinarith [h.2, not_lt.1 h5]
    have h6 : (-1 : ℤ) < n := by exact_mod_cast h4
    have h7 : n < (0 : ℤ) := by exact_mod_cast h5
    omega
  have hc : ContinuousAt (fun ζ : ℂ => 1 - cis (-θ) * E ζ) t :=
    (continuous_const.sub (continuous_const.mul E_cont)).continuousAt
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually_ne hden)
  set r := min (min r₁ π) (min (t - θ + 2 * π) (θ - t)) with hr
  have hr0 : 0 < r := lt_min (lt_min hr₁ Real.pi_pos) (lt_min (by linarith [h.1]) (by linarith [h.2]))
  have hrπ : r ≤ π := (min_le_left _ _).trans (min_le_right _ _)
  have hra : r ≤ t - θ + 2 * π := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ θ - t := (min_le_right _ _).trans (min_le_right _ _)
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r → s - θ ∈ Ioo (-(2 * π)) 0 := fun s hs => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨r, hr0, flat_of_analytic hr0 ?_ ?_ ?_ ?_, hreal⟩
  · intro z hz
    have h2 := h₁ z (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)
    have hEd : DifferentiableAt ℂ E z := (E_deriv z).differentiableAt
    exact (((hEd.const_mul _).const_add _).const_mul _ |>.div
      ((hEd.const_mul _).const_sub _) h2).differentiableWithinAt
  · intro z hz w hw he
    have hz1 : ‖E z‖ < 1 := mem_ball_zero_iff.1 (E_mem_D hz.1)
    have hw1 : ‖E w‖ < 1 := mem_ball_zero_iff.1 (E_mem_D hw.1)
    have h2 : E z = E w := by
      rw [← mobI_mob (mob_denom (θ := θ) hz1), ← mobI_mob (mob_denom (θ := θ) hw1)]
      exact congrArg _ he
    obtain ⟨n, hn⟩ := E_eq h2
    have h3 : dist z w < 2 * π := by
      have := dist_triangle_right z w (t : ℂ)
      have a1 := mem_ball.1 hz.2
      have a2 := mem_ball.1 hw.2
      linarith
    have h4 : dist z w = |(n : ℝ)| * (2 * π) := by
      rw [dist_eq_norm, hn]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_intCast, show ((2 : ℂ) * π) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h4] at h3
    have hp := Real.pi_pos
    have h5 : |(n : ℝ)| < 1 := by by_contra h6; nlinarith [not_lt.1 h6]
    have h6 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h5
      exact Int.abs_lt_one_iff.1 this
    rw [hn, h6]; simp
  · intro z hz
    exact mob_mem (mem_ball_zero_iff.1 (E_mem_D hz.1))
  · intro s hs
    rw [ang_real (hreal s hs)]; exact Complex.ofReal_im _

theorem FlatAt.affine {f : ℂ → ℂ} {x r : ℝ} (hf : FlatAt f x r) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    FlatAt (fun z => (c : ℂ) * f z + a) x r := by
  have him : ∀ z : ℂ, ((c : ℂ) * f z + a).im = c * (f z).im := fun z => by simp
  refine ⟨(hf.diff.const_mul _).add_const _, fun z hz w hw h => ?_,
    fun z hz h => by rw [him]; exact mul_pos hc (hf.up z hz h),
    fun z hz h => by rw [him, hf.real z hz h, mul_zero],
    fun z hz h => by rw [him]; exact mul_neg_of_pos_of_neg hc (hf.down z hz h), fun t ht => ?_⟩
  · exact hf.inj hz hw (mul_left_cancel₀ (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0) (add_right_cancel h))
  · have h1 := (((hf.diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt.const_mul
      (c : ℂ)).add_const (a : ℂ)).deriv
    rw [h1, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (hf.pos t ht).1]
    exact ⟨by ring, by rw [zero_mul, sub_zero]; exact mul_pos hc (hf.pos t ht).2⟩

theorem FlatAt.tendsto {f : ℂ → ℂ} {x r : ℝ} (hf : FlatAt f x r) (hr : 0 < r) :
    Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (f x)) :=
  (hf.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).tendsto.mono_left
    nhdsWithin_le_nhds

instance neBot_H (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  refine ⟨x + (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
  · show 0 < ((x : ℂ) + (ε / 2 : ℝ) * Complex.I).im
    simp; linarith
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith

/-- **Two flat boundary points.** -/
theorem exists_two_flat {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩs : IsSimplyConnected Ω) (hne : Ω ≠ univ) {σ₀ σ₁ : ℂ → ℂ} {x₀ r₀ x₁ r₁ : ℝ}
    (h₀ : BdChart Ω σ₀ x₀ r₀) (h₁ : BdChart Ω σ₁ x₁ r₁) (hd : σ₀ x₀ ≠ σ₁ x₁) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ∃ (G k₀ k₁ : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ DifferentiableOn ℂ G H ∧ BijOn G H Ω ∧
      (FlatAt k₀ 0 δ ∧ k₀ 0 = x₀ ∧ MapsTo k₀ (ball 0 δ) (ball (x₀ : ℂ) r₀) ∧
        EqOn G (σ₀ ∘ k₀) (H ∩ ball 0 δ)) ∧
      (FlatAt k₁ s δ ∧ k₁ s = x₁ ∧ MapsTo k₁ (ball (s : ℂ) δ) (ball (x₁ : ℂ) r₁) ∧
        EqOn G (σ₁ ∘ k₁) (H ∩ ball (s : ℂ) δ)) := by
  obtain ⟨z₀, hz₀⟩ := hΩc.nonempty
  obtain ⟨φ, ⟨hφ, hb⟩, -⟩ := InteractingSLE.exists_isConformalBijection_ball hΩ hΩc hΩs hne hz₀
  obtain ⟨ρ₀, hρ₀, hρr₀, Λ₀, hΛ₀, hE₀⟩ := log_flat hΩ hφ hb h₀
  obtain ⟨ρ₁, hρ₁, hρr₁, Λ₁, hΛ₁, hE₁⟩ := log_flat hΩ hφ hb h₁
  -- the two boundary angles differ
  have hdist : ∀ n : ℤ, (Λ₁ x₁).re + n * (2 * π) ≠ (Λ₀ x₀).re := by
    intro n hn
    have hf₁ := hΛ₁.affine one_pos (n * (2 * π))
    set f₁ : ℂ → ℂ := fun z => ((1 : ℝ) : ℂ) * Λ₁ z + ((n * (2 * π) : ℝ) : ℂ) with hf₁d
    have hEf : ∀ z, E (f₁ z) = E (Λ₁ z) := fun z => by
      show E (((1 : ℝ) : ℂ) * Λ₁ z + ((n * (2 * π) : ℝ) : ℂ)) = _
      rw [Complex.ofReal_one, one_mul, E_add]
      have := E_int n
      push_cast
      rw [this, mul_one]
    have hv : f₁ x₁ = Λ₀ x₀ := by
      rw [hΛ₀.value hρ₀, ← hn]
      show ((1 : ℝ) : ℂ) * Λ₁ x₁ + ((n * (2 * π) : ℝ) : ℂ) = _
      rw [hΛ₁.value hρ₁]; push_cast; simp
    obtain ⟨a₀, ha₀, κ₀, hκ₀, hm₀, hi₀, hx₀⟩ := hΛ₀.inverse hρ₀
    obtain ⟨a₁, ha₁, κ₁, hκ₁, hm₁, hi₁, hx₁⟩ := hf₁.inverse hρ₁
    rw [hv] at hκ₁ hm₁ hi₁ hx₁
    set θ := (Λ₀ x₀).re with hθ
    have hθv : Λ₀ x₀ = (θ : ℂ) := hΛ₀.value hρ₀
    rw [hθv] at hx₀ hx₁
    have hσ₀ : ContinuousAt σ₀ (κ₀ θ) := by
      rw [hx₀]
      exact h₀.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h₀.rpos))
    have hσ₁ : ContinuousAt σ₁ (κ₁ θ) := by
      rw [hx₁]
      exact h₁.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h₁.rpos))
    have t₀ := hσ₀.tendsto.comp (hκ₀.tendsto ha₀)
    have t₁ := hσ₁.tendsto.comp (hκ₁.tendsto ha₁)
    rw [hx₀] at t₀
    rw [hx₁] at t₁
    refine hd (tendsto_nhds_unique t₀ (t₁.congr' ?_))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (θ : ℂ) ha₀),
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (θ : ℂ) ha₁)] with u hu hu₀ hu₁
    have m₀ : κ₀ u ∈ H ∩ ball (x₀ : ℂ) ρ₀ := ⟨hκ₀.up u hu₀ hu, hm₀ hu₀⟩
    have m₁ : κ₁ u ∈ H ∩ ball (x₁ : ℂ) ρ₁ := ⟨hκ₁.up u hu₁ hu, hm₁ hu₁⟩
    refine (hb.injOn (h₁.up ⟨m₁.1, ball_subset_ball hρr₁ m₁.2⟩)
      (h₀.up ⟨m₀.1, ball_subset_ball hρr₀ m₀.2⟩) ?_)
    show φ (σ₁ (κ₁ u)) = φ (σ₀ (κ₀ u))
    rw [← hE₀ _ m₀, ← hE₁ _ m₁, hi₀ u hu₀, ← hEf, hi₁ u hu₁]
  -- choose the pole and the scale
  obtain ⟨n, θp, hp₀, hp₁, hsgn⟩ : ∃ (n : ℤ) (θp : ℝ), (Λ₀ x₀).re - θp ∈ Ioo (-(2 * π)) 0 ∧
      (Λ₁ x₁).re + n * (2 * π) - θp ∈ Ioo (-(2 * π)) 0 ∧
      0 < s * ((Λ₁ x₁).re + n * (2 * π) - (Λ₀ x₀).re) := by
    have hp := Real.pi_pos
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : (0 : ℝ) < 2 * π)
      (Λ₁ x₁).re (Λ₀ x₀).re
    rw [zsmul_eq_mul] at hm
    have h1 : (Λ₀ x₀).re < (Λ₁ x₁).re + m * (2 * π) := lt_of_le_of_ne hm.1 (hdist m).symm
    rcases hs with rfl | rfl
    · refine ⟨m, ((Λ₀ x₀).re + ((Λ₁ x₁).re + m * (2 * π))) / 2 + π, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        linarith [hm.2]
    · refine ⟨m - 1, ((Λ₀ x₀).re + ((Λ₁ x₁).re + m * (2 * π))) / 2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        push_cast <;> linarith [hm.2]
  set a := (ang θp (Λ₀ x₀)).re with ha
  set f₁ : ℂ → ℂ := fun z => ((1 : ℝ) : ℂ) * Λ₁ z + ((n * (2 * π) : ℝ) : ℂ) with hf₁d
  have hf₁ : FlatAt f₁ x₁ ρ₁ := hΛ₁.affine one_pos (n * (2 * π))
  have hEf : ∀ z, E (f₁ z) = E (Λ₁ z) := fun z => by
    show E (((1 : ℝ) : ℂ) * Λ₁ z + ((n * (2 * π) : ℝ) : ℂ)) = _
    rw [Complex.ofReal_one, one_mul, E_add]
    have := E_int n
    push_cast
    rw [this, mul_one]
  have hv₁ : f₁ x₁ = (((Λ₁ x₁).re + n * (2 * π) : ℝ) : ℂ) := by
    show ((1 : ℝ) : ℂ) * Λ₁ x₁ + ((n * (2 * π) : ℝ) : ℂ) = _
    rw [hΛ₁.value hρ₁]; push_cast; simp
  set b := (ang θp (f₁ x₁)).re with hbd
  have hab : 0 < s * (b - a) := by
    have e0 := hΛ₀.value hρ₀
    rcases hs with rfl | rfl
    · have := ang_mono hp₀ hp₁ (by linarith)
      rw [hbd, ha, hv₁, e0]; linarith
    · have := ang_mono hp₁ hp₀ (by linarith)
      rw [hbd, ha, hv₁, e0]; linarith
  set c := (s * (b - a))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hab
  have hcb : c * (b - a) = s := by
    have h2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h3 : b - a ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact lt_irrefl _ hab
    have h4 : s ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact lt_irrefl _ hab
    rw [hc]; field_simp; nlinarith
  -- the global map
  let aff : ℂ → ℂ := fun z => (c : ℂ) * z + ((-(c * a) : ℝ) : ℂ)
  let affI : ℂ → ℂ := fun u => ((c⁻¹ : ℝ) : ℂ) * u + (a : ℂ)
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have haI : ∀ u, aff (affI u) = u := fun u => by
    show (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * u + (a : ℂ)) + ((-(c * a) : ℝ) : ℂ) = u
    push_cast; field_simp; ring
  have hIa : ∀ z, affI (aff z) = z := fun z => by
    show ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * z + ((-(c * a) : ℝ) : ℂ)) + (a : ℂ) = z
    push_cast; field_simp; ring
  have hImaff : ∀ z, (aff z).im = c * z.im := fun z => by simp [aff]
  have hImI : ∀ z, (affI z).im = c⁻¹ * z.im := fun z => by simp [affI]
  have hmI : MapsTo affI H H := fun z hz => by
    show 0 < (affI z).im
    rw [hImI]; exact mul_pos (inv_pos.2 hc0) hz
  let e := QuantumZipper.CA.univalentOPH hΩ hφ hb.injOn
  have ht : e.target = ball (0 : ℂ) 1 := hb.image_eq
  have hsym := QuantumZipper.CA.differentiableOn_univalentOPH_symm hΩ hφ hb.injOn
  rw [hb.image_eq] at hsym
  let G : ℂ → ℂ := fun u => e.symm (mobI θp (affI u))
  have hball : ∀ u ∈ H, mobI θp (affI u) ∈ ball (0 : ℂ) 1 := fun u hu =>
    mem_ball_zero_iff.2 (norm_mobI (hmI hu))
  have hGl : ∀ p ∈ Ω, G (aff (mob θp (φ p))) = p := fun p hp => by
    show e.symm (mobI θp (affI (aff (mob θp (φ p))))) = p
    rw [hIa, mobI_mob (mob_denom (mem_ball_zero_iff.1 (hb.mapsTo hp)))]
    exact e.left_inv hp
  have hGr : ∀ u ∈ H, aff (mob θp (φ (G u))) = u := fun u hu => by
    have h1 : φ (G u) = mobI θp (affI u) := e.right_inv (by rw [ht]; exact hball u hu)
    rw [h1, mob_mobI (hmI hu), haI]
  have hGm : MapsTo G H Ω := fun u hu => e.map_target (by rw [ht]; exact hball u hu)
  have hbij : BijOn G H Ω := by
    refine ⟨hGm, fun u hu v hv h => ?_, fun p hp => ⟨aff (mob θp (φ p)), ?_, hGl p hp⟩⟩
    · rw [← hGr u hu, ← hGr v hv, h]
    · show 0 < (aff (mob θp (φ p))).im
      rw [hImaff]
      exact mul_pos hc0 (mob_mem (mem_ball_zero_iff.1 (hb.mapsTo hp)))
  have hGd : DifferentiableOn ℂ G H := by
    refine hsym.comp (t := ball (0 : ℂ) 1) ?_ hball
    have h1 : DifferentiableOn ℂ (mobI θp) H := fun z hz => by
      have h2 : z + Complex.I ≠ 0 := fun h => by
        have h3 := congrArg Complex.im h
        have h4 : 0 < z.im := hz
        simp at h3; linarith
      have h5 : DifferentiableAt ℂ (fun z : ℂ => z - Complex.I) z := by fun_prop
      have h6 : DifferentiableAt ℂ (fun z : ℂ => z + Complex.I) z := by fun_prop
      exact ((h5.div h6 h2).const_mul _).differentiableWithinAt
    exact h1.comp ((differentiableOn_id.const_mul _).add_const _) hmI
  -- the local inverse charts
  have key : ∀ (f : ℂ → ℂ) (x ρ r : ℝ) (σ : ℂ → ℂ) (_ : 0 < ρ) (_ : ρ ≤ r) (_ : FlatAt f x ρ)
      (_ : BdChart Ω σ x r) (_ : ∀ z ∈ H ∩ ball (x : ℂ) ρ, E (f z) = φ (σ z))
      (_ : (f x).re - θp ∈ Ioo (-(2 * π)) 0) (y : ℝ) (_ : c * (ang θp (f x)).re - c * a = y),
      ∃ δ > 0, ∃ k : ℂ → ℂ, FlatAt k y δ ∧ k y = x ∧ MapsTo k (ball (y : ℂ) δ) (ball (x : ℂ) r) ∧
        EqOn G (σ ∘ k) (H ∩ ball (y : ℂ) δ) := by
    intro f x ρ r σ hρ hρr hf hσ hE hθ y hy
    obtain ⟨r₂, hr₂, hang, -⟩ := ang_flat hθ
    have hfx : f x = ((f x).re : ℂ) := hf.value hρ
    have hcf : ContinuousAt f x :=
      hf.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have hnb : f ⁻¹' ball ((f x).re : ℂ) r₂ ∈ 𝓝 (x : ℂ) :=
      hcf.preimage_mem_nhds (by rw [← hfx]; exact ball_mem_nhds _ hr₂)
    obtain ⟨r₃, hr₃, hb₃⟩ := Metric.mem_nhds_iff.1 hnb
    set r₄ := min r₃ ρ
    have hr₄ : 0 < r₄ := lt_min hr₃ hρ
    have hs4 : ball (x : ℂ) r₄ ⊆ ball (x : ℂ) ρ := ball_subset_ball (min_le_right _ _)
    have hcomp : FlatAt (ang θp ∘ f) x r₄ := hang.comp (hf.mono hs4) fun z hz =>
      hb₃ (ball_subset_ball (min_le_left _ _) hz)
    have hm := hcomp.affine hc0 (-(c * a))
    have hval : (c : ℂ) * (ang θp ∘ f) x + ((-(c * a) : ℝ) : ℂ) = y := by
      rw [show (ang θp ∘ f) (x : ℂ) = (((ang θp ∘ f) x).re : ℂ) from hcomp.value hr₄, ← hy]
      push_cast
      simp only [Function.comp_apply]
      ring
    obtain ⟨δ, hδ, k, hk, hkm, hki, hkx⟩ := hm.inverse hr₄
    rw [hval] at hk hkm hki hkx
    rw [Complex.ofReal_re] at hk hkm hki
    refine ⟨δ, hδ, k, hk, hkx, fun u hu => ball_subset_ball hρr (hs4 (hkm hu)), fun u hu => ?_⟩
    have m : k u ∈ H ∩ ball (x : ℂ) ρ := ⟨hk.up u hu.2 hu.1, hs4 (hkm hu.2)⟩
    have h1 : aff (mob θp (φ (σ (k u)))) = u := by
      rw [← hE _ m]
      exact hki u hu.2
    have h2 := hGl (σ (k u)) (hσ.up ⟨m.1, ball_subset_ball hρr m.2⟩)
    rw [h1] at h2
    exact h2
  obtain ⟨δ₀, hδ₀, k₀, hk₀, hkx₀, hkm₀, hke₀⟩ := key Λ₀ x₀ ρ₀ r₀ σ₀ hρ₀ hρr₀ hΛ₀ h₀ hE₀ hp₀ 0
    (by rw [← ha]; ring)
  obtain ⟨δ₁, hδ₁, k₁, hk₁, hkx₁, hkm₁, hke₁⟩ := key f₁ x₁ ρ₁ r₁ σ₁ hρ₁ hρr₁ hf₁ h₁
    (fun z hz => by rw [hEf]; exact hE₁ z hz) (by rw [hv₁, Complex.ofReal_re]; exact hp₁) s
    (by rw [← hbd]; linarith)
  have hsub₀ : ball ((0 : ℝ) : ℂ) (min δ₀ δ₁) ⊆ ball ((0 : ℝ) : ℂ) δ₀ :=
    ball_subset_ball (min_le_left _ _)
  have hsub₁ : ball (s : ℂ) (min δ₀ δ₁) ⊆ ball (s : ℂ) δ₁ := ball_subset_ball (min_le_right _ _)
  rw [Complex.ofReal_zero] at hkx₀
  refine ⟨G, k₀, k₁, min δ₀ δ₁, lt_min hδ₀ hδ₁, hGd, hbij, ⟨hk₀.mono hsub₀, hkx₀, ?_, ?_⟩,
    ⟨hk₁.mono hsub₁, hkx₁, hkm₁.mono_left hsub₁, hke₁.mono (inter_subset_inter_right _ hsub₁)⟩⟩
  · have := hkm₀.mono_left hsub₀
    rwa [Complex.ofReal_zero] at this
  · have := hke₀.mono (inter_subset_inter_right H hsub₀)
    rwa [Complex.ofReal_zero] at this

end IGBlueprint.Lib.N27_1Fin
