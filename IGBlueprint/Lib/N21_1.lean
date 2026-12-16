import IGBlueprint.DiskMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N21_1

open IGBlueprint

/-! Node 21.1, deterministic part: the circular boundary datum of the word mean
`CircleWord.harmonic` (harmonic in the disk, slope `chi - strength` away from the
driver and marks, jumps `lam * 2` at the driver and `lam * ρ_j` at the marks). -/

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem cis_ne_zero (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

theorem cis_sub_eq_one_iff (x c : ℝ) : cis (x - c) = 1 ↔ cis x = cis c := by
  have h : cis x = cis (x - c) * cis c := by rw [← cis_add]; ring_nf
  constructor
  · intro e
    rw [h, e, one_mul]
  · intro e
    rw [h] at e
    exact mul_right_cancel₀ (cis_ne_zero c) (by rw [one_mul]; exact e)

theorem cis_int (k : ℤ) : cis (2 * π * k) = 1 := by
  unfold cis
  have : ((2 * π * k : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem cis_eq_one_iff (θ : ℝ) : cis θ = 1 ↔ ∃ k : ℤ, θ = 2 * π * k := by
  constructor
  · intro h
    unfold cis at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa [Complex.mul_im, mul_comm, mul_left_comm, mul_assoc] using this
  · rintro ⟨k, rfl⟩
    exact cis_int k

theorem cis_sub_int (θ : ℝ) (k : ℤ) : cis (θ - 2 * π * k) = cis θ := by
  have : θ = (θ - 2 * π * k) + 2 * π * k := by ring
  conv_rhs => rw [this, cis_add, cis_int, mul_one]

/-- The basic height: `arg (1 - e^{iθ}) = θ/2 - π/2` for `0 < θ < 2π`. -/
theorem arg_one_sub_cis {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) :
    (1 - cis θ).arg = θ / 2 - π / 2 := by
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
  have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [this, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hs2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [this, Real.sin_two_mul]
  have e : 1 - cis θ = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
      (Complex.cos ((θ / 2 - π / 2 : ℝ) : ℂ) + Complex.sin ((θ / 2 - π / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two]
    apply Complex.ext
    · simp only [cis, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      rw [hc2]; ring
    · simp only [cis, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      rw [hs2]; ring
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (by linarith)]
  constructor <;> linarith [h.1, h.2, Real.pi_pos]

/-- The height function `A θ = arg (1 - e^{iθ})`. -/
def A (θ : ℝ) : ℝ := (1 - cis θ).arg

theorem A_eq_of {θ : ℝ} {k : ℤ} (h : θ - 2 * π * k ∈ Ioo 0 (2 * π)) :
    A θ = (θ - 2 * π * k) / 2 - π / 2 := by
  unfold A
  rw [← cis_sub_int θ k, arg_one_sub_cis h]

theorem A_eventuallyEq {θ : ℝ} {k : ℤ} (h : θ - 2 * π * k ∈ Ioo 0 (2 * π)) :
    A =ᶠ[𝓝 θ] fun t => (t - 2 * π * k) / 2 - π / 2 := by
  have ho : IsOpen {t : ℝ | t - 2 * π * k ∈ Ioo 0 (2 * π)} :=
    isOpen_Ioo.preimage (continuous_id.sub continuous_const)
  filter_upwards [ho.mem_nhds h] with t ht
  exact A_eq_of ht

theorem exists_window {θ : ℝ} (h : cis θ ≠ 1) : ∃ k : ℤ, θ - 2 * π * k ∈ Ioo 0 (2 * π) := by
  have hp : 0 < 2 * π := by linarith [Real.pi_pos]
  refine ⟨⌊θ / (2 * π)⌋, ?_, ?_⟩
  · have h1 : (⌊θ / (2 * π)⌋ : ℝ) ≤ θ / (2 * π) := Int.floor_le _
    have h2 : 2 * π * (⌊θ / (2 * π)⌋ : ℝ) ≤ θ := by
      have := mul_le_mul_of_nonneg_left h1 hp.le
      rwa [mul_div_cancel₀ _ hp.ne'] at this
    rcases h2.lt_or_eq with h3 | h3
    · linarith
    · exact absurd ((cis_eq_one_iff θ).mpr ⟨_, h3.symm⟩) h
  · have h1 : θ / (2 * π) < (⌊θ / (2 * π)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have := mul_lt_mul_of_pos_left h1 hp
    rw [mul_div_cancel₀ _ hp.ne'] at this
    linarith

theorem A_hasDerivAt {θ : ℝ} (h : cis θ ≠ 1) : HasDerivAt A (1 / 2) θ := by
  obtain ⟨k, hk⟩ := exists_window h
  have hd : HasDerivAt (fun t : ℝ => (t - 2 * π * k) / 2 - π / 2) (1 / 2) θ :=
    (((hasDerivAt_id θ).sub_const (2 * π * k)).div_const 2).sub_const (π / 2)
  exact hd.congr_of_eventuallyEq (A_eventuallyEq hk)

theorem A_left {k : ℤ} : Tendsto A (𝓝[<] (2 * π * k)) (𝓝 (π / 2)) := by
  have hp : 0 < 2 * π := by linarith [Real.pi_pos]
  set θ : ℝ := 2 * π * k
  have hf : Tendsto (fun t : ℝ => (t - 2 * π * ((k - 1 : ℤ) : ℝ)) / 2 - π / 2)
      (𝓝[<] θ) (𝓝 (π / 2)) := by
    have : Tendsto (fun t : ℝ => (t - 2 * π * ((k - 1 : ℤ) : ℝ)) / 2 - π / 2) (𝓝 θ)
        (𝓝 ((θ - 2 * π * ((k - 1 : ℤ) : ℝ)) / 2 - π / 2)) :=
      (((tendsto_id.sub_const _).div_const 2).sub_const _)
    have e : (θ - 2 * π * ((k - 1 : ℤ) : ℝ)) / 2 - π / 2 = π / 2 := by
      simp only [θ]; push_cast; ring
    rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hf.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show θ - 2 * π < θ by linarith)] with t ht
  symm
  apply A_eq_of
  simp only [θ] at ht
  push_cast
  constructor <;> linarith [ht.1, ht.2]

theorem A_right {k : ℤ} : Tendsto A (𝓝[>] (2 * π * k)) (𝓝 (-(π / 2))) := by
  have hp : 0 < 2 * π := by linarith [Real.pi_pos]
  set θ : ℝ := 2 * π * k
  have hf : Tendsto (fun t : ℝ => (t - 2 * π * k) / 2 - π / 2) (𝓝[>] θ) (𝓝 (-(π / 2))) := by
    have : Tendsto (fun t : ℝ => (t - 2 * π * k) / 2 - π / 2) (𝓝 θ)
        (𝓝 ((θ - 2 * π * k) / 2 - π / 2)) :=
      (((tendsto_id.sub_const _).div_const 2).sub_const _)
    have e : (θ - 2 * π * k) / 2 - π / 2 = -(π / 2) := by simp only [θ]; ring
    rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hf.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show θ < θ + 2 * π by linarith)] with t ht
  symm
  apply A_eq_of
  simp only [θ] at ht
  constructor <;> linarith [ht.1, ht.2]

/-- One-sided limits of `A`, with the jump `-π` exactly at the zeros of `1 - e^{iθ}`. -/
theorem A_limits (θ : ℝ) : ∃ L R : ℝ, Tendsto A (𝓝[<] θ) (𝓝 L) ∧ Tendsto A (𝓝[>] θ) (𝓝 R) ∧
    R = L - (if cis θ = 1 then π else 0) := by
  by_cases h : cis θ = 1
  · obtain ⟨k, rfl⟩ := (cis_eq_one_iff θ).mp h
    refine ⟨π / 2, -(π / 2), A_left, A_right, ?_⟩
    rw [if_pos h]; ring
  · have hc := (A_hasDerivAt h).continuousAt
    refine ⟨A θ, A θ, hc.tendsto.mono_left nhdsWithin_le_nhds,
      hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    rw [if_neg h]; ring

theorem shift_left (x c : ℝ) :
    Tendsto (fun y : ℝ => y - c) (𝓝[<] x) (𝓝[<] (x - c)) :=
  tendsto_nhdsWithin_iff.2 ⟨(tendsto_id.sub_const c).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun y hy => sub_lt_sub_right (show y < x from hy) c⟩

theorem shift_right (x c : ℝ) :
    Tendsto (fun y : ℝ => y - c) (𝓝[>] x) (𝓝[>] (x - c)) :=
  tendsto_nhdsWithin_iff.2 ⟨(tendsto_id.sub_const c).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun y hy => sub_lt_sub_right (show x < y from hy) c⟩

/-- Shifted one-sided limits: the jump of `y ↦ A (y - c)` at `x` is `-π` exactly when
`cis x = cis c`. -/
theorem A_shift_limits (x c : ℝ) : ∃ L R : ℝ,
    Tendsto (fun y => A (y - c)) (𝓝[<] x) (𝓝 L) ∧
    Tendsto (fun y => A (y - c)) (𝓝[>] x) (𝓝 R) ∧
    R = L - (if cis x = cis c then π else 0) := by
  obtain ⟨L, R, hL, hR, e⟩ := A_limits (x - c)
  refine ⟨L, R, hL.comp (shift_left x c), hR.comp (shift_right x c), ?_⟩
  rw [e]
  by_cases h : cis x = cis c
  · rw [if_pos ((cis_sub_eq_one_iff x c).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((cis_sub_eq_one_iff x c).mp h')), if_neg h]

theorem harmonic_cis (a : CircleWord) (q C : ℝ) :
    a.harmonic q C ∘ cis = fun x =>
      C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q -
        2 / Real.sqrt q * A (x - a.w) - ∑ i, a.ρ i / Real.sqrt q * A (x - a.v i) := by
  funext x
  simp only [Function.comp, CircleWord.harmonic, A]
  have h : ∀ c : ℝ, cis x * cis (-c) = cis (x - c) := fun c => by
    rw [← cis_add]; ring_nf
  simp only [h]

/-- The word mean is harmonic in the disk: it is the imaginary part of a holomorphic
combination of logarithms of `1 - z e^{-ic}`, which have positive real part. -/
theorem harmonic_harmonic (a : CircleWord) (q C : ℝ) : Harmonic D (a.harmonic q C) := by
  set s := Real.sqrt q
  set K := (a.w + (∑ i, a.ρ i * a.v i) / 2) / s
  let G : ℂ → ℂ := fun z => ((C - K : ℝ) : ℂ) * Complex.I -
    ((2 / s : ℝ) : ℂ) * Complex.log (1 - z * cis (-a.w)) -
    ∑ i, ((a.ρ i / s : ℝ) : ℂ) * Complex.log (1 - z * cis (-a.v i))
  have hG : a.harmonic q C = fun z => (G z).im := by
    funext z
    simp only [G, CircleWord.harmonic, Complex.sub_im, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.log_im,
      Complex.log_re, zero_mul, mul_zero, add_zero, mul_one, K, s]
  rw [hG]
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa [D] using hz
  have slit : ∀ c : ℝ, 1 - z * cis (-c) ∈ Complex.slitPlane := by
    intro c
    rw [Complex.mem_slitPlane_iff]
    left
    have hn : ‖z * cis (-c)‖ < 1 := by
      rw [norm_mul, show ‖cis (-c)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
      exact hz1
    have := Complex.re_le_norm (z * cis (-c))
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hlog : ∀ c : ℝ, AnalyticAt ℂ (fun z => Complex.log (1 - z * cis (-c))) z := by
    intro c
    exact (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).clog (slit c)
  have hGa : AnalyticAt ℂ G z := by
    refine (analyticAt_const.sub (analyticAt_const.mul (hlog a.w))).sub ?_
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hlog (a.v i))
  exact hGa.harmonicAt_im

/-- The boundary clause of node 21.1, for every circular word. -/
theorem boundary (a : CircleWord) (q C : ℝ) : a.boundary q C := by
  unfold CircleWord.boundary
  refine ⟨harmonic_harmonic a q C, ?_⟩
  dsimp only
  rw [harmonic_cis]
  intro x
  constructor
  · intro hw hv
    have hw' : cis (x - a.w) ≠ 1 := fun h => hw ((cis_sub_eq_one_iff x a.w).mp h)
    have hv' : ∀ i, cis (x - a.v i) ≠ 1 := fun i h => hv i ((cis_sub_eq_one_iff x (a.v i)).mp h)
    have h1 : HasDerivAt (fun y => A (y - a.w)) (1 / 2) x :=
      HasDerivAt.comp_sub_const x a.w (A_hasDerivAt hw')
    have h2 : ∀ i ∈ (Finset.univ : Finset a.Idx),
        HasDerivAt (fun y => a.ρ i / Real.sqrt q * A (y - a.v i))
          (a.ρ i / Real.sqrt q * (1 / 2)) x :=
      fun i _ => (HasDerivAt.comp_sub_const x (a.v i) (A_hasDerivAt (hv' i))).const_mul _
    have h3 := ((hasDerivAt_const x (C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q)).sub (h1.const_mul (2 / Real.sqrt q))).sub
      (HasDerivAt.fun_sum h2)
    have e : (0 : ℝ) - 2 / Real.sqrt q * (1 / 2) - ∑ i, a.ρ i / Real.sqrt q * (1 / 2) =
        chi q - a.strength q := by
      rw [CircleWord.strength, CircleWord.total, ← Finset.sum_mul, ← Finset.sum_div]
      ring
    exact h3.congr_deriv e
  · choose L R hL hR e using fun i : a.Idx => A_shift_limits x (a.v i)
    obtain ⟨Lw, Rw, hLw, hRw, ew⟩ := A_shift_limits x a.w
    refine ⟨C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q - 2 / Real.sqrt q * Lw -
      ∑ i, a.ρ i / Real.sqrt q * L i, ?_, ?_⟩
    · exact ((tendsto_const_nhds : Tendsto (fun _ : ℝ =>
        C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q) _ _).sub (hLw.const_mul _)).sub
        (tendsto_finsetSum _ fun i _ => (hL i).const_mul _)
    · have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ =>
        C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q) _ _).sub
        (hRw.const_mul (2 / Real.sqrt q))).sub
        (tendsto_finsetSum (Finset.univ : Finset a.Idx) fun i _ =>
          (hR i).const_mul (a.ρ i / Real.sqrt q))
      have hsum : ∀ i : a.Idx, a.ρ i / Real.sqrt q * (if cis x = cis (a.v i) then π else 0) =
          π / Real.sqrt q * (if cis x = cis (a.v i) then a.ρ i else 0) := by
        intro i; split_ifs <;> ring
      have hw : 2 / Real.sqrt q * (if cis x = cis a.w then π else 0) =
          π / Real.sqrt q * (if cis x = cis a.w then 2 else 0) := by
        split_ifs <;> ring
      have ev : C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q - 2 / Real.sqrt q * Rw -
          ∑ i, a.ρ i / Real.sqrt q * R i =
          C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q - 2 / Real.sqrt q * Lw -
            ∑ i, a.ρ i / Real.sqrt q * L i + a.jumps q x := by
        simp only [CircleWord.jumps, lam, InteractingSLE.sleLambda, ew, e, mul_sub,
          Finset.sum_sub_distrib, hsum, hw, ← Finset.mul_sum]
        ring
      rw [← ev]
      exact h

/-! Time zero of a solution of the radial equation: the cut at time zero is the
starting word, so the lifetime vanishes exactly on killed words. -/

theorem cotInt_zero (X : Angle) : cotInt X 0 = 0 := by
  simp [cotInt]

theorem atCut_zero {r : Radial} {q μ : ℝ} {a : CircleWord} {B : Angle}
    (h : r.solves q μ a B) (hB : B 0 = 0) : r.atCut a 0 = a := by
  obtain ⟨-, -, hg, hW⟩ := h.2 0 (by simp)
  have hV : ∀ i : a.Idx, r.V i.val 0 = a.v i := fun i => by
    rw [(hg i).2, cotInt_zero, add_zero]
  have hW0 : r.W 0 = a.w := by
    rw [hW, hB]
    simp [cotInt_zero]
  have hl : List.ofFn (fun i : a.Idx => (r.V i.val 0, a.ρ i, a.turns i)) = a.data := by
    simp only [hV]
    exact List.ofFn_get a.data
  unfold Radial.atCut
  rw [hW0, hl]

theorem life_eq_zero_iff_killed {r : Radial} {q μ : ℝ} {a : CircleWord} {B : Angle}
    (h : r.solves q μ a B) (hB : B 0 = 0) : r.life = 0 ↔ a.killed := by
  have hk := (h.2 0 (by simp)).2.1
  rw [atCut_zero h hB] at hk
  rw [hk]
  simp [eq_comm]

end IGBlueprint.Lib.N21_1
