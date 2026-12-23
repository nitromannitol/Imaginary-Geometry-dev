import IGBlueprint.Lib.N11_1RepConvFree

/-! # Node 11.4, `FlowStep`: symmetric charts near a point of the line, and their limits -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4Rnf

open IGBlueprint IGBlueprint.Lib.N11_1Rep

/-- An injective holomorphic map of a ball about `x` which is symmetric and keeps the upper side. -/
structure Sym (f : ℂ → ℂ) (x ρ : ℝ) : Prop where
  pos : 0 < ρ
  diff : DifferentiableOn ℂ f (ball (x : ℂ) ρ)
  inj : InjOn f (ball (x : ℂ) ρ)
  refl : ∀ z ∈ ball (x : ℂ) ρ, f (conj z) = conj (f z)
  up : ∀ z ∈ ball (x : ℂ) ρ, 0 < z.im → 0 < (f z).im

namespace Sym

variable {f : ℂ → ℂ} {x ρ : ℝ}

theorem real (h : Sym f x ρ) {z : ℂ} (hz : z ∈ ball (x : ℂ) ρ) (h0 : z.im = 0) : (f z).im = 0 := by
  have h1 := h.refl z hz
  rw [Complex.conj_eq_iff_im.2 h0] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

theorem down (h : Sym f x ρ) {z : ℂ} (hz : z ∈ ball (x : ℂ) ρ) (h0 : z.im < 0) : (f z).im < 0 := by
  have h1 := h.up (conj z) (InteractingSLE.FiniteEndpoint.conj_mem_ball_ofReal hz) (by simpa using h0)
  rw [h.refl z hz, Complex.conj_im] at h1
  linarith

theorem ofReal (h : Sym f x ρ) {t : ℝ} (ht : (t : ℂ) ∈ ball (x : ℂ) ρ) : f t = ((f t).re : ℂ) :=
  Complex.ext (by simp) (by simp [h.real ht (Complex.ofReal_im t)])

/-- The inverse is continuous and keeps the side. -/
theorem inv (h : Sym f x ρ) {y : ℂ} (hy : y ∈ ball (x : ℂ) ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ζ ∈ ball (f y) δ, ∃ p ∈ ball (x : ℂ) ρ, dist p y < ε ∧ f p = ζ ∧ (0 < ζ.im → 0 < p.im) ∧ (ζ.im = 0 → p.im = 0) := by
  have h1 : IsOpen (f '' (ball (x : ℂ) ρ ∩ ball y ε)) :=
    QuantumZipper.CA.isOpen_image_of_injOn' (isOpen_ball.inter isOpen_ball) (h.diff.mono inter_subset_left) (h.inj.mono inter_subset_left)
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 h1 _ ⟨y, ⟨hy, mem_ball_self hε⟩, rfl⟩
  refine ⟨δ, hδ, fun ζ hζ => ?_⟩
  obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := h2 hζ
  refine ⟨p, hp1, hp2, rfl, fun h3 => ?_, fun h3 => ?_⟩
  · by_contra h4
    rcases (not_lt.1 h4).lt_or_eq with h5 | h5
    · exact absurd (h.down hp1 h5) (not_lt.2 h3.le)
    · exact h3.ne' (h.real hp1 h5)
  · rcases lt_trichotomy p.im 0 with h5 | h5 | h5
    · exact absurd h3 (h.down hp1 h5).ne
    · exact h5
    · exact absurd h3 (h.up p hp1 h5).ne'

/-- Limits from the upper side. -/
theorem tends (h : Sym f x ρ) {t : ℝ} (ht : (t : ℂ) ∈ ball (x : ℂ) ρ) : Tendsto f (𝓝[H] (t : ℂ)) (𝓝[H] (f t)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((h.diff.differentiableAt (isOpen_ball.mem_nhds ht)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht)] with z h1 h2 using h.up z h2 h1

/-- A map which is known through the chart has its limit at the image. -/
theorem push (h : Sym f x ρ) {t : ℝ} (ht : (t : ℂ) ∈ ball (x : ℂ) ρ) {g : ℂ → ℂ} {l : Filter ℂ}
    (hg : Tendsto (fun z => g (f z)) (𝓝[H] (t : ℂ)) l) : Tendsto g (𝓝[H] (f t)) l := by
  intro S hS
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hg hS)
  obtain ⟨δ, hδ, h2⟩ := h.inv ht hε
  refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, fun ζ hζ => ?_⟩
  obtain ⟨p, -, h4, rfl, h5, -⟩ := h2 ζ hζ.1
  exact h1 ⟨h4, h5 hζ.2⟩

end Sym

theorem lin_low {f : ℂ → ℂ} {x ρ A : ℝ} (h : NearLin f x ρ (1 / 2) A) {z z' : ℂ} (hz : z ∈ ball (x : ℂ) ρ) (hz' : z' ∈ ball (x : ℂ) ρ) :
    A / 2 * ‖z - z'‖ ≤ ‖f z - f z'‖ ∧ ‖f z - f z'‖ ≤ 2 * A * ‖z - z'‖ := by
  have h1 := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le (h.lin z hz z' hz'))
  have h2 := (norm_sub_norm_le _ _).trans (h.lin z hz z' hz')
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le] at h1 h2
  have := mul_nonneg h.pos.le (norm_nonneg (z - z'))
  constructor <;> nlinarith

theorem sym_of_lin {f : ℂ → ℂ} {x ρ A : ℝ} (hρ : 0 < ρ) (h : NearLin f x ρ (1 / 2) A)
    (hu : ∀ z ∈ ball (x : ℂ) ρ, 0 < z.im → 0 < (f z).im) : Sym f x ρ := by
  refine ⟨hρ, h.diff, fun z hz z' hz' e => ?_, h.refl, hu⟩
  have h1 := (lin_low h hz hz').1
  rw [e, sub_self, norm_zero] at h1
  have h2 : ‖z - z'‖ ≤ 0 := by
    by_contra h3
    exact absurd h1 (not_le.2 (mul_pos (half_pos h.pos) (not_le.1 h3)))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

theorem Sym.lin {f : ℂ → ℂ} {x ρ : ℝ} (h : Sym f x ρ) : NearLin f x (rad ρ (1 / 2)) (1 / 2) (deriv f x).re :=
  nearLin_of_inj h.pos (by norm_num) (by norm_num) h.diff h.inj h.refl (fun t ht => h.real ht (Complex.ofReal_im t)) h.up

/-- **The limit of normalised symmetric charts.** It is enough to have the limit on the upper half ball. -/
theorem sym_lim {ι : Type*} {F : Filter ι} [F.NeBot] {f : ι → ℂ → ℂ} {A v c : ι → ℝ} {G : ℂ → ℂ} {x ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ᶠ i in F, NearLin (f i) x ρ (1 / 2) (A i)) (hc : ∀ᶠ i in F, 0 < c i)
    (hG : ∀ z ∈ ball (x : ℂ) ρ, 0 < z.im → Tendsto (fun i => (f i z - (v i : ℝ)) / (c i : ℝ)) F (𝓝 (G z)))
    (hGi : InjOn G (ball (x : ℂ) ρ ∩ H)) (hGu : ∀ z ∈ ball (x : ℂ) ρ, 0 < z.im → 0 < (G z).im) :
    ∃ Z : ℂ → ℂ, Sym Z x ρ ∧ EqOn Z G (ball (x : ℂ) ρ ∩ H) ∧
      ∀ z ∈ ball (x : ℂ) ρ, Tendsto (fun i => (f i z - (v i : ℝ)) / (c i : ℝ)) F (𝓝 (Z z)) := by
  set N : ι → ℂ → ℂ := fun i z => (f i z - (v i : ℝ)) / (c i : ℝ) with hN
  have hNs : ∀ i z z', N i z - N i z' = (f i z - f i z') / (c i : ℝ) := fun i z z' => by rw [hN]; ring
  set z₁ : ℂ := x + (ρ / 2 : ℝ) * Complex.I with hz₁
  set z₂ : ℂ := x + (ρ / 4 : ℝ) * Complex.I with hz₂
  have m1 : z₁ ∈ ball (x : ℂ) ρ := ball_up (by rw [abs_of_pos (by positivity)]; linarith)
  have m2 : z₂ ∈ ball (x : ℂ) ρ := ball_up (by rw [abs_of_pos (by positivity)]; linarith)
  have i1 : z₁.im = ρ / 2 := by simp [hz₁]
  have i2 : z₂.im = ρ / 4 := by simp [hz₂]
  have p1 : 0 < z₁.im := by rw [i1]; positivity
  have p2 : 0 < z₂.im := by rw [i2]; positivity
  have hne : z₁ ≠ z₂ := fun e => by rw [e, i2] at i1; linarith
  set d := ‖z₁ - z₂‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set D := ‖G z₁ - G z₂‖ with hD
  have hDp : 0 < D := norm_pos_iff.2 (sub_ne_zero.2 fun e => hne (hGi ⟨m1, p1⟩ ⟨m2, p2⟩ e))
  have hB : ∀ᶠ i in F, NearLin (f i) x ρ (1 / 2) (A i) ∧ 0 < c i ∧ D / (4 * d) * c i ≤ A i ∧ A i ≤ 4 * D / d * c i := by
    filter_upwards [hf, hc, ((hG z₁ m1 p1).sub (hG z₂ m2 p2)).norm.eventually (Ioo_mem_nhds (half_lt_self hDp) (show D < 2 * D by linarith))]
      with i h1 h2 h3
    have h4 := lin_low h1 m1 m2
    change ‖N i z₁ - N i z₂‖ ∈ Ioo (D / 2) (2 * D) at h3
    rw [hNs, norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le, mem_Ioo, lt_div_iff₀ h2, div_lt_iff₀ h2] at h3
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [h3.1, h4.2]
    · rw [div_mul_eq_mul_div, le_div_iff₀ hd]; nlinarith [h3.2, h4.1]
  have hcm : ∀ z ∈ ball (x : ℂ) ρ, conj z ∈ ball (x : ℂ) ρ := fun z hz => InteractingSLE.FiniteEndpoint.conj_mem_ball_ofReal hz
  have hrefl : ∀ᶠ i in F, ∀ z ∈ ball (x : ℂ) ρ, N i (conj z) = conj (N i z) := by
    filter_upwards [hf] with i h1 z hz
    show (f i (conj z) - (v i : ℝ)) / (c i : ℝ) = conj ((f i z - (v i : ℝ)) / (c i : ℝ))
    rw [h1.refl z hz, map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
  have hup : ∀ᶠ i in F, ∀ z ∈ ball (x : ℂ) ρ, ∀ z' ∈ ball (x : ℂ) ρ, ‖N i z - N i z'‖ ≤ 8 * D / d * ‖z - z'‖ := by
    filter_upwards [hB] with i h z hz z' hz'
    have h2 := (lin_low h.1 hz hz').2
    rw [hNs, norm_div, Complex.norm_real, Real.norm_of_nonneg h.2.1.le, div_le_iff₀ h.2.1]
    have h3 := mul_le_mul_of_nonneg_right h.2.2.2 (norm_nonneg (z - z'))
    calc _ ≤ 2 * (A i * ‖z - z'‖) := by linarith
      _ ≤ 2 * (4 * D / d * c i * ‖z - z'‖) := by linarith
      _ = _ := by ring
  obtain ⟨Z, h1, h2, h3, h4⟩ := refl_lim (F := F) (N := N) (Y := G) (x := x) (ρ := ρ) (m := D / (8 * d)) (L := 8 * D / d)
    (by positivity) (by positivity) (hf.mono fun i h => (h.diff.sub_const _).div_const _)
    (by
      filter_upwards [hB] with i h z hz z' hz'
      have h2 := (lin_low h.1 hz hz').1
      rw [hNs, norm_div, Complex.norm_real, Real.norm_of_nonneg h.2.1.le, le_div_iff₀ h.2.1]
      have h3 := mul_le_mul_of_nonneg_right h.2.2.1 (norm_nonneg (z - z'))
      calc _ = 1 / 2 * (D / (4 * d) * c i * ‖z - z'‖) := by field_simp; ring
        _ ≤ 1 / 2 * (A i * ‖z - z'‖) := by linarith
        _ ≤ _ := by linarith) hup hrefl hG
  have hcont : ContinuousOn Z (ball (x : ℂ) ρ) := h1.continuousOn
  have hline : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → Tendsto (fun i => N i z) F (𝓝 (Z z)) := fun z hz h0 => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h5 : z ∈ closure H := by
      show z ∈ closure {z : ℂ | (0 : ℝ) < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      exact h0.ge
    obtain ⟨δ, hδ, h6⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (isOpen_ball.mem_nhds hz)) (ε / 3) (by positivity)
    obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ := mem_closure_iff.1 h5 ((ball (x : ℂ) ρ ∩ ball z δ) ∩ ball z (ε / (3 * (8 * D / d))))
      ((isOpen_ball.inter isOpen_ball).inter isOpen_ball) ⟨⟨hz, mem_ball_self hδ⟩, mem_ball_self (by positivity)⟩
    have h7 := hG y hy1 hy4
    rw [← h3 ⟨hy1, hy4⟩] at h7
    filter_upwards [hup, h7.eventually (ball_mem_nhds _ (show 0 < ε / 3 by positivity))] with i h8 h9
    have h10 := h8 z hz y hy1
    have h11 : 8 * D / d * ‖z - y‖ < ε / 3 := by
      rw [mem_ball, dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity)] at hy3
      rw [lt_div_iff₀ (by norm_num)]; linarith
    have h12 := h6 hy2
    have h13 := dist_triangle4 (N i z) (N i y) (Z y) (Z z)
    rw [dist_eq_norm (N i z) (N i y)] at h13
    change dist (N i y) (Z y) < _ at h9
    linarith
  have hZr : ∀ z ∈ ball (x : ℂ) ρ, Tendsto (fun i => N i z) F (𝓝 (Z z)) → Tendsto (fun i => N i (conj z)) F (𝓝 (conj (Z z))) :=
    fun z hz h5 => ((Complex.continuous_conj.tendsto _).comp h5).congr' (hrefl.mono fun i h => (h z hz).symm)
  -- the reflected limit is the limit
  set Zs : ℂ → ℂ := fun z => conj (Z (conj z)) with hZs
  have hZsd : DifferentiableOn ℂ Zs (ball (x : ℂ) ρ) := fun z hz => by
    have h5 := (h1.differentiableAt (isOpen_ball.mem_nhds (hcm z hz))).conj_conj
    rw [Complex.conj_conj] at h5
    exact h5.differentiableWithinAt
  have heq : EqOn Zs Z (ball (x : ℂ) ρ) := by
    have hxm : (x : ℂ) ∈ ball (x : ℂ) ρ := mem_ball_self hρ
    refine (hZsd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (h1.analyticOnNhd isOpen_ball)
      (convex_ball _ _).isPreconnected hxm ?_
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr, hU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    set e := min r ρ / 2 with he
    have he0 : 0 < e := by have := lt_min hr hρ; positivity
    have he1 : |e| < r := by rw [abs_of_pos he0]; have := min_le_left r ρ; rw [he]; linarith [lt_min hr hρ]
    have he2 : |e| < ρ := by rw [abs_of_pos he0]; have := min_le_right r ρ; rw [he]; linarith [lt_min hr hρ]
    refine ⟨(x : ℂ) + e, hU ⟨ball_line he1, ?_⟩, ?_⟩
    · simp [he0.ne']
    · have h6 : (x : ℂ) + e = ((x + e : ℝ) : ℂ) := by push_cast; ring
      have h7 := h4 (x + e) (h6 ▸ ball_line he2)
      show conj (Z (conj ((x : ℂ) + e))) = _
      rw [h6, Complex.conj_ofReal]
      exact Complex.conj_eq_iff_im.2 h7
  have hsym : ∀ z ∈ ball (x : ℂ) ρ, Z (conj z) = conj (Z z) := fun z hz => by
    rw [← heq hz, hZs]; simp
  refine ⟨Z, ⟨hρ, h1, h2, hsym, fun z hz hzi => by rw [h3 ⟨hz, hzi⟩]; exact hGu z hz hzi⟩, h3, fun z hz => ?_⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h5 : 0 < (conj z).im := by simpa using h
    have h6 := hZr (conj z) (hcm z hz) (by rw [h3 ⟨hcm z hz, h5⟩]; exact hG _ (hcm z hz) h5)
    rwa [Complex.conj_conj, hsym z hz, Complex.conj_conj] at h6
  · exact hline z hz h
  · rw [h3 ⟨hz, h⟩]; exact hG z hz h

end IGBlueprint.Lib.N11_4Rnf
