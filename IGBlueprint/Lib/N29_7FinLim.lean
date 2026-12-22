import IGBlueprint.Lib.N29_7FinGrad
import IGBlueprint.Lib.N29_7FinGrow
import IGBlueprint.Lib.N29_7FinSwal

/-! The mean of the field outside the trace, read through a calibrated lens, converges to the mean
with the heights of the cone. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {e : PlaneRay} {s : ℝ} {F g : ℂ → ℂ} {τ σ : ℝ → ℝ} {T : ℂ → ℂ → ℝ} {Θ : ℂ × ℂ → ℝ}

/-- The turn is the canonical argument on both walls. -/
structure Calib (e : PlaneRay) (τ σ : ℝ → ℝ) (T : ℂ → ℂ → ℝ) : Prop where
  right : ∀ u v : ℝ, 0 < u → u < v → T u v = arc e (τ u) (τ v)
  left : ∀ u v : ℝ, u < v → v < 0 → T u v = arc e (σ v) (σ u) - π

section
variable (C : Cellmap e F τ σ T) (c : Chart e s F g (Ws τ σ s)) (hΘ : Diag F T Θ) (hcal : Calib e τ σ T)
include C c hΘ hcal

/-- The continuous argument of the derivative vanishes on both walls. -/
theorem arg_lim {x : ℝ} (hx : x ∈ Ws τ σ s) :
    Tendsto (fun z => Θ (z, z) - Lam e s (g z, g z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨r, hr, n, h1, h2, h3, h4⟩ := near C c hΘ hx
  have hn : (n : ℝ) * (2 * π) = 0 := by
    rcases hx with hx' | hx'
    · have hv : |x + r / 2 - x| < r := by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
      have hvW : x + r / 2 ∈ Wr τ s := by
        rcases h1 _ hv with h | h
        · exact h
        · exact absurd h.1 (by have := hx'.1; linarith)
      have h5 := (h2 x (x + r / 2) (by simpa using hr) hv (by linarith)).2
      rw [lam_right C c hx' hvW (by linarith), hcal.right x _ hx'.1 (by linarith), sub_self] at h5
      exact h5.symm
    · have hv : |x - r / 2 - x| < r := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith
      have hvW : x - r / 2 ∈ Wl σ s := by
        rcases h1 _ hv with h | h
        · exact absurd h.1 (by have := hx'.1; linarith)
        · exact h
      have h5 := (h2 (x - r / 2) x hv (by simpa using hr) (by linarith)).2
      rw [lam_left C c hvW hx' (by linarith), hcal.left _ x (by linarith) hx'.1, sub_self] at h5
      exact h5.symm
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)] with z hz hz'
  rw [h3 z hz hz', hn, add_zero]

omit C hΘ hcal in
theorem g_lim {x : ℝ} (hx : x ∈ Ws τ σ s) : Tendsto g (𝓝[H] (x : ℂ)) (𝓝[H] (((g x).re : ℝ) : ℂ)) := by
  rw [ofReal_re_of (c.real x hx)]
  refine tendsto_nhdsWithin_iff.2 ⟨(c.cont x (half_of_W hx)).mono_left (nhdsWithin_mono _ fun z hz => half_of_H hz), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz using c.maps hz

omit c hΘ hcal in
theorem reading_shift (p : Seed) {y : ℂ} (hy : y ∈ H) :
    N29_8Fin.reading e p s (y + 2 * π) = N29_8Fin.reading e p s y + p.r := by
  have h1 : Psi e s (y + 2 * π) = Psi e s y - 2 * π * I := by simpa using Psi_period e s y 1
  have h2 : Lam e s (y + 2 * π, y + 2 * π) = Lam e s (y, y) := by
    simpa using lam_shift C.fine.gen 1 (p := (y, y)) (Or.inl ⟨hy, hy⟩)
  have h3 : cexp (Psi e s y - 2 * π * I) = cexp (Psi e s y) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]; simp
  unfold N29_8Fin.reading
  rw [h2, h1, h3]
  have h4 : (Psi e s y - 2 * π * I).im = (Psi e s y).im - 2 * π := by simp
  have h5 : (Psi e s y - 2 * π * I).re = (Psi e s y).re := by simp
  rw [h4, h5]
  unfold Seed.A fullTurn
  have hp := Real.pi_pos.ne'
  field_simp
  ring

theorem uread_right {p : Seed} (hp : p.good) {x : ℝ} (hx : x ∈ Wr τ s) :
    Tendsto (uread e p s F Θ) (𝓝[H] (x : ℂ)) (𝓝 (-lam p.q)) := by
  have hpl := right_place C c hx
  have h1 := (N29_8Fin.reading_left C.fine.gen hp (s := s) (θ := (g x).re) (by
    unfold PlaneRay.V at hpl; constructor <;> linarith [hpl.1, hpl.2])).comp (g_lim c (Or.inl hx))
  have h2 := h1.sub ((arg_lim C c hΘ hcal (Or.inl hx)).const_mul p.σ)
  rw [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (uread_eq c p hz).symm

theorem uread_left {p : Seed} (hp : p.good) {x : ℝ} (hx : x ∈ Wl σ s) :
    Tendsto (uread e p s F Θ) (𝓝[H] (x : ℂ)) (𝓝 (lam p.q - p.r)) := by
  have hpl := left_place C c hx
  have h0 := N29_8Fin.reading_right C.fine.gen hp (s := s) (θ := (g x).re + 2 * π) (by
    unfold PlaneRay.V at hpl; constructor <;> linarith [hpl.1, hpl.2])
  have hsh : Tendsto (fun z => g z + 2 * π) (𝓝[H] (x : ℂ)) (𝓝[H] (((g x).re + 2 * π : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · push_cast
      exact ((g_lim c (Or.inr hx)).mono_right nhdsWithin_le_nhds).add_const _
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h1 : 0 < (g z).im := c.maps hz
      change 0 < (g z + 2 * π).im
      simpa using h1
  have h1 := (h0.comp hsh).sub_const p.r
  have h2 := h1.sub ((arg_lim C c hΘ hcal (Or.inr hx)).const_mul p.σ)
  rw [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [uread_eq c p hz]
  simp only [Function.comp_apply]
  rw [reading_shift C p (c.maps hz)]
  ring

end

/-- The mean of the cone, before the height of the second ray is added. -/
def cone0 (p : Seed) (ζ : ℂ) : ℝ := -lam p.q + (2 * lam p.q - p.r) / π * ζ.arg

def coneC (p : Seed) : ℝ := |(2 * lam p.q - p.r) / π|

/-- **The mean at a time at which a long part of both walls is drawn.** -/
theorem uread_close (C : Cellmap e F τ σ T) (c : Chart e s F g (Ws τ σ s)) (hΘ : Diag F T Θ)
    (hcal : Calib e τ σ T) (hexp : InjOn (cexp ∘ F) H) {p : Seed} (hp : p.good) {R : ℝ} (hR : 0 < R)
    (hW : ∀ x : ℝ, x ≠ 0 → |x| < R → x ∈ Ws τ σ s) {ζ : ℂ} (hζ : ζ ∈ H) (hζR : ‖ζ‖ < R / 2) :
    |uread e p s F Θ ζ - cone0 p ζ| ≤ 32 * (gradC p + coneC p) / R * ‖ζ‖ := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_hol C c hΘ hexp p
  set k : ℝ := (2 * lam p.q - p.r) / π with hk
  set Ψ : ℂ → ℂ := fun ζ => ((-lam p.q : ℝ) : ℂ) - ((k : ℝ) : ℂ) * (I * Complex.log ζ) with hΨ
  have hne : ∀ z ∈ H, z ≠ (0 : ℂ) := fun z hz h => by
    have : 0 < z.im := hz
    rw [h] at this; simp at this
  have hΨd : ∀ z ∈ H, HasDerivAt Ψ (-(((k : ℝ) : ℂ) * (I * z⁻¹))) z := by
    intro z hz
    have := (((Complex.hasDerivAt_log (show z ∈ slitPlane from Or.inr (ne_of_gt hz))).const_mul I).const_mul
      ((k : ℝ) : ℂ)).const_sub ((-lam p.q : ℝ) : ℂ)
    exact this
  have hΨre : ∀ z, (Ψ z).re = cone0 p z := by
    intro z
    simp only [hΨ, cone0]
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have : (I * Complex.log z).re = -z.arg := by rw [Complex.I_mul_re, Complex.log_im]
    rw [this, ← hk]; ring
  have hD : DifferentiableOn ℂ (fun z => Φ z - Ψ z) H := h1.sub fun z hz => (hΨd z hz).differentiableAt.differentiableWithinAt
  have hC : 0 ≤ gradC p + coneC p := add_nonneg (gradC_nonneg p) (abs_nonneg _)
  have hb : ∀ z ∈ H, ‖deriv (fun z => Φ z - Ψ z) z‖ ≤ (gradC p + coneC p) / z.im := by
    intro z hz
    have hz0 : 0 < z.im := hz
    have h4 := ((h1.differentiableAt (H_open.mem_nhds hz)).hasDerivAt.sub (hΨd z hz)).deriv
    have h5 : deriv (fun z => Φ z - Ψ z) z = deriv Φ z - -(((k : ℝ) : ℂ) * (I * z⁻¹)) := h4
    rw [h5, sub_neg_eq_add, add_div]
    refine (norm_add_le _ _).trans (add_le_add (h3 z hz) ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hz0 ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  have h0 : ∀ x : ℝ, x ≠ 0 → |x| < R → Tendsto (fun z => (Φ z - Ψ z).re) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x hx0 hxR
    have hev : (fun z => (Φ z - Ψ z).re) =ᶠ[𝓝[H] (x : ℂ)] fun z => uread e p s F Θ z - cone0 p z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Complex.sub_re, h2 z hz, hΨre]
    refine Tendsto.congr' hev.symm ?_
    have harg : Tendsto Complex.arg (𝓝[H] (x : ℂ)) (𝓝 ((x : ℂ).arg)) :=
      (contOn_arg (x : ℂ) ⟨by simp, by simpa using hx0⟩).mono_left (nhdsWithin_mono _ fun z hz =>
        ⟨le_of_lt (show 0 < z.im from hz), hne z hz⟩)
    have hcone : Tendsto (cone0 p) (𝓝[H] (x : ℂ)) (𝓝 (cone0 p x)) :=
      (harg.const_mul _).const_add _
    rcases hW x hx0 hxR with h | h
    · have h4 := (uread_right C c hΘ hcal hp h).sub hcone
      have h5 : cone0 p x = -lam p.q := by
        unfold cone0; rw [Complex.arg_ofReal_of_nonneg h.1.le]; ring
      rwa [h5, sub_self] at h4
    · have h4 := (uread_left C c hΘ hcal hp h).sub hcone
      have h5 : cone0 p x = lam p.q - p.r := by
        unfold cone0; rw [Complex.arg_ofReal_of_neg h.1]
        have := Real.pi_pos.ne'
        field_simp; ring
      rwa [h5, sub_self] at h4
  have := small_re hC hR hD hb h0 hζ hζR
  rwa [Complex.sub_re, h2 ζ hζ, hΨre] at this

/-- The mean outside the trace, with the singular terms and the argument. -/
def mread (e : PlaneRay) (p : Seed) (t : ℝ) (F : ℂ → ℂ) (Θ : ℂ × ℂ → ℝ) (ζ : ℂ) : ℝ :=
  e.mean p t (cexp (F ζ)) - (p.A + p.σ) * (F ζ).im - p.b * (F ζ).re - p.σ * Θ (ζ, ζ)

/-- **The mean outside the trace converges to the mean of the cone.** -/
theorem mean_close (C : Cellmap e F τ σ T) (hΘ : Diag F T Θ) (hcal : Calib e τ σ T)
    (hexp : InjOn (cexp ∘ F) H) (hslit : ∀ z ∈ H, ∀ t, cexp (F z) ≠ e.η t) {p : Seed} (hp : p.good)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ t₀, ∀ t ≥ t₀, ∀ ζ ∈ H, ‖ζ‖ ≤ M → |mread e p t F Θ ζ - cone0 p ζ| ≤ ε := by
  set K := gradC p + coneC p with hK
  have hK0 : 0 ≤ K := add_nonneg (gradC_nonneg p) (abs_nonneg _)
  -- the estimate at an admissible time
  set tR : ℝ → ℝ := fun R => max (τ R) (σ (-R)) with htR
  have hest : ∀ R > 0, ∀ s ≥ tR R, Adm e F s → ∀ ζ ∈ H, ‖ζ‖ < R / 2 →
      |uread e p s F Θ ζ - cone0 p ζ| ≤ 32 * K / R * ‖ζ‖ := by
    intro R hR s hs hA ζ hζ hζR
    obtain ⟨g, c⟩ := C.chart hA
    refine uread_close C c hΘ hcal hexp hp hR (fun x hx0 hxR => ?_) hζ hζR
    rw [abs_lt] at hxR
    rcases lt_or_gt_of_ne hx0 with h | h
    · refine Or.inr ⟨h, ?_⟩
      exact (C.wall.la (show -R < (0 : ℝ) by linarith) h (by linarith)).trans_le ((le_max_right _ _).trans hs)
    · refine Or.inl ⟨h, ?_⟩
      exact (C.wall.rm h (show (0 : ℝ) < R from hR) hxR.2).trans_le ((le_max_left _ _).trans hs)
  -- the choice of `R` for a given precision
  have hchoice : ∀ δ > 0, ∃ R > 0, M < R / 2 ∧ 32 * K / R * M ≤ δ := by
    intro δ hδ
    refine ⟨2 * M + 1 + 32 * K * M / δ, by positivity, ?_, ?_⟩
    · have : 0 ≤ 32 * K * M / δ := by positivity
      linarith
    · have hpos : 0 < 2 * M + 1 + 32 * K * M / δ := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have h1 : δ * (32 * K * M / δ) = 32 * K * M := by field_simp
      nlinarith
  obtain ⟨R, hR, hMR, hRε⟩ := hchoice ε hε
  refine ⟨tR R, fun t ht ζ hζ hζM => ?_⟩
  have hbd : ∀ {R δ : ℝ}, 0 < R → 32 * K / R * M ≤ δ → 32 * K / R * ‖ζ‖ ≤ δ := fun hR h =>
    (mul_le_mul_of_nonneg_left hζM (by positivity)).trans h
  by_cases hz : cexp (F ζ) ∈ e.exterior t
  · have h1 := hest R hR t ht (C.adm_of_lt hslit hζ hz) ζ hζ (hζM.trans_lt hMR)
    unfold mread PlaneRay.mean
    rw [ite_eq_left hz]
    exact h1.trans (hbd hR hRε)
  -- the point is lost before the time
  set z := cexp (F ζ) with hzd
  have hanti : ∀ {a b : ℝ}, a ≤ b → z ∈ e.exterior b → z ∈ e.exterior a := fun h h' => domain_anti e h h'
  have hbdd : BddAbove {s | z ∈ e.exterior s} := ⟨t, fun s hs => by
    by_contra h
    push Not at h
    exact hz (hanti h.le hs)⟩
  have hlate : ∀ R > 0, tR R < e.loss z := by
    intro R hR
    have h1 : tR R < max (τ (R + 1)) (σ (-(R + 1))) := by
      refine max_lt_max ?_ ?_
      · exact C.wall.rm (show (0 : ℝ) < R from hR) (show (0 : ℝ) < R + 1 by linarith) (by linarith)
      · exact C.wall.la (show -(R + 1) < (0 : ℝ) by linarith) (show -R < (0 : ℝ) by linarith) (by linarith)
    obtain ⟨s, hs1, hs2⟩ := exists_between h1
    refine hs1.trans_le (le_csSup hbdd ?_)
    refine C.adm hslit ?_ ζ hζ
    rcases lt_max_iff.1 hs2 with h | h
    · exact Or.inl ⟨R + 1, by linarith, h⟩
    · exact Or.inr ⟨-(R + 1), by linarith, h⟩
  have hin : ∀ s < e.loss z, z ∈ e.exterior s := by
    intro s hs
    have hne : {s | z ∈ e.exterior s}.Nonempty := by
      obtain ⟨s', h1, h2⟩ := exists_between (hlate 1 one_pos)
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have h3 : max (τ 1) (σ (-1)) < max (τ (1 + 1)) (σ (-(1 + 1))) := by
        refine max_lt_max ?_ ?_
        · exact C.wall.rm (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 + 1 by norm_num) (by norm_num)
        · exact C.wall.la (show -(1 + 1) < (0 : ℝ) by norm_num) (show -1 < (0 : ℝ) by norm_num) (by norm_num)
      obtain ⟨u, -, hu2⟩ := exists_between h3
      have h4 : u ∈ {s | z ∈ e.exterior s} := by
        refine C.adm hslit ?_ ζ hζ
        rcases lt_max_iff.1 hu2 with h | h
        · exact Or.inl ⟨1 + 1, by norm_num, h⟩
        · exact Or.inr ⟨-(1 + 1), by norm_num, h⟩
      rw [h] at h4; exact h4
    obtain ⟨b, hb, hsb⟩ := exists_lt_of_lt_csSup hne hs
    exact hanti hsb.le hb
  have hlim : Tendsto (fun s => uread e p s F Θ ζ) (𝓝[<] (e.loss z)) (𝓝 (cone0 p ζ)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨R', hR', hMR', hRδ⟩ := hchoice (δ / 2) (by linarith)
    filter_upwards [Ioo_mem_nhdsLT (hlate R' hR')] with s hs
    rw [Real.dist_eq]
    have h1 := hest R' hR' s hs.1.le (C.adm_of_lt hslit hζ (hin s hs.2)) ζ hζ (hζM.trans_lt hMR')
    linarith [h1.trans (hbd hR' hRδ)]
  have hval : e.mean p t z = cone0 p ζ + ((p.A + p.σ) * (F ζ).im + p.b * (F ζ).re + p.σ * Θ (ζ, ζ)) := by
    unfold PlaneRay.mean
    rw [ite_eq_right hz]
    refine Tendsto.limUnder_eq ?_
    refine (hlim.add_const ((p.A + p.σ) * (F ζ).im + p.b * (F ζ).re + p.σ * Θ (ζ, ζ))).congr fun s => ?_
    unfold uread; ring
  have : mread e p t F Θ ζ - cone0 p ζ = 0 := by
    unfold mread
    rw [hval]; ring
  rw [this, abs_zero]; exact hε.le

end IGBlueprint.Lib.N29_7Fin
