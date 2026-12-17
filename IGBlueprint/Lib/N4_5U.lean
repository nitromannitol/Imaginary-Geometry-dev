import QuantumZipper.Proofs.Complex.KoebeDistortion
import QuantumZipper.Proofs.Complex.BasicsReflection
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Node 4.5, the frozen value: maps real on growing intervals tend to the identity

The analytic core of the convergence of the maps in the printed proof (IG.tex 1767-1796, "by kernel
convergence `J_t → id`"): a univalent map of `ℍ` into `ℍ` that is real on a long real interval is
close to an affine map; normalized at `0` and `1` it is close to the identity.

* `norm_deriv2_le`: for `f` univalent on `B(0, R)` and `‖u‖ ≤ R/2`,
  `‖f''(u)‖ ≤ K ‖f'(0)‖ / R` (Koebe's distortion theorem and the weak Bieberbach inequality of
  QuantumZipper's `KoebeDistortion`).
* `norm_deriv_sub_le`, `norm_sub_linear_le`: hence `f'` and `f − f(0) − f'(0) z` are small on
  `B(0, R/2)`.
* **`tendstoUniformlyOn_id`**: univalent maps `ψₙ` on `B(0, Rₙ)` with `Rₙ → ∞`, `ψₙ(0) = 0` and
  `ψₙ(1) = 1` converge to the identity uniformly on every closed disc, with their derivatives.
* **`exists_univalent_reflection`**: a univalent map of `ℍ` into `ℍ`, continuous up to `(−R, R)` and
  real there, extends by Schwarz reflection to a univalent map of `B(0, R)`.
* **`tendsto_id_of_real`**: univalent maps of `ℍ ∩ B(0, rₙ)` into `ℍ`, continuous up to and real on
  `(−rₙ, rₙ)`, with `rₙ → ∞`, fixing `0` and `1`, converge to the identity uniformly on bounded parts
  of `ℍ̄`, and their derivatives to `1` on bounded parts of `ℍ`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N4_5U

open QuantumZipper.CA.Koebe

/-- The constant of the second derivative bound. -/
def kC : ℝ := 2 * koebeDistExp * 2 ^ koebeDistExp

theorem kC_pos : 0 < kC := by
  unfold kC
  have := koebeDistExp_pos
  positivity

variable {f : ℂ → ℂ} {R : ℝ}

theorem norm_deriv2_le (hd : DifferentiableOn ℂ f (ball 0 R)) (hinj : InjOn f (ball 0 R))
    {u : ℂ} (hu : ‖u‖ ≤ R / 2) (hR : 0 < R) :
    ‖deriv (deriv f) u‖ ≤ kC * ‖deriv f 0‖ / R := by
  have hρ : R / 2 ≤ R - ‖u‖ := by linarith
  have hρ0 : 0 < R - ‖u‖ := by linarith
  have hsub : ball u (R - ‖u‖) ⊆ ball 0 R := fun z hz => by
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - u) + u‖ := by ring_nf
      _ ≤ ‖z - u‖ + ‖u‖ := norm_add_le _ _
      _ < R := by linarith
  have h1 := mul_norm_deriv2_le (hd.mono hsub) (hinj.mono hsub) hρ0
  have huB : u ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]; linarith
  have h2 := norm_deriv_le_distortion hd hinj huB
  have hs : 1 / 2 ≤ 1 - dist u 0 / R := by
    rw [dist_zero_right]
    have : ‖u‖ / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
    linarith
  have h3 : (1 - dist u 0 / R) ^ (-koebeDistExp) ≤ 2 ^ koebeDistExp := by
    have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hs
      (by linarith [koebeDistExp_pos] : -koebeDistExp ≤ 0)
    refine this.trans (le_of_eq ?_)
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
  have hC := koebeDistExp_pos
  have h4 : ‖deriv f u‖ ≤ ‖deriv f 0‖ * 2 ^ koebeDistExp :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  rw [le_div_iff₀ hR]
  have h5 : (R - ‖u‖) * ‖deriv (deriv f) u‖ ≤ koebeDistExp * (‖deriv f 0‖ * 2 ^ koebeDistExp) :=
    h1.trans (mul_le_mul_of_nonneg_left h4 hC.le)
  have h6 : R / 2 * ‖deriv (deriv f) u‖ ≤ (R - ‖u‖) * ‖deriv (deriv f) u‖ :=
    mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
  unfold kC
  nlinarith [norm_nonneg (deriv (deriv f) u)]

theorem norm_deriv_sub_le (hd : DifferentiableOn ℂ f (ball 0 R)) (hinj : InjOn f (ball 0 R))
    {w : ℂ} (hw : ‖w‖ ≤ R / 2) (hR : 0 < R) :
    ‖deriv f w - deriv f 0‖ ≤ kC * ‖deriv f 0‖ / R * ‖w‖ := by
  have hsub : closedBall (0 : ℂ) ‖w‖ ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hdd : DifferentiableOn ℂ (deriv f) (ball 0 R) := hd.deriv isOpen_ball
  have := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_deriv_le (f := deriv f)
    (C := kC * ‖deriv f 0‖ / R)
    (fun z hz => hdd.differentiableAt (isOpen_ball.mem_nhds (hsub hz)))
    (fun z hz => norm_deriv2_le hd hinj ((mem_closedBall_zero_iff.1 hz).trans hw) hR)
    (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.2 le_rfl)
  simpa using this

theorem norm_sub_linear_le (hd : DifferentiableOn ℂ f (ball 0 R)) (hinj : InjOn f (ball 0 R))
    {w : ℂ} (hw : ‖w‖ ≤ R / 2) (hR : 0 < R) :
    ‖f w - f 0 - deriv f 0 * w‖ ≤ kC * ‖deriv f 0‖ / R * ‖w‖ ^ 2 := by
  have hsub : closedBall (0 : ℂ) ‖w‖ ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  set g : ℂ → ℂ := fun z => f z - deriv f 0 * z
  have hg : ∀ z ∈ closedBall (0 : ℂ) ‖w‖, HasDerivAt g (deriv f z - deriv f 0) z := fun z hz => by
    have h1 : HasDerivAt f (deriv f z) z :=
      (hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have h2 := h1.sub ((hasDerivAt_id' z).const_mul (deriv f 0))
    rw [mul_one] at h2
    exact h2
  have := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (C := kC * ‖deriv f 0‖ / R * ‖w‖) (fun z hz => (hg z hz).hasDerivWithinAt)
    (fun z hz => (norm_deriv_sub_le hd hinj ((mem_closedBall_zero_iff.1 hz).trans hw) hR).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (by
        have := kC_pos; positivity)))
    (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.2 le_rfl)
  simp only [g, sub_zero, mul_zero] at this
  calc ‖f w - f 0 - deriv f 0 * w‖ = ‖f w - deriv f 0 * w - f 0‖ := by ring_nf
    _ ≤ kC * ‖deriv f 0‖ / R * ‖w‖ * ‖w‖ := this
    _ = kC * ‖deriv f 0‖ / R * ‖w‖ ^ 2 := by ring

/-- The explicit bounds behind `tendstoUniformlyOn_id`. -/
theorem bounds (hd : DifferentiableOn ℂ f (ball 0 R)) (hinj : InjOn f (ball 0 R))
    (h0 : f 0 = 0) (h1 : f 1 = 1) {ρ : ℝ} (hR : max (2 * ρ) (max 2 (2 * kC)) ≤ R)
    {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w - w‖ ≤ 2 * kC * (ρ ^ 2 + ρ + 1) / R ∧
      ‖deriv f w - 1‖ ≤ 2 * kC * (ρ ^ 2 + ρ + 1) / R := by
  have hK := kC_pos
  have hR2 : 2 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRK : 2 * kC ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRρ : 2 * ρ ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  set d := deriv f 0
  -- the derivative at `0`
  have hone := norm_sub_linear_le hd hinj (w := 1) (by rw [norm_one]; linarith) hR0
  simp only [h0, h1, norm_one, one_pow, mul_one, sub_zero] at hone
  have hd2 : ‖d‖ ≤ 2 := by
    have h2 : ‖d‖ ≤ 1 + kC * ‖d‖ / R := by
      calc ‖d‖ = ‖1 - (1 - d)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖1 - d‖ := norm_sub_le _ _
        _ ≤ 1 + kC * ‖d‖ / R := by rw [norm_one]; linarith
    have h3 : kC * ‖d‖ / R ≤ ‖d‖ / 2 := by
      rw [div_le_iff₀ hR0]; nlinarith [norm_nonneg d]
    linarith
  have hd1 : ‖d - 1‖ ≤ 2 * kC / R := by
    rw [norm_sub_rev]
    refine hone.trans ?_
    rw [div_le_div_iff_of_pos_right hR0]
    nlinarith [norm_nonneg d]
  have hwR : ‖w‖ ≤ R / 2 := by linarith
  have hlin := norm_sub_linear_le hd hinj hwR hR0
  have hder := norm_deriv_sub_le hd hinj hwR hR0
  rw [h0, sub_zero] at hlin
  have hw0 := norm_nonneg w
  constructor
  · calc ‖f w - w‖ = ‖(f w - d * w) + (d - 1) * w‖ := by ring_nf
      _ ≤ ‖f w - d * w‖ + ‖d - 1‖ * ‖w‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ kC * 2 / R * ρ ^ 2 + 2 * kC / R * ρ := by
          gcongr
          · exact hlin.trans (by gcongr)
      _ ≤ 2 * kC * (ρ ^ 2 + ρ + 1) / R := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
            div_le_div_iff_of_pos_right hR0]
          nlinarith
  · calc ‖deriv f w - 1‖ = ‖(deriv f w - d) + (d - 1)‖ := by ring_nf
      _ ≤ ‖deriv f w - d‖ + ‖d - 1‖ := norm_add_le _ _
      _ ≤ kC * 2 / R * ρ + 2 * kC / R := by
          gcongr
          exact hder.trans (by gcongr)
      _ ≤ 2 * kC * (ρ ^ 2 + ρ + 1) / R := by
          rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hR0]
          nlinarith

/-- **Univalent maps on growing discs normalized at `0` and `1` tend to the identity.** -/
theorem tendstoUniformlyOn_id {ι : Type*} {l : Filter ι} {ψ : ι → ℂ → ℂ} {r : ι → ℝ}
    (hr : Tendsto r l atTop)
    (hd : ∀ n, DifferentiableOn ℂ (ψ n) (ball 0 (r n))) (hinj : ∀ n, InjOn (ψ n) (ball 0 (r n)))
    (h0 : ∀ n, ψ n 0 = 0) (h1 : ∀ n, ψ n 1 = 1) (ρ : ℝ) :
    TendstoUniformlyOn ψ id l (closedBall 0 ρ) ∧
      TendstoUniformlyOn (fun n => deriv (ψ n)) (fun _ => 1) l (closedBall 0 ρ) := by
  have hK := kC_pos
  set ρ' := max ρ 0
  have hρ' : 0 ≤ ρ' := le_max_right _ _
  set A := 2 * kC * (ρ' ^ 2 + ρ' + 1)
  have hA : 0 < A := by positivity
  have key : ∀ ε > 0, ∀ᶠ n in l, ∀ w ∈ closedBall (0 : ℂ) ρ,
      ‖ψ n w - w‖ < ε ∧ ‖deriv (ψ n) w - 1‖ < ε := by
    intro ε hε
    filter_upwards [hr.eventually_ge_atTop (max (max (2 * ρ') (max 2 (2 * kC))) (2 * A / ε))]
      with n hn w hw
    have hn1 := (le_max_left _ _).trans hn
    have hn2 := (le_max_right _ _).trans hn
    have hR0 : 0 < r n := lt_of_lt_of_le (by positivity) hn2
    have hw' : ‖w‖ ≤ ρ' := (mem_closedBall_zero_iff.1 hw).trans (le_max_left _ _)
    obtain ⟨b1, b2⟩ := bounds (hd n) (hinj n) (h0 n) (h1 n) hn1 hw'
    have hlt : A / r n < ε := by
      rw [div_lt_iff₀ hR0]
      rw [div_le_iff₀ hε] at hn2
      nlinarith
    exact ⟨b1.trans_lt hlt, b2.trans_lt hlt⟩
  constructor
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [key ε hε] with n hn w hw
    rw [dist_comm, dist_eq_norm]
    exact (hn w hw).1
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [key ε hε] with n hn w hw
    rw [dist_comm, dist_eq_norm]
    exact (hn w hw).2

section Reflection

open QuantumZipper

variable {ψ G : ℂ → ℂ}

theorem im_pos_iff (hmap : MapsTo ψ (H ∩ ball 0 R) H)
    (hreal : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (ψ z).im = 0)
    (hE : EqOn G ψ (Hbar ∩ ball 0 R)) (hS : ∀ z ∈ ball (0 : ℂ) R, G (conj z) = conj (G z))
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) R) :
    (0 < (G u).im ↔ 0 < u.im) ∧ ((G u).im = 0 ↔ u.im = 0) := by
  have hcu : conj u ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, Complex.norm_conj]; rwa [mem_ball, dist_zero_right] at hu
  rcases lt_trichotomy u.im 0 with h | h | h
  · have hc : 0 < (conj u).im := by simp; linarith
    have e : G u = conj (G (conj u)) := by
      rw [hS u hu, Complex.conj_conj]
    have e2 : G (conj u) = ψ (conj u) := hE ⟨hc.le, hcu⟩
    have hp : 0 < (ψ (conj u)).im := hmap ⟨hc, hcu⟩
    rw [e, e2, Complex.conj_im]
    constructor <;> constructor <;> intro hh <;> linarith
  · have e : G u = ψ u := hE ⟨h.ge, hu⟩
    rw [e, hreal u hu h, h]
    simp
  · have e : G u = ψ u := hE ⟨h.le, hu⟩
    have hp : 0 < (ψ u).im := hmap ⟨h, hu⟩
    rw [e]
    constructor <;> constructor <;> intro hh <;> linarith

/-- **Schwarz reflection of a univalent map.** -/
theorem exists_univalent_reflection (hd : DifferentiableOn ℂ ψ (H ∩ ball 0 R))
    (hinj : InjOn ψ (H ∩ ball 0 R)) (hmap : MapsTo ψ (H ∩ ball 0 R) H)
    (hc : ContinuousOn ψ (Hbar ∩ ball 0 R))
    (hreal : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (ψ z).im = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧ InjOn G (ball 0 R) ∧
      EqOn G ψ (Hbar ∩ ball 0 R) := by
  have e0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  obtain ⟨G, hGd, hGE, hGS⟩ := QuantumZipper.CA.exists_reflection_extension (x := 0) (r := R)
    (by rwa [e0]) (by rwa [e0]) (by rwa [e0])
  rw [e0] at hGd hGE hGS
  have hcls := fun u (hu : u ∈ ball (0 : ℂ) R) => im_pos_iff hmap hreal hGE hGS hu
  have hconjB : ∀ u ∈ ball (0 : ℂ) R, conj u ∈ ball (0 : ℂ) R := fun u hu => by
    rw [mem_ball, dist_zero_right, Complex.norm_conj]; rwa [mem_ball, dist_zero_right] at hu
  -- injectivity on the upper part
  have hup : ∀ u ∈ ball (0 : ℂ) R, ∀ v ∈ ball (0 : ℂ) R, 0 < u.im → 0 < v.im → G u = G v →
      u = v := fun u hu v hv h1 h2 he => by
    rw [hGE ⟨h1.le, hu⟩, hGE ⟨h2.le, hv⟩] at he
    exact hinj ⟨h1, hu⟩ ⟨h2, hv⟩ he
  -- injectivity on the lower part
  have hlow : ∀ u ∈ ball (0 : ℂ) R, ∀ v ∈ ball (0 : ℂ) R, u.im < 0 → v.im < 0 → G u = G v →
      u = v := fun u hu v hv h1 h2 he => by
    have he' : G (conj u) = G (conj v) := by rw [hGS u hu, hGS v hv, he]
    have := hup _ (hconjB u hu) _ (hconjB v hv) (by simp; linarith) (by simp; linarith) he'
    simpa using congrArg conj this
  -- open at a real point
  have hopen : ∀ u ∈ ball (0 : ℂ) R, u.im = 0 → 𝓝 (G u) ≤ map G (𝓝 u) := fun u hu hu0 => by
    have han : AnalyticAt ℂ G u := hGd.analyticAt (isOpen_ball.mem_nhds hu)
    rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hle
    · exfalso
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
        (hconst.and (isOpen_ball.mem_nhds hu))
      have hpt : ∀ c : ℝ, 0 < c → c < δ →
          (u + Complex.I * (c : ℂ)) ∈ ball (0 : ℂ) R ∧ 0 < (u + Complex.I * (c : ℂ)).im ∧
            G (u + Complex.I * (c : ℂ)) = G u := fun c hc0 hc1 => by
        have hd' : dist (u + Complex.I * (c : ℂ)) u < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
          exact hc1
        obtain ⟨h1, h2⟩ := hball hd'
        refine ⟨h2, by simp [hu0, hc0], h1⟩
      obtain ⟨a1, a2, a3⟩ := hpt (δ / 2) (by positivity) (by linarith)
      obtain ⟨b1, b2, b3⟩ := hpt (δ / 3) (by positivity) (by linarith)
      have := hup _ a1 _ b1 a2 b2 (a3.trans b3.symm)
      have h' := congrArg Complex.im this
      simp at h'
      linarith
    · exact hle
  refine ⟨G, hGd, fun u hu v hv he => ?_, hGE⟩
  obtain ⟨hu1, hu2⟩ := hcls u hu
  obtain ⟨hv1, hv2⟩ := hcls v hv
  rcases lt_trichotomy u.im 0 with h | h | h
  · have hvn : v.im < 0 := by
      rcases lt_trichotomy v.im 0 with h' | h' | h'
      · exact h'
      · have := hv2.2 h'; rw [← he] at this; exact absurd (hu2.1 this) h.ne
      · have := hv1.2 h'; rw [← he] at this; exact absurd (hu1.1 this) (by linarith)
    exact hlow u hu v hv h hvn he
  · have hvz : v.im = 0 := by
      rw [← hv2, ← he]; exact hu2.2 h
    -- two real points with the same value
    by_contra hne
    have hdist : 0 < dist u v := dist_pos.2 hne
    set δ := dist u v / 2
    have hδ : 0 < δ := by positivity
    have hBu : ball u δ ∩ ball 0 R ∈ 𝓝 u := inter_mem (ball_mem_nhds u hδ) (isOpen_ball.mem_nhds hu)
    have hBv : ball v δ ∩ ball 0 R ∈ 𝓝 v := inter_mem (ball_mem_nhds v hδ) (isOpen_ball.mem_nhds hv)
    have hIu : G '' (ball u δ ∩ ball 0 R) ∈ 𝓝 (G u) :=
      hopen u hu h (mem_map.2 (mem_of_superset hBu (subset_preimage_image _ _)))
    have hIv : G '' (ball v δ ∩ ball 0 R) ∈ 𝓝 (G u) := by
      rw [he]
      exact hopen v hv hvz (mem_map.2 (mem_of_superset hBv (subset_preimage_image _ _)))
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem hIu hIv)
    set y := G u + Complex.I * ((ε / 2 : ℝ) : ℂ)
    have hy : y ∈ ball (G u) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hyim : 0 < y.im := by
      have : (G u).im = 0 := hu2.2 h
      simp [y, this, hε]
    obtain ⟨⟨u', ⟨hu'δ, hu'B⟩, hu'e⟩, ⟨v', ⟨hv'δ, hv'B⟩, hv'e⟩⟩ := hεs hy
    have hu'p : 0 < u'.im := (hcls u' hu'B).1.1 (by rw [hu'e]; exact hyim)
    have hv'p : 0 < v'.im := (hcls v' hv'B).1.1 (by rw [hv'e]; exact hyim)
    have huv : u' = v' := hup u' hu'B v' hv'B hu'p hv'p (hu'e.trans hv'e.symm)
    rw [huv] at hu'δ
    have : dist u v < dist u v := by
      calc dist u v ≤ dist u v' + dist v' v := dist_triangle _ _ _
        _ < δ + δ := by
            rw [dist_comm u v']
            exact add_lt_add hu'δ hv'δ
        _ = dist u v := by ring
    exact lt_irrefl _ this
  · have hvp : 0 < v.im := by
      rw [← hv1, ← he]; exact hu1.2 h
    exact hup u hu v hv h hvp he

/-- **Maps real on growing intervals tend to the identity.** -/
theorem tendsto_id_of_real {ι : Type*} {l : Filter ι} {ψ : ι → ℂ → ℂ} {r : ι → ℝ}
    (hr : Tendsto r l atTop)
    (hd : ∀ n, DifferentiableOn ℂ (ψ n) (H ∩ ball 0 (r n)))
    (hinj : ∀ n, InjOn (ψ n) (H ∩ ball 0 (r n))) (hmap : ∀ n, MapsTo (ψ n) (H ∩ ball 0 (r n)) H)
    (hc : ∀ n, ContinuousOn (ψ n) (Hbar ∩ ball 0 (r n)))
    (hreal : ∀ n, ∀ z ∈ ball (0 : ℂ) (r n), z.im = 0 → (ψ n z).im = 0)
    (h0 : ∀ n, ψ n 0 = 0) (h1 : ∀ n, ψ n 1 = 1) (ρ : ℝ) :
    TendstoUniformlyOn ψ id l (Hbar ∩ closedBall 0 ρ) ∧
      TendstoUniformlyOn (fun n => deriv (ψ n)) (fun _ => 1) l (H ∩ closedBall 0 ρ) := by
  have hG := fun n => exists_univalent_reflection (hd n) (hinj n) (hmap n) (hc n) (hreal n)
  choose G hGd hGi hGE using hG
  open scoped Classical in
  set G' : ι → ℂ → ℂ := fun n => if 1 < r n then G n else id
  have hG'd : ∀ n, DifferentiableOn ℂ (G' n) (ball 0 (r n)) := fun n => by
    by_cases h : 1 < r n
    · simp only [G', ite_eq_left h]; exact hGd n
    · simp only [G', ite_eq_right h]; exact differentiableOn_id
  have hG'i : ∀ n, InjOn (G' n) (ball 0 (r n)) := fun n => by
    by_cases h : 1 < r n
    · simp only [G', ite_eq_left h]; exact hGi n
    · simp only [G', ite_eq_right h]; exact injOn_id _
  have hmem : ∀ n, 1 < r n → ∀ x : ℝ, |x| ≤ 1 → (x : ℂ) ∈ Hbar ∩ ball 0 (r n) := fun n h x hx =>
    ⟨by simp [Hbar], by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith⟩
  have hG'0 : ∀ n, G' n 0 = 0 := fun n => by
    by_cases h : 1 < r n
    · simp only [G', ite_eq_left h]
      have := hGE n (hmem n h 0 (by simp))
      rw [Complex.ofReal_zero] at this
      rw [this, h0 n]
    · simp [G', h]
  have hG'1 : ∀ n, G' n 1 = 1 := fun n => by
    by_cases h : 1 < r n
    · simp only [G', ite_eq_left h]
      have := hGE n (hmem n h 1 (by simp))
      rw [Complex.ofReal_one] at this
      rw [this, h1 n]
    · simp [G', h]
  obtain ⟨hu, hdu⟩ := tendstoUniformlyOn_id hr hG'd hG'i hG'0 hG'1 ρ
  have hev : ∀ᶠ n in l, max ρ 1 + 1 < r n := hr.eventually_gt_atTop _
  have hsubB : ∀ n, max ρ 1 + 1 < r n → closedBall (0 : ℂ) ρ ⊆ ball 0 (r n) := fun n h =>
    closedBall_subset_ball (by linarith [le_max_left ρ 1])
  constructor
  · refine (hu.mono inter_subset_right).congr ?_
    filter_upwards [hev] with n hn z hz
    have h1n : 1 < r n := by linarith [le_max_right ρ 1]
    simp only [G', ite_eq_left h1n]
    exact hGE n ⟨hz.1, hsubB n hn hz.2⟩
  · refine (hdu.mono inter_subset_right).congr ?_
    filter_upwards [hev] with n hn z hz
    have h1n : 1 < r n := by linarith [le_max_right ρ 1]
    have hzB : z ∈ H ∩ ball 0 (r n) := ⟨hz.1, hsubB n hn hz.2⟩
    have hop : IsOpen (H ∩ ball (0 : ℂ) (r n)) := isOpen_H.inter isOpen_ball
    have heq : G' n =ᶠ[𝓝 z] ψ n := by
      filter_upwards [hop.mem_nhds hzB] with y hy
      simp only [G', ite_eq_left h1n]
      exact hGE n ⟨le_of_lt (show 0 < y.im from hy.1), hy.2⟩
    exact heq.deriv_eq

end Reflection

end IGBlueprint.Lib.N4_5U
