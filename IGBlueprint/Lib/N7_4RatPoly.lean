import IGBlueprint.Lib.N5_2PocketReflection
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N6_4Real
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_5ZR
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Node 7.4, a countable family of charts covering every pocket. A chart of the unit half disk
into a pocket, reflected across the free ray, is approximated by its Taylor polynomials, and
injectivity, the real boundary and the covered point survive a small perturbation of the chart and
its derivative. So polynomials with rational coefficients suffice. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA (schwarzReflect)
open InteractingSLE.R16 (IsRealBoundaryConformal)

/-! ### 1. The slit map `u ↦ 2u / (1 + u²)` -/

/-- The conformal map of the unit disk onto the plane slit along `(-∞, -1]` and `[1, ∞)`. -/
def slitMap (u : ℂ) : ℂ := 2 * u / (1 + u ^ 2)

theorem slitMap_denom {u : ℂ} (hu : ‖u‖ < 1) : 1 + u ^ 2 ≠ 0 := by
  intro h
  have h1 : u ^ 2 = -1 := by linear_combination h
  have h2 : ‖u‖ ^ 2 = 1 := by rw [← norm_pow, h1, norm_neg, norm_one]
  nlinarith [norm_nonneg u]

theorem slitMap_im (u : ℂ) :
    (slitMap u).im = 2 * u.im * (1 - Complex.normSq u) / Complex.normSq (1 + u ^ 2) := by
  have h1 : (1 + u ^ 2).re = 1 + u.re ^ 2 - u.im ^ 2 := by
    rw [sq]; simp only [Complex.add_re, Complex.one_re, Complex.mul_re]; ring
  have h2 : (1 + u ^ 2).im = 2 * u.re * u.im := by
    rw [sq]; simp only [Complex.add_im, Complex.one_im, Complex.mul_im]; ring
  have h3 : (2 * u).re = 2 * u.re := by simp
  have h4 : (2 * u).im = 2 * u.im := by simp
  unfold slitMap
  rw [Complex.div_im, h1, h2, h3, h4, ← sub_div, Complex.normSq_apply u]
  congr 1; ring

theorem slitMap_differentiableAt {u : ℂ} (hu : ‖u‖ < 1) : DifferentiableAt ℂ slitMap u := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 2 * z) u := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 + z ^ 2) u := by fun_prop
  exact h1.div h2 (slitMap_denom hu)

theorem slitMap_injOn : InjOn slitMap (ball (0 : ℂ) 1) := by
  intro u hu v hv he
  rw [mem_ball_zero_iff] at hu hv
  have h1 := slitMap_denom hu
  have h2 := slitMap_denom hv
  unfold slitMap at he
  rw [div_eq_div_iff h1 h2] at he
  have hf : (u - v) * (1 - u * v) = 0 := by linear_combination he / 2
  rcases mul_eq_zero.1 hf with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have h3 : u * v = 1 := by linear_combination -h
    have h4 : ‖u‖ * ‖v‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg u, norm_nonneg v]

theorem slitMap_im_pos {u : ℂ} (hu : ‖u‖ < 1) (hi : 0 < u.im) : 0 < (slitMap u).im := by
  rw [slitMap_im, Complex.normSq_eq_norm_sq u]
  have h1 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  exact div_pos (by positivity) (Complex.normSq_pos.2 (slitMap_denom hu))

theorem slitMap_ofReal (x : ℝ) : slitMap (x : ℂ) = ((2 * x / (1 + x ^ 2) : ℝ) : ℂ) := by
  unfold slitMap; push_cast; ring

theorem abs_slit_lt {x : ℝ} (hx : |x| < 1) : |2 * x / (1 + x ^ 2)| < 1 := by
  have h0 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ h0]; nlinarith
  · rw [div_lt_iff₀ h0]; nlinarith

/-- The slit map covers the upper half-plane by the upper half of the unit disk. -/
theorem exists_slitMap {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∃ u : ℂ, ‖u‖ < 1 ∧ 0 < u.im ∧ slitMap u = ζ := by
  have hζ0 : ζ ≠ 0 := fun h => by rw [h] at hζ; simp at hζ
  have key : ∀ u : ℂ, ζ * (1 + u ^ 2) = 2 * u → slitMap u = ζ := by
    intro u hu
    have hd : 1 + u ^ 2 ≠ 0 := fun h => by
      rw [h, mul_zero] at hu
      have hu0 : u = 0 := (mul_eq_zero.1 hu.symm).resolve_left two_ne_zero
      rw [hu0] at h; norm_num at h
    unfold slitMap
    rw [← hu, mul_div_assoc, div_self hd, mul_one]
  have hn1 : ∀ u : ℂ, ζ * (1 + u ^ 2) = 2 * u → ‖u‖ ≠ 1 := by
    intro u hu hn
    have h := slitMap_im u
    rw [key u hu, Complex.normSq_eq_norm_sq u, hn] at h
    have h0 : ζ.im = 0 := by rw [h]; norm_num
    linarith
  have hfin : ∀ u : ℂ, ζ * (1 + u ^ 2) = 2 * u → ‖u‖ < 1 →
      ∃ u : ℂ, ‖u‖ < 1 ∧ 0 < u.im ∧ slitMap u = ζ := by
    intro u hu hn
    refine ⟨u, hn, ?_, key u hu⟩
    by_contra hneg
    have h := slitMap_im u
    rw [key u hu, Complex.normSq_eq_norm_sq u] at h
    have h1 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have h2 : 2 * u.im * (1 - ‖u‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hneg]) h1.le
    have h3 := div_nonpos_of_nonpos_of_nonneg h2 (Complex.normSq_nonneg (1 + u ^ 2))
    linarith
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (1 - ζ ^ 2) (n := 2) two_pos
  obtain ⟨u, hu⟩ : ∃ u : ℂ, ζ * u = 1 - d := ⟨(1 - d) / ζ, mul_div_cancel₀ _ hζ0⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ, ζ * v = 1 + d := ⟨(1 + d) / ζ, mul_div_cancel₀ _ hζ0⟩
  have eu : ζ * (1 + u ^ 2) = 2 * u :=
    mul_left_cancel₀ hζ0 (by linear_combination (ζ * u - 1 - d) * hu + hd)
  have ev : ζ * (1 + v ^ 2) = 2 * v :=
    mul_left_cancel₀ hζ0 (by linear_combination (ζ * v - 1 + d) * hv + hd)
  have huv : u * v = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hζ0) (by linear_combination (ζ * v) * hu + (1 - d) * hv - hd)
  have hnn : ‖u‖ * ‖v‖ = 1 := by rw [← norm_mul, huv, norm_one]
  rcases lt_trichotomy ‖u‖ 1 with h | h | h
  · exact hfin u eu h
  · exact absurd h (hn1 u eu)
  · exact hfin v ev (by nlinarith [norm_nonneg v])

/-! ### 2. Polynomials with rational coefficients -/

/-- Evaluation of a rational-coefficient polynomial `cs : List ℚ` at `z : ℂ`. -/
def ratPolyEval (cs : List ℚ) (z : ℂ) : ℂ :=
  ∑ i : Fin cs.length, ((cs.get i : ℝ) : ℂ) * z ^ i.1

theorem ratPolyEval_differentiable (cs : List ℚ) : Differentiable ℂ (ratPolyEval cs) := by
  unfold ratPolyEval
  exact Differentiable.fun_sum fun i _ => (differentiable_const _).mul (differentiable_id.pow i.1)

theorem ratPolyEval_conj (cs : List ℚ) (z : ℂ) :
    ratPolyEval cs (conj z) = conj (ratPolyEval cs z) := by
  simp only [ratPolyEval, map_sum, map_mul, map_pow, Complex.conj_ofReal]

theorem ratPolyEval_real (cs : List ℚ) (x : ℝ) : (ratPolyEval cs (x : ℂ)).im = 0 := by
  have h := ratPolyEval_conj cs (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

theorem ratPolyEval_ofFn (N : ℕ) (q : ℕ → ℚ) (z : ℂ) :
    ratPolyEval (List.ofFn fun i : Fin N => q i) z =
      ∑ n ∈ Finset.range N, ((q n : ℝ) : ℂ) * z ^ n := by
  unfold ratPolyEval
  rw [Finset.sum_range]
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i => ?_
  simp

theorem deriv_symm {G : ℂ → ℂ} (h : ∀ z, G (conj z) = conj (G z)) (z : ℂ) :
    deriv G (conj z) = conj (deriv G z) := by
  have h1 : (conj ∘ G ∘ conj) = G := funext fun w => by simp [h]
  have h2 := congrFun (deriv_conj_conj (f := G)) z
  rw [h1] at h2
  rw [h2]; simp

theorem differentiable_deriv {G : ℂ → ℂ} (h : Differentiable ℂ G) : Differentiable ℂ (deriv G) :=
  fun z => (h.analyticAt z).deriv.differentiableAt

theorem ratPolyEval_deriv_real (cs : List ℚ) (x : ℝ) :
    (deriv (ratPolyEval cs) (x : ℂ)).im = 0 := by
  have h := deriv_symm (ratPolyEval_conj cs) (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

theorem ratPolyEval_deriv2_real (cs : List ℚ) (x : ℝ) :
    (deriv (deriv (ratPolyEval cs)) (x : ℂ)).im = 0 := by
  have h := deriv_symm (deriv_symm (ratPolyEval_conj cs)) (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-! ### 3. Approximation and stability -/

/-- A real-symmetric holomorphic function on a larger disk is close to a rational polynomial,
together with its derivative, on the closed unit disk. -/
theorem exists_ratPoly_near {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hd : DifferentiableOn ℂ g (ball 0 R))
    (hs : ∀ z ∈ ball (0 : ℂ) R, g (conj z) = conj (g z)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ cs : List ℚ, (∀ z ∈ closedBall (0 : ℂ) 1, ‖ratPolyEval cs z - g z‖ ≤ δ) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖deriv (ratPolyEval cs) z - deriv g z‖ ≤ δ := by
  obtain ⟨a, ha1, haR⟩ := exists_between hR
  obtain ⟨b, hab, hbR⟩ := exists_between haR
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set s : ℝ := (a - 1) / 2 with hsdef
  have hs0 : 0 < s := by rw [hsdef]; linarith
  set η : ℝ := min (δ / 2) (δ * s / 2) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  let a' : ℝ≥0 := ⟨a, ha0.le⟩
  let b' : ℝ≥0 := ⟨b, hb0.le⟩
  have hps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 b') 0 b' :=
    DifferentiableOn.hasFPowerSeriesOnBall (R := b') (hd.mono (closedBall_subset_ball hbR)) hb0
  have hab' : (a' : ℝ≥0∞) < (b' : ℝ≥0∞) := by exact_mod_cast hab
  have hu := Metric.tendstoUniformlyOn_iff.1 (hps.tendstoUniformlyOn hab') η hη
  obtain ⟨N, hN⟩ := hu.exists
  let c : ℕ → ℂ := fun n => (cauchyPowerSeries g 0 b').coeff n
  let T : ℂ → ℂ := fun y => ∑ n ∈ Finset.range N, (((c n).re : ℝ) : ℂ) * y ^ n
  have hSg : ∀ y ∈ ball (0 : ℂ) a, ‖(∑ n ∈ Finset.range N, c n * y ^ n) - g y‖ ≤ η := by
    intro y hy
    have h := hN y hy
    rw [dist_comm, dist_eq_norm, zero_add] at h
    refine le_of_eq_of_le ?_ h.le
    congr 2
    unfold FormalMultilinearSeries.partialSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  have hconj_mem : ∀ {y : ℂ} {t : ℝ}, y ∈ ball (0 : ℂ) t → conj y ∈ ball (0 : ℂ) t := by
    intro y t hy
    rw [mem_ball_zero_iff] at hy ⊢
    rwa [Complex.norm_conj]
  have hTg : ∀ y ∈ ball (0 : ℂ) a, ‖T y - g y‖ ≤ η := by
    intro y hy
    have h1 := hSg y hy
    have h2 := hSg (conj y) (hconj_mem hy)
    have hyR : y ∈ ball (0 : ℂ) R := ball_subset_ball haR.le hy
    have h3 : ‖(∑ n ∈ Finset.range N, conj (c n) * y ^ n) - g y‖ ≤ η := by
      rw [← Complex.norm_conj, map_sub, ← hs y hyR, map_sum]
      simpa only [map_mul, map_pow, Complex.conj_conj] using h2
    have h4 : T y - g y = (((∑ n ∈ Finset.range N, c n * y ^ n) - g y) +
        ((∑ n ∈ Finset.range N, conj (c n) * y ^ n) - g y)) / 2 := by
      have h5 : T y = ((∑ n ∈ Finset.range N, c n * y ^ n) +
          ∑ n ∈ Finset.range N, conj (c n) * y ^ n) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← add_mul, Complex.add_conj]
        push_cast; ring
      rw [h5]; ring
    rw [h4, norm_div]
    have h6 := norm_add_le ((∑ n ∈ Finset.range N, c n * y ^ n) - g y)
      ((∑ n ∈ Finset.range N, conj (c n) * y ^ n) - g y)
    have h7 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h7, div_le_iff₀ two_pos]
    linarith
  have hq : ∀ n : ℕ, ∃ q : ℚ, |(c n).re - q| < η / ((N + 1) * a ^ n) := fun n =>
    exists_rat_near _ (by positivity)
  choose q hq using hq
  set cs : List ℚ := List.ofFn fun i : Fin N => q i with hcs
  have hPT : ∀ y ∈ ball (0 : ℂ) a, ‖ratPolyEval cs y - T y‖ ≤ η := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rw [hcs, ratPolyEval_ofFn, ← Finset.sum_sub_distrib]
    have hterm : ∀ n ∈ Finset.range N,
        ‖((q n : ℝ) : ℂ) * y ^ n - (((c n).re : ℝ) : ℂ) * y ^ n‖ ≤ η / (N + 1) := by
      intro n _
      rw [← sub_mul, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      have h1 : ‖y‖ ^ n ≤ a ^ n := pow_le_pow_left₀ (norm_nonneg y) hy.le n
      calc |(c n).re - q n| * ‖y‖ ^ n ≤ η / ((N + 1) * a ^ n) * a ^ n :=
            mul_le_mul (hq n).le h1 (by positivity) (by positivity)
        _ = η / (N + 1) := by
            have : a ^ n ≠ 0 := by positivity
            field_simp
    refine (norm_sum_le_of_le _ hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hPg : ∀ y ∈ ball (0 : ℂ) a, ‖ratPolyEval cs y - g y‖ ≤ 2 * η := by
    intro y hy
    have h := norm_sub_le_norm_sub_add_norm_sub (ratPolyEval cs y) (T y) (g y)
    linarith [hPT y hy, hTg y hy]
  have hη1 : 2 * η ≤ δ := by linarith [min_le_left (δ / 2) (δ * s / 2)]
  have hη2 : 2 * η / s ≤ δ := by
    rw [div_le_iff₀ hs0]; linarith [min_le_right (δ / 2) (δ * s / 2)]
  refine ⟨cs, fun z hz => (hPg z (closedBall_subset_ball ha1 hz)).trans hη1, fun z hz => ?_⟩
  rw [mem_closedBall_zero_iff] at hz
  have hsub : closedBall z s ⊆ ball (0 : ℂ) a := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have h : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
    rw [hsdef] at hw; linarith
  have hdiff : DifferentiableOn ℂ (fun w => ratPolyEval cs w - g w) (ball 0 R) :=
    (ratPolyEval_differentiable cs).differentiableOn.sub hd
  have hzR : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have hda : DifferentiableAt ℂ g z := hd.differentiableAt (isOpen_ball.mem_nhds hzR)
  have hderiv : deriv (fun w => ratPolyEval cs w - g w) z =
      deriv (ratPolyEval cs) z - deriv g z :=
    ((ratPolyEval_differentiable cs z).hasDerivAt.sub hda.hasDerivAt).deriv
  rw [← hderiv]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs0 ?_ fun w hw =>
    hPg w (hsub (sphere_subset_closedBall hw))).trans hη2
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball z hs0.ne']
  exact hdiff.mono (hsub.trans (ball_subset_ball haR.le))

/-- A function whose derivative is close to that of `g` on a convex set keeps half of a lower
Lipschitz bound of `g`. -/
theorem lower_of_deriv_near {P g : ℂ → ℂ} {K : Set ℂ} (hK : Convex ℝ K) {m : ℝ}
    (hP : ∀ z ∈ K, DifferentiableAt ℂ P z) (hg : ∀ z ∈ K, DifferentiableAt ℂ g z)
    (hnear : ∀ z ∈ K, ‖deriv P z - deriv g z‖ ≤ m / 2)
    (hlow : ∀ u ∈ K, ∀ v ∈ K, m * ‖u - v‖ ≤ ‖g u - g v‖) :
    ∀ u ∈ K, ∀ v ∈ K, m / 2 * ‖u - v‖ ≤ ‖P u - P v‖ := by
  intro u hu v hv
  have h := hK.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fun z => P z - g z) (C := m / 2)
    (fun z hz => (hP z hz).sub (hg z hz))
    (fun z hz => by
      rw [show deriv (fun z => P z - g z) z = deriv P z - deriv g z from
        ((hP z hz).hasDerivAt.sub (hg z hz).hasDerivAt).deriv]
      exact hnear z hz) hv hu
  have h1 := hlow u hu v hv
  have h2 : ‖g u - g v‖ ≤ ‖P u - P v‖ + ‖(P u - g u) - (P v - g v)‖ := by
    have h3 : g u - g v = (P u - P v) - ((P u - g u) - (P v - g v)) := by ring
    rw [h3]; exact norm_sub_le _ _
  have h4 : ‖(P u - g u) - (P v - g v)‖ ≤ m / 2 * ‖u - v‖ := h
  linarith

/-- An injective holomorphic function has a lower Lipschitz bound on the closed unit disk. -/
theorem exists_lower {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hd : DifferentiableOn ℂ g (ball 0 R))
    (hi : InjOn g (ball 0 R)) :
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ closedBall (0 : ℂ) 1, ∀ v ∈ closedBall (0 : ℂ) 1,
      m * ‖u - v‖ ≤ ‖g u - g v‖ := by
  have hKR : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hda : ∀ z ∈ ball (0 : ℂ) R, DifferentiableAt ℂ g z := fun z hz =>
    hd.differentiableAt (isOpen_ball.mem_nhds hz)
  have hcpt : IsCompact (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have key : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      m * ‖x.1 - x.2‖ ≤ ‖g x.1 - g x.2‖ := by
    refine hcpt.induction_on (p := fun S => ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S,
      m * ‖x.1 - x.2‖ ≤ ‖g x.1 - g x.2‖) ⟨1, one_pos, fun x hx => hx.elim⟩ ?_ ?_ ?_
    · rintro S T hST ⟨m, hm, h⟩
      exact ⟨m, hm, fun x hx => h x (hST hx)⟩
    · rintro S T ⟨m, hm, h⟩ ⟨m', hm', h'⟩
      refine ⟨min m m', lt_min hm hm', fun x hx => ?_⟩
      rcases hx with hx | hx
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (h x hx)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (h' x hx)
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      have huR := hKR hu
      have hvR := hKR hv
      by_cases huv : u = v
      · subst huv
        have hne : deriv g u ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi huR
        have hdc : ContinuousAt (deriv g) u :=
          ((hd.analyticAt (isOpen_ball.mem_nhds huR)).deriv).continuousAt
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
          ((Metric.continuousAt_iff'.1 hdc _ (half_pos (norm_pos_iff.2 hne))).and
            (isOpen_ball.mem_nhds huR))
        have hlow := lower_of_deriv_near (P := g) (g := fun z => deriv g u * z) (m := ‖deriv g u‖)
          (convex_ball u ε) (fun z hz => hda z (hball z hz).2) (fun z _ => by fun_prop)
          (fun z hz => by
            have h1 : deriv (fun z => deriv g u * z) z = deriv g u := by
              simpa using ((hasDerivAt_id' z).const_mul (deriv g u)).deriv
            rw [h1, ← dist_eq_norm]; exact (hball z hz).1.le)
          (fun x _ y _ => by rw [← mul_sub, norm_mul])
        refine ⟨ball u ε ×ˢ ball u ε, mem_nhdsWithin_of_mem_nhds
          (prod_mem_nhds (ball_mem_nhds _ hε) (ball_mem_nhds _ hε)), ‖deriv g u‖ / 2,
          half_pos (norm_pos_iff.2 hne), fun x hx => hlow x.1 hx.1 x.2 hx.2⟩
      · have hc : 0 < ‖g u - g v‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun h => huv (hi huR hvR h))
        have hc1 : ContinuousAt (fun x : ℂ × ℂ => ‖g x.1 - g x.2‖) (u, v) := by
          have h1 : ContinuousAt (fun x : ℂ × ℂ => g x.1) (u, v) :=
            ContinuousAt.comp (g := g) (f := Prod.fst) (hda u huR).continuousAt continuousAt_fst
          have h2 : ContinuousAt (fun x : ℂ × ℂ => g x.2) (u, v) :=
            ContinuousAt.comp (g := g) (f := Prod.snd) (hda v hvR).continuousAt continuousAt_snd
          exact (h1.sub h2).norm
        have hc2 : ContinuousAt (fun x : ℂ × ℂ => ‖x.1 - x.2‖) (u, v) := by fun_prop
        have e1 : ∀ᶠ x : ℂ × ℂ in 𝓝 (u, v), ‖g u - g v‖ / 2 < ‖g x.1 - g x.2‖ :=
          hc1.eventually (lt_mem_nhds (half_lt_self hc))
        have e2 : ∀ᶠ x : ℂ × ℂ in 𝓝 (u, v), ‖x.1 - x.2‖ < ‖u - v‖ + 1 :=
          hc2.eventually (gt_mem_nhds (lt_add_one _))
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (e1.and e2),
          ‖g u - g v‖ / 2 / (‖u - v‖ + 1), by positivity, fun x hx => ?_⟩
        obtain ⟨h1, h2⟩ := hx
        have h3 : (0 : ℝ) < ‖u - v‖ + 1 := by positivity
        calc ‖g u - g v‖ / 2 / (‖u - v‖ + 1) * ‖x.1 - x.2‖
            ≤ ‖g u - g v‖ / 2 / (‖u - v‖ + 1) * (‖u - v‖ + 1) :=
              mul_le_mul_of_nonneg_left h2.le (by positivity)
          _ = ‖g u - g v‖ / 2 := div_mul_cancel₀ _ h3.ne'
          _ ≤ ‖g x.1 - g x.2‖ := h1.le
  obtain ⟨m, hm, h⟩ := key
  exact ⟨m, hm, fun u hu v hv => h (u, v) ⟨hu, hv⟩⟩

theorem halfDisk_subset_closedBall : halfDisk 1 ⊆ closedBall (0 : ℂ) 1 := fun _ hz =>
  ball_subset_closedBall hz.2

theorem convex_halfDisk : Convex ℝ (halfDisk 1) :=
  (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

/-- Every real-symmetric chart of a larger disk is replaced on the closed unit disk by a rational
polynomial with the same qualitative properties that still covers a prescribed point. -/
theorem exists_ratPoly_disc {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hi : InjOn g (ball 0 R))
    (hs : ∀ z ∈ ball (0 : ℂ) R, g (conj z) = conj (g z))
    (hup : ∀ z ∈ ball (0 : ℂ) R, 0 < z.im → 0 < (g z).im)
    (hinc : (g ((-1 : ℝ) : ℂ)).re < (g ((1 : ℝ) : ℂ)).re)
    {w₀ : ℂ} (hw₀ : w₀ ∈ halfDisk 1) :
    ∃ cs : List ℚ, InjOn (ratPolyEval cs) (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, deriv (ratPolyEval cs) z ≠ 0) ∧
      StrictMonoOn (fun x : ℝ => (ratPolyEval cs (x : ℂ)).re) (Icc (-1 : ℝ) 1) ∧
      (∀ z ∈ halfDisk 1, ∃ z' ∈ ball (0 : ℂ) R, 0 < z'.im ∧ g z' = ratPolyEval cs z) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ∃ y : ℝ, |y| < R ∧ g (y : ℂ) = ratPolyEval cs (x : ℂ)) ∧
      g w₀ ∈ ratPolyEval cs '' halfDisk 1 := by
  have hKR : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hda : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ g z := fun z hz =>
    hd.differentiableAt (isOpen_ball.mem_nhds (hKR hz))
  have hw1 : ‖w₀‖ < 1 := mem_ball_zero_iff.1 hw₀.2
  have hwi : 0 < w₀.im := hw₀.1
  have hwK := halfDisk_subset_closedBall hw₀
  obtain ⟨m, hm, hlow⟩ := exists_lower hR hd hi
  -- the derivative is bounded below
  obtain ⟨m₁, hm₁, hdlow⟩ : ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ z ∈ closedBall (0 : ℂ) 1, m₁ ≤ ‖deriv g z‖ := by
    have hc : ContinuousOn (fun z => ‖deriv g z‖) (closedBall (0 : ℂ) 1) := fun z hz =>
      ((hd.analyticAt (isOpen_ball.mem_nhds (hKR hz))).deriv).continuousAt.norm.continuousWithinAt
    obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hc
    exact ⟨‖deriv g z₁‖, norm_pos_iff.2
      (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi (hKR hz₁)), fun z hz => hmin hz⟩
  -- a neighborhood of the image of the closed disk stays in the image of the larger disk
  obtain ⟨δ₁, hδ₁, hthick⟩ : ∃ δ, 0 < δ ∧ thickening δ (g '' closedBall 0 1) ⊆ g '' ball 0 R :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hd.continuousOn.mono hKR)).exists_thickening_subset_open
      (QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hd hi isOpen_ball subset_rfl)
      (image_mono hKR)
  -- a closed disk around the marked point
  obtain ⟨ρ, hρ, hρsub⟩ : ∃ ρ : ℝ, 0 < ρ ∧ closedBall w₀ ρ ⊆ halfDisk 1 := by
    have ho : IsOpen (halfDisk 1) := N26_2.isOpen_halfDisk 1
    exact Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hw₀)
  have hgw : 0 < (g w₀).im := hup w₀ (hKR hwK) hwi
  -- one accuracy for all requirements
  obtain ⟨δ, hδ, h1, h2, h3, h4, h5, h6⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ m / 2 ∧ δ ≤ m₁ / 2 ∧ δ ≤ δ₁ / 2 ∧
      δ ≤ m * ρ / 8 ∧ δ ≤ (g w₀).im / 2 ∧
      δ ≤ ((g ((1 : ℝ) : ℂ)).re - (g ((-1 : ℝ) : ℂ)).re) / 4 := by
    have ev : ∀ a : ℝ, 0 < a → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ a := fun a ha => by
      filter_upwards [Ioc_mem_nhdsGT ha] with δ h using h.2
    have e0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    exact (e0.and ((ev _ (by positivity)).and ((ev _ (by positivity)).and ((ev _ (by positivity)).and
      ((ev _ (by positivity)).and ((ev _ (by positivity)).and (ev _ (by linarith)))))))).exists
  obtain ⟨cs, hv, hdv⟩ := exists_ratPoly_near hR hd hs hδ
  set P := ratPolyEval cs with hPdef
  have hPd : Differentiable ℂ P := ratPolyEval_differentiable cs
  have hPlow := lower_of_deriv_near (P := P) (convex_closedBall (0 : ℂ) 1) (fun z _ => hPd z) hda
    (fun z hz => (hdv z hz).trans h1) hlow
  have hPi : InjOn P (closedBall 0 1) := by
    intro u hu v hv' he
    have h := hPlow u hu v hv'
    rw [he, sub_self, norm_zero] at h
    have h' : ‖u - v‖ ≤ 0 := by
      by_contra hc
      have := mul_pos (half_pos hm) (not_le.1 hc)
      linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h')
  have hPne : ∀ z ∈ closedBall (0 : ℂ) 1, deriv P z ≠ 0 := by
    intro z hz h0
    have h := hdv z hz
    rw [h0, zero_sub, norm_neg] at h
    linarith [hdlow z hz]
  have hPmem : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ z' ∈ ball (0 : ℂ) R, g z' = P z := by
    intro z hz
    refine hthick (mem_thickening_iff.2 ⟨g z, mem_image_of_mem g hz, ?_⟩)
    rw [dist_eq_norm]; linarith [hv z hz]
  have hconj_mem : ∀ {y : ℂ}, y ∈ ball (0 : ℂ) R → conj y ∈ ball (0 : ℂ) R := by
    intro y hy
    rw [mem_ball_zero_iff] at hy ⊢
    rwa [Complex.norm_conj]
  -- the sign of the imaginary part of `g`
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (g z).im = 0 := by
    intro z hz h0
    have h := hs z hz
    rw [Complex.conj_eq_iff_im.2 h0] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  have hgn : ∀ z ∈ ball (0 : ℂ) R, z.im < 0 → (g z).im < 0 := by
    intro z hz h0
    have h := hup (conj z) (hconj_mem hz) (by rw [Complex.conj_im]; linarith)
    rw [hs z hz, Complex.conj_im] at h
    linarith
  have himP : ∀ z ∈ closedBall (0 : ℂ) 1, |(P z).im - (g z).im| ≤ δ := fun z hz => by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hv z hz)
  have hreP : ∀ z ∈ closedBall (0 : ℂ) 1, |(P z).re - (g z).re| ≤ δ := fun z hz => by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hv z hz)
  -- `P` maps the open half disk into the upper half-plane
  have hPup : ∀ z ∈ halfDisk 1, 0 < (P z).im := by
    have hne : ∀ z ∈ halfDisk 1, (P z).im ≠ 0 := by
      intro z hz h0
      have hzK := halfDisk_subset_closedBall hz
      have h : P (conj z) = P z := by
        rw [hPdef, ratPolyEval_conj]; exact Complex.conj_eq_iff_im.2 h0
      have hcK : conj z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, Complex.norm_conj]; exact mem_closedBall_zero_iff.1 hzK
      have h2 : z.im = 0 := Complex.conj_eq_iff_im.1 (hPi hcK hzK h)
      have h3 : 0 < z.im := hz.1
      linarith
    have hpos₀ : 0 < (P w₀).im := by linarith [(abs_le.1 (himP w₀ hwK)).1]
    intro z hz
    by_contra hneg
    have hiv := convex_halfDisk.isPreconnected.intermediate_value hz hw₀
      (Complex.continuous_im.comp hPd.continuous).continuousOn
    obtain ⟨z₂, hz₂, h0⟩ := hiv ⟨not_lt.1 hneg, hpos₀.le⟩
    exact hne z₂ hz₂ h0
  refine ⟨cs, hPi, hPne, ?_, ?_, ?_, ?_⟩
  · -- strict monotonicity on the real interval
    have hrK : ∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ closedBall (0 : ℂ) 1 := fun x hx => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
    have hc : ContinuousOn (fun x : ℝ => (P (x : ℂ)).re) (Icc (-1 : ℝ) 1) :=
      (Complex.continuous_re.comp (hPd.continuous.comp Complex.continuous_ofReal)).continuousOn
    have hinj : InjOn (fun x : ℝ => (P (x : ℂ)).re) (Icc (-1 : ℝ) 1) := by
      intro x hx y hy he
      have h : P (x : ℂ) = P (y : ℂ) := Complex.ext he
        ((ratPolyEval_real cs x).trans (ratPolyEval_real cs y).symm)
      exact Complex.ofReal_injective (hPi (hrK x hx) (hrK y hy) h)
    rcases hc.strictMonoOn_of_injOn_Icc' (by norm_num) hinj with h | h
    · exact h
    · exfalso
      have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      have h7 : (P ((1 : ℝ) : ℂ)).re < (P ((-1 : ℝ) : ℂ)).re := h hm1 hp1 (by norm_num)
      have h8 := abs_le.1 (hreP _ (hrK _ hm1))
      have h9 := abs_le.1 (hreP _ (hrK _ hp1))
      linarith [h8.2, h9.1]
  · intro z hz
    obtain ⟨z', hz', he⟩ := hPmem z (halfDisk_subset_closedBall hz)
    refine ⟨z', hz', ?_, he⟩
    have hpos := hPup z hz
    rw [← he] at hpos
    rcases lt_trichotomy z'.im 0 with h | h | h
    · linarith [hgn z' hz' h]
    · linarith [hg0 z' hz' h]
    · exact h
  · intro x hx
    have hxK : (x : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
    obtain ⟨z', hz', he⟩ := hPmem x hxK
    have h0 : (g z').im = 0 := by rw [he]; exact ratPolyEval_real cs x
    have hz0 : z'.im = 0 := by
      rcases lt_trichotomy z'.im 0 with h | h | h
      · linarith [hgn z' hz' h]
      · exact h
      · linarith [hup z' hz' h]
    have hzr : ((z'.re : ℝ) : ℂ) = z' := Complex.ext (by simp) (by simp [hz0])
    refine ⟨z'.re, ?_, by rw [hzr]; exact he⟩
    rw [mem_ball_zero_iff, ← hzr, Complex.norm_real, Real.norm_eq_abs] at hz'
    exact hz'
  · -- the marked point is still covered
    have hbk : closedBall w₀ ρ ⊆ closedBall (0 : ℂ) 1 := hρsub.trans halfDisk_subset_closedBall
    have hsph : ∀ z ∈ sphere w₀ ρ, m / 2 * ρ ≤ ‖P z - P w₀‖ := by
      intro z hz
      have h := hPlow z (hbk (sphere_subset_closedBall hz)) w₀ hwK
      rwa [mem_sphere_iff_norm.1 hz] at h
    have hfreq : ∃ᶠ z in 𝓝 w₀, P z ≠ P w₀ := by
      have h : ∀ᶠ z in 𝓝[≠] w₀, P z ≠ P w₀ := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds w₀ hρ)] with z hz hz' h
        exact hz (hPi (hbk hz') hwK h)
      exact h.frequently.filter_mono nhdsWithin_le_nhds
    have hsub := hPd.diffContOnCl.ball_subset_image_closedBall hρ hsph hfreq
    have hmem : g w₀ ∈ ball (P w₀) (m / 2 * ρ / 2) := by
      rw [mem_ball, dist_comm, dist_eq_norm]
      have := hv w₀ hwK
      have h7 : 0 < m * ρ := mul_pos hm hρ
      linarith
    obtain ⟨z, hz, he⟩ := hsub hmem
    exact ⟨z, hρsub hz, he⟩

/-! ### 4. The countable cover of a pocket -/

theorem side_ray_infinite (s : Side) : s.ray.Infinite := by
  cases s
  · convert Set.Iio_infinite (0 : ℝ) using 1; ext x; simp [Side.ray, Side.sign]
  · convert Set.Ioi_infinite (0 : ℝ) using 1; ext x; simp [Side.ray, Side.sign]

/-- **Countable rational-polynomial cover.** Every interior point of a pocket along a free ray is
covered by a chart of the unit half disk given by a rational polynomial, which is injective on the
closed disk, maps the half disk into the pocket and the real interval into the free ray off a
finite set. -/
theorem exists_ratPoly_bank {sd : Side} {U : Curve} {q : Pocket}
    (hq_of : q.ofChord U) (hq_s : q.side = sd)
    {M_fin : Set ℝ} (hM_fin : M_fin.Finite) {z₀ : ℂ} (hz₀ : z₀ ∈ points q.dom) :
    ∃ cs : List ℚ, InjOn (ratPolyEval cs) (closedBall 0 1) ∧
      MapsTo (ratPolyEval cs) (halfDisk 1) (points q.dom) ∧
      StrictMonoOn (fun x : ℝ => (ratPolyEval cs (x : ℂ)).re) (Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, (ratPolyEval cs (x : ℂ)).re ∈ sd.ray \ M_fin) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, deriv (ratPolyEval cs) z ≠ 0) ∧
      z₀ ∈ ratPolyEval cs '' halfDisk 1 := by
  subst hq_s
  have hpf := N4_5J.pocket_facts hq_of
  have hmono := N5_3.pocket_atReal_strictMono hq_of
  obtain ⟨O, hO, hFd, hsub, -, hFeq⟩ := N5_2.pocket_reflection hq_of
  set F := schwarzReflect (localCoord q.chart) with hF
  have hclH : ∀ z : ℂ, 0 ≤ z.im → z ∈ closure H := fun z hz => by
    show z ∈ closure QuantumZipper.H
    rw [InteractingSLE.closure_H]; exact hz
  -- a real interval on the free ray off the preimage of the finite set
  obtain ⟨ζ₀, hζ₀H, hζ₀⟩ : z₀ ∈ localCoord q.chart '' QuantumZipper.H := by
    rw [hpf.2.2.2.1]; exact hz₀
  have hpre : (q.side.ray ∩ q.atReal ⁻¹' M_fin).Finite := by
    refine Finite.of_finite_image (hM_fin.subset ?_) (hmono.injOn.mono inter_subset_left)
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  obtain ⟨x₀, hx₀, hx₀'⟩ := ((side_ray_infinite q.side).diff hpre).nonempty
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball x₀ ε ⊆ q.side.ray \ (q.side.ray ∩ q.atReal ⁻¹' M_fin) :=
    Metric.isOpen_iff.1 ((N6_4.isOpen_ray q.side).sdiff hpre.isClosed) x₀ ⟨hx₀, hx₀'⟩
  -- the chart of the larger disk
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  obtain ⟨u, hu1, hui, hu⟩ := exists_slitMap (ζ := (ζ₀ - x₀) / ε) (by
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos hζ₀H hε)
  obtain ⟨r, hur, hr1⟩ := exists_between hu1
  have hr0 : 0 < r := (norm_nonneg u).trans_lt hur
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hR : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
  let φ : ℂ → ℂ := fun z => x₀ + ε * slitMap (r * z)
  have hrz : ∀ z ∈ ball (0 : ℂ) r⁻¹, ‖(r : ℂ) * z‖ < 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    calc r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hz hr0
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  have hφim : ∀ z : ℂ, (φ z).im = ε * (slitMap (r * z)).im := fun z => by
    simp only [φ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
  have hφup : ∀ z ∈ ball (0 : ℂ) r⁻¹, 0 < z.im → 0 < (φ z).im := by
    intro z hz hzi
    rw [hφim]
    refine mul_pos hε (slitMap_im_pos (hrz z hz) ?_)
    rw [Complex.im_ofReal_mul]; exact mul_pos hr0 hzi
  let ξ : ℝ → ℝ := fun y => x₀ + ε * (2 * (r * y) / (1 + (r * y) ^ 2))
  have hφr : ∀ y : ℝ, φ (y : ℂ) = ((ξ y : ℝ) : ℂ) := fun y => by
    simp only [φ, ξ]
    rw [← Complex.ofReal_mul, slitMap_ofReal]; push_cast; ring
  have hξ : ∀ y : ℝ, |y| < r⁻¹ → ξ y ∈ q.side.ray \ (q.side.ray ∩ q.atReal ⁻¹' M_fin) := by
    intro y hy
    refine hball ?_
    rw [mem_ball, Real.dist_eq]
    have h1 : |r * y| < 1 := by
      have := hrz (y : ℂ) (by rw [mem_ball_zero_iff, Complex.norm_real]; exact hy)
      rwa [← Complex.ofReal_mul, Complex.norm_real] at this
    have h2 : ξ y - x₀ = ε * (2 * (r * y) / (1 + (r * y) ^ 2)) := by simp only [ξ]; ring
    rw [h2, abs_mul, abs_of_pos hε]
    calc ε * |2 * (r * y) / (1 + (r * y) ^ 2)| < ε * 1 :=
          mul_lt_mul_of_pos_left (abs_slit_lt h1) hε
      _ = ε := mul_one ε
  have hφinj : InjOn φ (ball (0 : ℂ) r⁻¹) := by
    intro z hz w hw he
    have h1 : slitMap (r * z) = slitMap (r * w) :=
      mul_left_cancel₀ hε' (add_left_cancel he)
    exact mul_left_cancel₀ hr' (slitMap_injOn (mem_ball_zero_iff.2 (hrz z hz))
      (mem_ball_zero_iff.2 (hrz w hw)) h1)
  have hφd : ∀ z ∈ ball (0 : ℂ) r⁻¹, DifferentiableAt ℂ φ z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (r : ℂ) * z) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun z : ℂ => slitMap (r * z)) z :=
      DifferentiableAt.comp (g := slitMap) z (slitMap_differentiableAt (hrz z hz)) h1
    exact (differentiableAt_const _).add ((differentiableAt_const _).mul h2)
  have him0 : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz =>
    Complex.ext (by simp) (by simp [hz])
  have habs : ∀ z ∈ ball (0 : ℂ) r⁻¹, z.im = 0 → |z.re| < r⁻¹ := by
    intro z hz h0
    rw [mem_ball_zero_iff, him0 z h0, Complex.norm_real, Real.norm_eq_abs] at hz
    exact hz
  have hφO : ∀ z ∈ ball (0 : ℂ) r⁻¹, 0 ≤ z.im → φ z ∈ O ∧ φ z ∈ closure H := by
    intro z hz hzi
    rcases hzi.lt_or_eq with h | h
    · exact ⟨hsub (Or.inl (hφup z hz h)), hclH _ (hφup z hz h).le⟩
    · rw [him0 z h.symm, hφr]
      exact ⟨hsub (Or.inr ⟨_, (hξ _ (habs z hz h.symm)).1, rfl⟩), hclH _ (by simp)⟩
  let ψ : ℂ → ℂ := fun z => F (φ z)
  have hψd : ∀ z ∈ ball (0 : ℂ) r⁻¹, 0 ≤ z.im → DifferentiableAt ℂ ψ z := fun z hz hzi =>
    DifferentiableAt.comp (g := F) z
      (hFd.differentiableAt (hO.mem_nhds (hφO z hz hzi).1)) (hφd z hz)
  have hψf : ∀ z ∈ ball (0 : ℂ) r⁻¹, 0 ≤ z.im → ψ z = localCoord q.chart (φ z) :=
    fun z hz hzi => hFeq (hφO z hz hzi).2
  have hψr : ∀ y : ℝ, |y| < r⁻¹ → ψ (y : ℂ) = ((q.atReal (ξ y) : ℝ) : ℂ) := by
    intro y hy
    have hyb : (y : ℂ) ∈ ball (0 : ℂ) r⁻¹ := by
      rw [mem_ball_zero_iff, Complex.norm_real]; exact hy
    rw [hψf _ hyb (by simp), hφr]
    have h := (N4_5ZE.base_pt hq_of (hξ y hy).1).1
    show value (q.chart (realPt (ξ y))) = _
    rw [h]; rfl
  have hreal : ∀ z ∈ ball (0 : ℂ) r⁻¹, z.im = 0 → (ψ z).im = 0 := by
    intro z hz h0
    rw [him0 z h0, hψr _ (habs z hz h0), Complex.ofReal_im]
  have hcast : ball (((0 : ℝ) : ℂ)) r⁻¹ = ball (0 : ℂ) r⁻¹ := by rw [Complex.ofReal_zero]
  have hRBC : IsRealBoundaryConformal ψ 0 r⁻¹ := by
    unfold IsRealBoundaryConformal
    rw [hcast]
    refine ⟨fun z hz => (hψd z hz.2 (le_of_lt hz.1)).differentiableWithinAt,
      fun z hz => (hψd z hz.2 hz.1).continuousAt.continuousWithinAt, hreal, ?_, ?_⟩
    · intro z hz
      rw [hψf z hz.2 (le_of_lt hz.1)]
      exact hpf.2.1 (hφup z hz.2 hz.1)
    · intro z hz w hw he
      rw [hψf z hz.2 (le_of_lt hz.1), hψf w hw.2 (le_of_lt hw.1)] at he
      exact hφinj hz.2 hw.2 (hpf.2.2.1 (hφup z hz.2 hz.1) (hφup w hw.2 hw.1) he)
  set g := schwarzReflect ψ with hg
  have hgd : DifferentiableOn ℂ g (ball 0 r⁻¹) := by
    have h := hRBC.differentiableOn_schwarzReflect
    rwa [hcast] at h
  have hgi : InjOn g (ball 0 r⁻¹) := by
    have h := hRBC.injOn_schwarzReflect
    rwa [hcast] at h
  have hgψ : ∀ z : ℂ, 0 ≤ z.im → g z = ψ z := fun z hz => if_pos hz
  have hgs : ∀ z ∈ ball (0 : ℂ) r⁻¹, g (conj z) = conj (g z) := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h1 : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
      rw [hgψ _ h1, hg]
      unfold schwarzReflect
      rw [if_neg (not_le.2 h), Complex.conj_conj]
    · rw [Complex.conj_eq_iff_im.2 h, hgψ z h.ge]
      exact (Complex.conj_eq_iff_im.2 (hreal z hz h)).symm
    · have h1 : ¬ 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
      rw [hgψ z h.le, hg]
      unfold schwarzReflect
      rw [if_neg h1, Complex.conj_conj]
  have hgr : ∀ y : ℝ, |y| < r⁻¹ → g (y : ℂ) = ((q.atReal (ξ y) : ℝ) : ℂ) := fun y hy => by
    rw [hgψ _ (by simp), hψr y hy]
  have hgup : ∀ z ∈ ball (0 : ℂ) r⁻¹, 0 < z.im → g z ∈ points q.dom := by
    intro z hz hzi
    rw [hgψ z hzi.le, hψf z hz hzi.le, ← hpf.2.2.2.1]
    exact mem_image_of_mem _ (hφup z hz hzi)
  have hdomH : ∀ z ∈ points q.dom, 0 < z.im := fun z hz => (N4_5ZR.pocket_sub_offTr hq_of hz).1
  have hinc : (g ((-1 : ℝ) : ℂ)).re < (g ((1 : ℝ) : ℂ)).re := by
    have h1 : |(-1 : ℝ)| < r⁻¹ := by rw [abs_neg, abs_one]; exact hR
    have h2 : |(1 : ℝ)| < r⁻¹ := by rw [abs_one]; exact hR
    rw [hgr _ h1, hgr _ h2, Complex.ofReal_re, Complex.ofReal_re]
    refine hmono (hξ _ h1).1 (hξ _ h2).1 ?_
    have h3 : 0 < 2 * r / (1 + r ^ 2) := by positivity
    have e1 : ξ (-1) = x₀ - ε * (2 * r / (1 + r ^ 2)) := by simp only [ξ]; ring
    have e2 : ξ 1 = x₀ + ε * (2 * r / (1 + r ^ 2)) := by simp only [ξ]; ring
    rw [e1, e2]
    linarith [mul_pos hε h3]
  have hw₀ : u / r ∈ halfDisk 1 := by
    refine ⟨?_, ?_⟩
    · show 0 < (u / r).im
      rw [Complex.div_ofReal_im]; exact div_pos hui hr0
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        div_lt_one hr0]
      exact hur
  have hgw : g (u / r) = z₀ := by
    have hb : u / r ∈ ball (0 : ℂ) r⁻¹ := ball_subset_ball hR.le hw₀.2
    have hi0 : 0 < (u / r).im := hw₀.1
    rw [hgψ _ hi0.le, hψf _ hb hi0.le, ← hζ₀]
    congr 1
    simp only [φ]
    rw [mul_div_cancel₀ _ hr', hu, mul_div_cancel₀ _ hε']
    ring
  obtain ⟨cs, hPi, hPd, hPm, hPu, hPr, hPw⟩ := exists_ratPoly_disc hR hgd hgi hgs
    (fun z hz hzi => hdomH _ (hgup z hz hzi)) hinc hw₀
  refine ⟨cs, hPi, ?_, hPm, ?_, hPd, hgw ▸ hPw⟩
  · intro z hz
    obtain ⟨z', hz', hi', he⟩ := hPu z hz
    rw [← he]; exact hgup z' hz' hi'
  · intro x hx
    obtain ⟨y, hy, he⟩ := hPr x hx
    rw [← he, hgr y hy, Complex.ofReal_re]
    have h := hξ y hy
    exact ⟨(N4_5ZE.base_pt hq_of h.1).2, fun hm => h.2 ⟨h.1, hm⟩⟩

/-! ### 5. The argument of the derivative -/

/-- The continuous argument of the derivative of a real rational polynomial `P`, zero on the real
line: the imaginary part of `∫ t in 0..1, w * (P''(t w) / P'(t w))`. -/
def ratPolyArg (cs : List ℚ) (w : ℂ) : ℝ :=
  (∫ t in (0 : ℝ)..1, w * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * w) /
    deriv (ratPolyEval cs) ((t : ℂ) * w))).im

theorem ratPolyArg_real (cs : List ℚ) (x : ℝ) : ratPolyArg cs (x : ℂ) = 0 := by
  unfold ratPolyArg
  have hre : ∀ {z : ℂ}, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun {z} hz =>
    Complex.ext (by simp) (by simp [hz])
  have him : ∀ t : ℝ, ((x : ℂ) * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * (x : ℂ)) /
      deriv (ratPolyEval cs) ((t : ℂ) * (x : ℂ)))).im = 0 := fun t => by
    rw [← Complex.ofReal_mul, hre (ratPolyEval_deriv2_real cs (t * x)),
      hre (ratPolyEval_deriv_real cs (t * x)), ← Complex.ofReal_div, ← Complex.ofReal_mul,
      Complex.ofReal_im]
  have hfn : (fun t : ℝ => (x : ℂ) * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * (x : ℂ)) /
      deriv (ratPolyEval cs) ((t : ℂ) * (x : ℂ)))) =
      fun t : ℝ => ((((x : ℂ) * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * (x : ℂ)) /
        deriv (ratPolyEval cs) ((t : ℂ) * (x : ℂ)))).re : ℝ) : ℂ) :=
    funext fun t => hre (him t)
  rw [hfn, intervalIntegral.integral_ofReal, Complex.ofReal_im]

theorem mul_mem_closedBall {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) : (t : ℂ) * w ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_one₀ ht.2 (norm_nonneg _) hw

theorem ratPolyArg_continuousOn (cs : List ℚ)
    (hd_ne : ∀ w ∈ closedBall (0 : ℂ) 1, deriv (ratPolyEval cs) w ≠ 0) :
    ContinuousOn (ratPolyArg cs) (closedBall (0 : ℂ) 1) := by
  have hd1 : Differentiable ℂ (deriv (ratPolyEval cs)) :=
    differentiable_deriv (ratPolyEval_differentiable cs)
  have hd2 : Differentiable ℂ (deriv (deriv (ratPolyEval cs))) := differentiable_deriv hd1
  have hmul : Continuous fun p : ℂ × ℝ => (p.2 : ℂ) * p.1 := by fun_prop
  have hjoint : ContinuousOn (fun p : ℂ × ℝ => p.1 *
      (deriv (deriv (ratPolyEval cs)) ((p.2 : ℂ) * p.1) /
        deriv (ratPolyEval cs) ((p.2 : ℂ) * p.1))) (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_fst.mul ((hd2.continuous.comp hmul).continuousOn.div
      (hd1.continuous.comp hmul).continuousOn fun p hp => hd_ne _ (mul_mem_closedBall hp.2 hp.1))
  have hcont_int : ContinuousOn (fun w : ℂ => ∫ t in (0 : ℝ)..1,
      w * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * w) / deriv (ratPolyEval cs) ((t : ℂ) * w)))
      (closedBall (0 : ℂ) 1) := by
    intro w hw
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hcomp : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall 0 1).prod isCompact_Icc
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hcomp.uniformContinuousOn_of_continuous hjoint) (ε / 2) (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w hδ),
      self_mem_nhdsWithin] with u hu huK
    have hfi : ∀ v ∈ closedBall (0 : ℂ) 1, IntervalIntegrable
        (fun t : ℝ => v * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * v) /
          deriv (ratPolyEval cs) ((t : ℂ) * v))) volume 0 1 := by
      intro v hv
      have h : ContinuousOn (fun t : ℝ => v * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * v) /
          deriv (ratPolyEval cs) ((t : ℂ) * v))) (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        exact hjoint.comp (f := fun t : ℝ => ((v, t) : ℂ × ℝ))
          (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hv, ht⟩
      exact h.intervalIntegrable
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hfi u huK) (hfi w hw)]
    have hbd : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖u * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * u) / deriv (ratPolyEval cs) ((t : ℂ) * u)) -
          w * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * w) /
            deriv (ratPolyEval cs) ((t : ℂ) * w))‖ ≤ ε / 2 := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have hd_pair : dist ((u, t) : ℂ × ℝ) (w, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hu
      have h := huc (u, t) ⟨huK, ⟨ht.1.le, ht.2⟩⟩ (w, t) ⟨hw, ⟨ht.1.le, ht.2⟩⟩ hd_pair
      rw [dist_eq_norm] at h
      exact h.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_one, mul_one] at hle
    linarith
  exact Complex.continuous_im.comp_continuousOn hcont_int

theorem ratPolyArg_lift (cs : List ℚ)
    (hd_ne : ∀ w ∈ closedBall (0 : ℂ) 1, deriv (ratPolyEval cs) w ≠ 0)
    (hd0_pos : 0 < (deriv (ratPolyEval cs) 0).re) :
    Lift (points N6_4.stdCap.inside) (ratPolyEval cs) (ratPolyArg cs) := by
  have hsub_cb : points N6_4.stdCap.inside ⊆ closedBall (0 : ℂ) 1 := by
    rw [N6_4.points_stdCap]; exact halfDisk_subset_closedBall
  refine ⟨(ratPolyArg_continuousOn cs hd_ne).mono hsub_cb, fun w hw => ?_⟩
  have hw_cb : w ∈ closedBall (0 : ℂ) 1 := hsub_cb hw
  have hd1 : Differentiable ℂ (deriv (ratPolyEval cs)) :=
    differentiable_deriv (ratPolyEval_differentiable cs)
  have hd2 : Differentiable ℂ (deriv (deriv (ratPolyEval cs))) := differentiable_deriv hd1
  set P' := deriv (ratPolyEval cs) with hP'
  let I : ℝ → ℂ := fun t => w * (deriv P' ((t : ℂ) * w) / P' ((t : ℂ) * w))
  have hmul : Continuous fun t : ℝ => (t : ℂ) * w := by fun_prop
  have hopen : IsOpen {t : ℝ | P' ((t : ℂ) * w) ≠ 0} :=
    isOpen_ne_fun (hd1.continuous.comp hmul) continuous_const
  have hI : ContinuousOn I {t : ℝ | P' ((t : ℂ) * w) ≠ 0} :=
    continuousOn_const.mul ((hd2.continuous.comp hmul).continuousOn.div
      (hd1.continuous.comp hmul).continuousOn fun t ht => ht)
  have hIcc : Icc (0 : ℝ) 1 ⊆ {t : ℝ | P' ((t : ℂ) * w) ≠ 0} := fun t ht =>
    hd_ne _ (mul_mem_closedBall ht hw_cb)
  let E : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, I t
  let G : ℝ → ℂ := fun s => Complex.exp (-E s) * P' ((s : ℂ) * w)
  have hG : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt G 0 s := by
    intro s hs
    have hsm : s ∈ {t : ℝ | P' ((t : ℂ) * w) ≠ 0} := hIcc hs
    have hint : IntervalIntegrable I volume 0 s := by
      refine (hI.mono ?_).intervalIntegrable
      rw [uIcc_of_le hs.1]
      exact (Icc_subset_Icc_right hs.2).trans hIcc
    have hE : HasDerivAt E (I s) s :=
      intervalIntegral.integral_hasDerivAt_right hint
        (hI.stronglyMeasurableAtFilter hopen s hsm) (hI.continuousAt (hopen.mem_nhds hsm))
    have h1 : HasDerivAt (fun r : ℝ => Complex.exp (-E r)) (Complex.exp (-E s) * -I s) s :=
      hE.neg.cexp
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
    have h2 : HasDerivAt (fun r : ℝ => P' ((r : ℂ) * w)) (deriv P' ((s : ℂ) * w) * w) s :=
      HasDerivAt.comp (h₂ := P') (h := fun r : ℝ => (r : ℂ) * w) s
        (hd1 ((s : ℂ) * w)).hasDerivAt hlin
    have h3 := h1.mul h2
    have hsm' : P' ((s : ℂ) * w) ≠ 0 := hsm
    have h0 : Complex.exp (-E s) * -I s * P' ((s : ℂ) * w) +
        Complex.exp (-E s) * (deriv P' ((s : ℂ) * w) * w) = 0 := by
      have h4 : I s * P' ((s : ℂ) * w) = w * deriv P' ((s : ℂ) * w) := by
        show w * (deriv P' ((s : ℂ) * w) / P' ((s : ℂ) * w)) * P' ((s : ℂ) * w) = _
        rw [mul_assoc, div_mul_cancel₀ _ hsm']
      linear_combination (-Complex.exp (-E s)) * h4
    rw [h0] at h3
    exact h3
  have hG01 : G 1 = G 0 := by
    have h := constant_of_has_deriv_right_zero (f := G) (a := 0) (b := 1)
      (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hG s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    exact h 1 ⟨zero_le_one, le_rfl⟩
  have hP0 : P' 0 = ((P' 0).re : ℂ) := by
    have h := ratPolyEval_deriv_real cs 0
    rw [Complex.ofReal_zero] at h
    exact Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact h)
  have hG0 : G 0 = ((P' 0).re : ℂ) := by
    show Complex.exp (-∫ t in (0 : ℝ)..0, I t) * P' (((0 : ℝ) : ℂ) * w) = _
    rw [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul, Complex.ofReal_zero,
      zero_mul, ← hP0]
  have hG1 : G 1 = Complex.exp (-E 1) * P' w := by
    show Complex.exp (-E 1) * P' (((1 : ℝ) : ℂ) * w) = _
    rw [Complex.ofReal_one, one_mul]
  have hPw : P' w = ((P' 0).re : ℂ) * Complex.exp (E 1) := by
    have h : Complex.exp (-E 1) * P' w = ((P' 0).re : ℂ) := by rw [← hG1, hG01, hG0]
    rw [← h, mul_comm, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have harg : ratPolyArg cs w = (E 1).im := rfl
  show ArgOf (ratPolyArg cs w) (P' w)
  rw [harg, hPw]
  simpa only [zero_add] using
    N4_5X.argOf_mul (N4_5X.argOf_pos hd0_pos) (N4_5X.argOf_exp (E 1))

end IGBlueprint.Lib.N7_4
