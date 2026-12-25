import MoT.S03A1BB
import MoT.S03A1BG

/-!
# A1b, part K: two normalized densities at the same scale are close in mean

`nd lam σ φ h s t`: the density `e^{-(lam²/2)((1+σ) s - E(φ))} e^{lam (h, φ_{s,t})}`, `E(φ)` the energy of the profile `φ`; for `σ = 0`,
`lam = γ` this is the density of the area, for `σ = 1`, `lam = γ/2` that of the length. `star`: for two profiles `a`, `b` the integrals of a
bounded function differ in mean by at most `C e^{-r s}`; `r` depends on `lam`, `σ` and the dimension only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

def Es (σ : ℝ) (φ : ℂ → ℝ) : ℝ := Lam φ φ 0 + σ * Lam φ (fun z => φ (star z)) 0

def nd {X : Type} (lam σ : ℝ) {U : Window} (ι : X → ℂ) (K : Set X) (φ : ℂ → ℝ) (h : Fld U) (s : ℝ) (t : X) : ℝ :=
  Real.exp (-(lam ^ 2 / 2) * ((1 + σ) * s - Es σ φ)) * Real.exp (lam * h (tst U ι K φ s t))

section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Window} {g : ℂ → ℂ → ℝ} {σ Λ s₀ B s lam : ℝ}
  {ι : X → ℂ} {K : Set X} {φ ψ a b χ : ℂ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U}

theorem nd_pos (h : Fld U) (s : ℝ) (t : X) : 0 < nd lam σ ι K φ h s t := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem nd_meas (hφ : Adm U ι K s₀ φ) (hι : Continuous ι) (hK : MeasurableSet K) (hs : s₀ ≤ s) (hm : Measurable h) :
    Measurable fun p : Ω × X => nd lam σ ι K φ (h p.1) s p.2 :=
  measurable_const.mul ((((hφ.meas hι hK hs).comp ((hm.comp measurable_fst).prodMk measurable_snd)).const_mul lam).exp)

/-- The limit of the ratio of `nd` and of the Gaussian exponential. -/
def rh (lam : ℝ) (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (t : X) : ℝ := Real.exp (lam ^ 2 / 2 * Rb g ι t t)

/-- The ratio. -/
def ra (lam σ : ℝ) (U : Window) (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (K : Set X) (φ : ℂ → ℝ) (s : ℝ) (t : X) : ℝ :=
  Real.exp (lam ^ 2 / 2 * (S03F1.pair (lk σ (sy U g)) (tst U ι K φ s t) (tst U ι K φ s t) - ((1 + σ) * s - Es σ φ)))

theorem nd_eq (hg : Cts U g) (H : IsGauss U (lk σ g) P h) (t : X) (ω : Ω) :
    nd lam σ ι K φ (h ω) s t = ra lam σ U g ι K φ s t * wick (Yp lam h) P (tst U ι K φ s t) ω := by
  unfold nd ra wick
  rw [covK_Yp hg H, ← Real.exp_add, ← Real.exp_add]
  unfold Yp; congr 1; ring

def cD (lam Λ : ℝ) : ℝ := Real.exp (lam ^ 2 / 2 * Λ) * (10 * lam ^ 2 * Λ * Real.exp (10 * lam ^ 2 * Λ))
def cN (lam Λ : ℝ) : ℝ := Real.exp (lam ^ 2 / 2 * (21 * Λ))

theorem cD_nonneg (hΛ : 0 ≤ Λ) : 0 ≤ cD lam Λ := by unfold cD; positivity

theorem exp_sub_le {x y M : ℝ} (h : |x - y| ≤ M) : |Real.exp x - Real.exp y| ≤ Real.exp y * (M * Real.exp M) := by
  have e : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  have hM : 0 ≤ M := (abs_nonneg _).trans h
  rw [e, abs_mul, abs_of_pos (Real.exp_pos y)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos y).le
  have h1 : Real.exp M - 1 ≤ M * Real.exp M := by
    have h2 := Real.add_one_le_exp (-M)
    have h3 : Real.exp (-M) * Real.exp M = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos M]
  have h4 := Real.exp_le_exp.2 (abs_le.1 h).2
  have h5 := Real.add_one_le_exp (x - y)
  have h6 := (abs_le.1 h).1
  have h7 : M ≤ M * Real.exp M := le_mul_of_one_le_right hM (Real.one_le_exp hM)
  rw [abs_le]; constructor <;> linarith

theorem Geo.self (G : Geo σ U g ι K Λ s₀) (hφ : Adm U ι K s₀ φ) (pφ : Dns φ) {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) :
    |S03F1.pair (lk σ (sy U g)) (tst U ι K φ s t) (tst U ι K φ s t) - ((1 + σ) * s - Es σ φ) - Rb g ι t t| ≤ 20 * Λ * Real.exp (-s) := by
  have h1 := G.pair hφ hφ pφ pφ ht ht hs
  rw [sub_self, smul_zero] at h1
  refine le_of_eq_of_le (congrArg _ ?_) h1
  unfold Es; ring

theorem Geo.close (G : Geo σ U g ι K Λ s₀) (hφ : Adm U ι K s₀ φ) (pφ : Dns φ) {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) :
    |ra lam σ U g ι K φ s t - rh lam g ι t| ≤ cD lam Λ * Real.exp (-s) := by
  have h1 := G.self hφ pφ ht hs
  have he0 := Real.exp_pos (-s)
  have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [G.s1])
  have hΛ := G.Λ0
  have hl := sq_nonneg lam
  have h2 := exp_sub_le (x := lam ^ 2 / 2 * (S03F1.pair (lk σ (sy U g)) (tst U ι K φ s t) (tst U ι K φ s t) - ((1 + σ) * s - Es σ φ)))
    (y := lam ^ 2 / 2 * Rb g ι t t) (M := 10 * lam ^ 2 * Λ * Real.exp (-s)) (by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ lam ^ 2 / 2 by positivity)
      linarith)
  refine h2.trans ?_
  have h3 : Real.exp (lam ^ 2 / 2 * Rb g ι t t) ≤ Real.exp (lam ^ 2 / 2 * Λ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 (G.Rle t ht t ht)).2 (by positivity))
  have h4 : Real.exp (10 * lam ^ 2 * Λ * Real.exp (-s)) ≤ Real.exp (10 * lam ^ 2 * Λ) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) he)
  calc _ ≤ Real.exp (lam ^ 2 / 2 * Λ) * (10 * lam ^ 2 * Λ * Real.exp (-s) * Real.exp (10 * lam ^ 2 * Λ)) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity) (Real.exp_pos _).le
    _ = _ := by unfold cD; ring

theorem Geo.ra_le (G : Geo σ U g ι K Λ s₀) (hφ : Adm U ι K s₀ φ) (pφ : Dns φ) {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) :
    ra lam σ U g ι K φ s t ≤ cN lam Λ := by
  have h1 := (abs_le.1 (G.self hφ pφ ht hs)).2
  have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [G.s1])
  have h4 : 20 * Λ * Real.exp (-s) ≤ 20 * Λ := mul_le_of_le_one_right (by linarith [G.Λ0]) he
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (G.Rle t ht t ht)).2]) (by positivity))

theorem lint_wick (hg : Cts U g) (H : IsGauss U (lk σ g) P h) (hm : Measurable h) (φ : Test U) :
    ∫⁻ ω, ‖wick (Yp lam h) P φ ω‖ₑ ∂P = 1 := by
  have h1 := integral_wick (gauss_Yp (lam := lam) hg H) (meas_Yp hm) (cent_Yp hg H) φ
  have h2 : ∀ ω, ‖wick (Yp lam h) P φ ω‖ₑ = ENNReal.ofReal (wick (Yp lam h) P φ ω) := fun ω => by
    rw [← ofReal_norm, Real.norm_of_nonneg (wick_pos _ _).le]
  simp only [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal h1.1 (ae_of_all _ fun ω => (wick_pos _ _).le), h1.2, ENNReal.ofReal_one]

/-- The mean of the density is bounded. -/
theorem Geo.mean (G : Geo σ U g ι K Λ s₀) (H : IsGauss U (lk σ g) P h) (hm : Measurable h) (hφ : Adm U ι K s₀ φ) (pφ : Dns φ)
    {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) : ∫⁻ ω, ‖nd lam σ ι K φ (h ω) s t‖ₑ ∂P ≤ ENNReal.ofReal (cN lam Λ) := by
  simp only [nd_eq G.cts H, enorm_mul]
  have hw : Measurable fun ω => ‖wick (Yp lam h) P (tst U ι K φ s t) ω‖ₑ := by
    unfold wick; exact (((meas_Yp hm _).sub_const _).exp).enorm
  rw [lintegral_const_mul _ hw, lint_wick G.cts H hm, mul_one, ← ofReal_norm,
    Real.norm_of_nonneg (show 0 ≤ ra lam σ U g ι K φ s t from (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (G.ra_le hφ pφ ht hs)

end

end MoT.S03A1B
