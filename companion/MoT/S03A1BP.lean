import MoT.S03A1BK

/-!
# A1b, part P: change of the scale, and the densities of a field

`sh τ φ`: the profile `φ` at scale `e^{-τ}`; `φ` at scale `e^{-(s+τ)}` is `sh τ φ` at scale `e^{-s}` (`nd_shift`). So `star_one` also
compares two scales, and the densities `nd` of a field have the property `Dn` (`dn_exists`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

def sh (τ : ℝ) (φ : ℂ → ℝ) : ℂ → ℝ := atScale φ 0 τ

variable {φ ψ : ℂ → ℝ} {τ : ℝ}

theorem sh_apply (τ : ℝ) (φ : ℂ → ℝ) (w : ℂ) : sh τ φ w = Real.exp τ ^ 2 * φ (Real.exp τ • w) := by
  unfold sh; rw [atScale_eq]; simp only [sub_zero]

theorem atScale_sh (φ : ℂ → ℝ) (x : ℂ) (s τ : ℝ) : atScale φ x (s + τ) = atScale (sh τ φ) x s := by
  funext w
  rw [atScale_eq, atScale_eq]
  simp only [sh_apply, smul_smul]
  rw [← Real.exp_add, add_comm τ s, Real.exp_add]; ring

theorem sh_star (τ : ℝ) (φ : ℂ → ℝ) : (fun z => sh τ φ (star z)) = sh τ fun z => φ (star z) := by
  funext w; simp only [sh_apply]; congr 2; rw [star_smul, star_trivial (Real.exp τ)]

theorem sh_ne (hτ : 0 ≤ τ) {R : ℝ} (hR : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R) (z : ℂ) (hz : sh τ φ z ≠ 0) : ‖z‖ ≤ R := by
  rw [sh_apply] at hz
  have h1 := hR _ (right_ne_zero_of_mul hz)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hτ)).trans h1

theorem int_sh (φ : ℂ → ℝ) (τ : ℝ) (F : ℂ → ℝ) : ∫ w, F w * sh τ φ w = ∫ z, φ z * F (Real.exp (-τ) • z) := by
  have := integral_atScale φ 0 τ F
  simp only [zero_add] at this
  exact this

theorem Dns.sh (h : Dns φ) (hτ : 0 ≤ τ) : Dns (sh τ φ) := by
  refine ⟨?_, fun z => ?_, ?_, sh_ne hτ h.supp⟩
  · have : S03A1B.sh τ φ = fun w => Real.exp τ ^ 2 * φ (Real.exp τ • w) := funext (sh_apply τ φ)
    rw [this]; exact continuous_const.mul (h.cont.comp (continuous_const_smul _))
  · rw [sh_apply]; exact mul_nonneg (by positivity) (h.nonneg _)
  · have := int_sh φ τ fun _ => 1
    simp only [one_mul, mul_one] at this
    rw [this, h.mass]

theorem lp_sh (hψ : Dns ψ) (z : ℂ) : lp (sh τ ψ) (Real.exp (-τ) • z) = -τ + lp ψ z := by
  unfold lp
  rw [int_sh]
  have := lp_scale hψ 0 0 z τ
  simp only [zero_add, sub_self, smul_zero] at this
  exact this

theorem lam_sh (hφ : Dns φ) (hψ : Dns ψ) : Lam (sh τ φ) (sh τ ψ) 0 = Lam φ ψ 0 - τ := by
  have i1 := hφ.int_lam hψ 0
  unfold Lam
  simp only [zero_add] at i1 ⊢
  have e : ∫ z, sh τ φ z * lp (sh τ ψ) z = ∫ z, lp (sh τ ψ) z * sh τ φ z := integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [e, int_sh]
  simp only [lp_sh hψ, mul_add]
  rw [integral_add (hφ.int.mul_const _) i1, integral_mul_const, hφ.mass]; ring

theorem es_sh (σ : ℝ) (hφ : Dns φ) : Es σ (sh τ φ) = Es σ φ - (1 + σ) * τ := by
  unfold Es
  rw [sh_star, lam_sh hφ hφ, lam_sh hφ hφ.star]; ring

/-- The potentials of `sh τ φ`, `0 ≤ τ ≤ 1`, have a common bound. -/
theorem Dns.sh_prof (h : Dns φ) : ∃ B, 0 ≤ B ∧ ∀ τ, 0 ≤ τ → τ ≤ 1 → Prof B (S03A1B.sh τ φ) := by
  obtain ⟨M, hM, hb⟩ := h.log_aux
  refine ⟨1 + (300 + M), by positivity, fun τ h0 h1 => ⟨h.sh h0, fun x hx => ?_⟩⟩
  rw [int_sh]
  set y := Real.exp τ • x with hy
  have hy' : ‖y‖ ≤ 300 := by
    have h3 : Real.exp τ ≤ 3 := (Real.exp_le_exp.2 h1).trans (Real.exp_one_lt_three.le)
    rw [hy, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp τ * ‖x‖ ≤ 3 * 100 := mul_le_mul h3 hx (norm_nonneg _) (by norm_num)
      _ = 300 := by norm_num
  have h0' : ∀ᵐ z : ℂ, z ≠ y := measure_eq_zero_iff_ae_notMem.1 (measure_singleton y)
  have hle : ∀ᵐ z : ℂ, φ z * |Real.log ‖x - Real.exp (-τ) • z‖| ≤ φ z * 1 + |Real.log ‖y - z‖| * φ z := by
    filter_upwards [h0'] with z hz
    have e : x - Real.exp (-τ) • z = Real.exp (-τ) • (y - z) := by
      rw [hy, smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hz.symm)), Real.log_exp]
    have h4 : |(-τ) + Real.log ‖y - z‖| ≤ 1 + |Real.log ‖y - z‖| :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_neg, abs_of_nonneg h0]; exact h1) le_rfl)
    have := mul_le_mul_of_nonneg_left h4 (h.nonneg z); linarith
  have i1 := (h.int.mul_const 1).add (hb y).1
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (h.nonneg z) (abs_nonneg _)) i1 hle).trans ?_
  have e2 := integral_add (h.int.mul_const 1) (hb y).1
  simp only [Pi.add_apply] at e2 ⊢
  rw [e2, integral_mul_const, h.mass, one_mul]
  exact add_le_add le_rfl ((hb y).2.trans (by linarith))

theorem Prof.mono {B B' : ℝ} (h : Prof B φ) (hB : B ≤ B') : Prof B' φ := ⟨h.toDns, fun x hx => (h.pot x hx).trans hB⟩

section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Window} {g : ℂ → ℂ → ℝ} {σ Λ s₀ B s lam : ℝ}
  {ι : X → ℂ} {K : Set X}

theorem Adm.sh (h : Adm U ι K s₀ φ) (hτ : 0 ≤ τ) : Adm U ι K s₀ (S03A1B.sh τ φ) := by
  refine ⟨?_, ?_, fun t ht s hs z hz => ?_⟩
  · unfold S03A1B.sh; rw [atScale_eq]
    exact contDiff_const.mul (h.smooth.comp ((contDiff_id.sub contDiff_const).const_smul (Real.exp τ)))
  · refine HasCompactSupport.intro (K := (fun z : ℂ => Real.exp (-τ) • z) '' tsupport φ)
      (h.comp.isCompact.image (by fun_prop)) fun w hw => ?_
    rw [sh_apply]
    have : φ (Real.exp τ • w) = 0 := image_eq_zero_of_notMem_tsupport fun h => hw ⟨_, h, by
      simp only [smul_smul]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]⟩
    rw [this, mul_zero]
  · have h1 := tsupport_atScale φ 0 τ hz
    rw [sub_zero] at h1
    have h2 := h.fits t ht (s + τ) (by linarith) _ h1
    rwa [smul_smul, ← Real.exp_add, neg_add, neg_add_cancel_right] at h2

theorem tst_sh (φ : ℂ → ℝ) (s τ : ℝ) : tst U ι K φ (s + τ) = tst U ι K (sh τ φ) s := by
  funext t; unfold tst; rw [atScale_sh]

theorem nd_shift (hφ : Dns φ) (h : Fld U) (s τ : ℝ) (t : X) :
    nd lam σ ι K φ h (s + τ) t = nd lam σ ι K (sh τ φ) h s t := by
  unfold nd
  rw [tst_sh, es_sh σ hφ]; congr 2; ring

open Classical in
/-- The density, cut to `t ∈ K`, `s ≥ s₀`. -/
def nc (lam σ : ℝ) (ι : X → ℂ) (K : Set X) (s₀ : ℝ) (φ : ℂ → ℝ) (h : Fld U) (s : ℝ) (t : X) : ℝ :=
  if t ∈ K ∧ s₀ ≤ s then nd lam σ ι K φ h s t else 0

theorem nc_eq {φ : ℂ → ℝ} {h : Fld U} {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) : nc lam σ ι K s₀ φ h s t = nd lam σ ι K φ h s t := by
  unfold nc; exact ite_eq_left ⟨ht, hs⟩

theorem nc_meas (hφ : Adm U ι K s₀ φ) (hι : Continuous ι) (hK : MeasurableSet K) :
    Measurable fun p : (Fld U × ℝ) × X => nc lam σ ι K s₀ φ p.1.1 p.1.2 p.2 := by
  classical
  have hE : MeasurableSet {p : ℝ × X | p.2 ∈ K ∧ s₀ ≤ p.1} :=
    (measurable_snd hK).inter (measurableSet_le measurable_const measurable_fst)
  have h1 := Lib.N76_1CircleKernel.measurable_guarded_pairing (U := U) hE (f := fun p : ℝ × X => atScale φ (ι p.2) p.1)
    (fun z => by
      have : Continuous fun p : ℝ × X => atScale φ (ι p.2) p.1 z := by
        unfold atScale
        exact ((Real.continuous_exp.comp continuous_fst).pow 2).mul (hφ.smooth.continuous.comp
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul (continuous_const.sub (hι.comp continuous_snd))))
      exact this.measurable)
    (fun p hp => hφ.good hp.1 hp.2)
  have h2 : Measurable fun p : (Fld U × ℝ) × X => (if (p.1.2, p.2) ∈ {p : ℝ × X | p.2 ∈ K ∧ s₀ ≤ p.1} then
      p.1.1 (asTest U (atScale φ (ι p.2) p.1.2)) else 0) := by
    have h1' := h1.comp (g := fun p : Fld U × (ℝ × X) => _) (f := fun p : (Fld U × ℝ) × X => (p.1.1, (p.1.2, p.2)))
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    convert h1' using 2 with p
    by_cases hp : (p.1.2, p.2) ∈ {p : ℝ × X | p.2 ∈ K ∧ s₀ ≤ p.1}
    · rw [ite_eq_left hp]; exact (ite_eq_left hp).symm
    · rw [ite_eq_right hp]; exact (ite_eq_right hp).symm
  have h3 : Measurable fun p : (Fld U × ℝ) × X => Real.exp (-(lam ^ 2 / 2) * ((1 + σ) * p.1.2 - Es σ φ)) *
      Real.exp (lam * (if (p.1.2, p.2) ∈ {p : ℝ × X | p.2 ∈ K ∧ s₀ ≤ p.1} then p.1.1 (asTest U (atScale φ (ι p.2) p.1.2)) else 0)) :=
    (((((measurable_snd.comp measurable_fst).const_mul _).sub_const _).const_mul _).exp).mul ((h2.const_mul lam).exp)
  have hE' : MeasurableSet {p : (Fld U × ℝ) × X | p.2 ∈ K ∧ s₀ ≤ p.1.2} :=
    (measurable_snd hK).inter (measurableSet_le measurable_const (measurable_snd.comp measurable_fst))
  have e : (fun p : (Fld U × ℝ) × X => nc lam σ ι K s₀ φ p.1.1 p.1.2 p.2) = fun p => if p ∈ {p : (Fld U × ℝ) × X | p.2 ∈ K ∧ s₀ ≤ p.1.2} then
      Real.exp (-(lam ^ 2 / 2) * ((1 + σ) * p.1.2 - Es σ φ)) *
        Real.exp (lam * (if (p.1.2, p.2) ∈ {p : ℝ × X | p.2 ∈ K ∧ s₀ ≤ p.1} then p.1.1 (asTest U (atScale φ (ι p.2) p.1.2)) else 0)) else 0 := by
    funext p
    by_cases hp : p.2 ∈ K ∧ s₀ ≤ p.1.2
    · rw [nc_eq hp.1 hp.2, ite_eq_left (show p ∈ {p : (Fld U × ℝ) × X | p.2 ∈ K ∧ s₀ ≤ p.1.2} from hp),
        ite_eq_left (show (p.1.2, p.2) ∈ {p : ℝ × X | p.2 ∈ K ∧ s₀ ≤ p.1} from hp)]
      unfold nd tst; rw [ite_eq_left hp.1]
    · rw [ite_eq_right (show p ∉ {p : (Fld U × ℝ) × X | p.2 ∈ K ∧ s₀ ≤ p.1.2} from hp)]
      unfold nc; exact ite_eq_right hp
  rw [e]; exact Measurable.ite hE' h3 measurable_const

end

end MoT.S03A1B
