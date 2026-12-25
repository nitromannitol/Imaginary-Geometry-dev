import IGBlueprint.Lib.N76_1VagueLocal
import MoT.S03A1BM

/-!
# A1b, part N: random densities with a mean rate

`Dn P ν K s₀ N C r D`: nonnegative densities `D ω s` on a set `K`, with means at most `N`, whose integrals against bounded functions
have the Cauchy property in mean with the rate `e^{-r s}`. Then the averages over the scale converge almost surely (`Dn.lim`), and the
end bands vanish (`Dn.bands`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]

structure Dn (P : Measure Ω) (ν : Measure X) (K : Set X) (s₀ N C r : ℝ) (D : Ω → ℝ → X → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  mK : MeasurableSet K
  fK : ν K < ⊤
  s0 : 0 ≤ s₀
  C0 : 0 ≤ C
  r0 : 0 < r
  meas : Measurable fun p : (Ω × ℝ) × X => D p.1.1 p.1.2 p.2
  nonneg : ∀ ω s t, 0 ≤ D ω s t
  mean : ∀ s ≥ s₀, ∀ t ∈ K, ∫⁻ ω, ENNReal.ofReal (D ω s t) ∂P ≤ ENNReal.ofReal N
  cau : ∀ s ≥ s₀, ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ f : X → ℝ, Measurable f → (∀ t, |f t| ≤ 1) →
    ∫⁻ ω, ‖∫ t in K, f t * (D ω (s + τ) t - D ω s t) ∂ν‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s)))

variable {P : Measure Ω} {ν : Measure X} [SFinite ν] {K : Set X} {s₀ N C r : ℝ} {D : Ω → ℝ → X → ℝ}

theorem Dn.ms (H : Dn P ν K s₀ N C r D) (s : ℝ) : Measurable fun p : Ω × X => D p.1 s p.2 :=
  H.meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

/-- The mean of the mass. -/
theorem Dn.mass (H : Dn P ν K s₀ N C r D) {s : ℝ} (hs : s₀ ≤ s) :
    ∫⁻ ω, ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν ∂P ≤ ENNReal.ofReal N * ν K := by
  have := H.prob
  have hm : Measurable fun p : Ω × X => ENNReal.ofReal (D p.1 s p.2) := (H.ms s).ennreal_ofReal
  rw [lintegral_lintegral_swap (f := fun ω t => ENNReal.ofReal (D ω s t)) hm.aemeasurable]
  exact (setLIntegral_mono' H.mK fun t ht => H.mean s hs t ht).trans (le_of_eq (setLIntegral_const _ _))

/-- The whole mass over a bounded set of scales is finite. -/
theorem Dn.ae_fin (H : Dn P ν K s₀ N C r D) : ∀ᵐ ω ∂P, ∀ n : ℕ, s₀ ≤ n →
    ∫⁻ s in Ioc (n : ℝ) (2 * n), ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν < ⊤ := by
  have := H.prob
  rw [ae_all_iff]; intro n
  by_cases hn : s₀ ≤ n
  swap
  · exact ae_of_all _ fun ω h => absurd h hn
  have hm : Measurable fun p : (Ω × ℝ) × X => ENNReal.ofReal (D p.1.1 p.1.2 p.2) := H.meas.ennreal_ofReal
  have hm' : Measurable fun p : Ω × ℝ => ∫⁻ t in K, ENNReal.ofReal (D p.1 p.2 t) ∂ν := hm.lintegral_prod_right'
  have h1 : ∫⁻ ω, (∫⁻ s in Ioc (n : ℝ) (2 * n), ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν) ∂P < ⊤ := by
    rw [lintegral_lintegral_swap (f := fun ω s => ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν) hm'.aemeasurable]
    refine (setLIntegral_mono measurable_const (g := fun _ => ENNReal.ofReal N * ν K) fun s hs => H.mass (hn.trans hs.1.le)).trans_lt ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top H.fK) ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hm'.lintegral_prod_right' h1.ne] with ω hω _ using hω

theorem Dn.fint (H : Dn P ν K s₀ N C r D) {f : X → ℝ} (hf : Measurable f) (hf1 : ∀ t, |f t| ≤ 1) {ω : Ω} {n : ℕ}
    (hω : ∫⁻ s in Ioc (n : ℝ) (2 * n), ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν < ⊤) :
    Integrable (fun p : ℝ × X => f p.2 * D ω p.1 p.2) ((volume.restrict (Ioc (n : ℝ) (2 * n))).prod (ν.restrict K)) := by
  have hm : Measurable fun p : ℝ × X => D ω p.1 p.2 := H.meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hm2 : Measurable fun p : ℝ × X => f p.2 * D ω p.1 p.2 := (hf.comp measurable_snd).mul hm
  refine ⟨hm2.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod _ hm2.enorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun s => lintegral_mono fun t => ?_) hω
  rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg (H.nonneg _ _ _), Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (H.nonneg _ _ _) (hf1 t))

/-- **Limits of the averaged rule for one function.** -/
theorem Dn.lim (H : Dn P ν K s₀ N C r D) {f : X → ℝ} (hf : Measurable f) (hf1 : ∀ t, |f t| ≤ 1) :
    ∃ V : Ω → ℝ, Measurable V ∧
      (∀ s ≥ s₀, ∫⁻ ω, ‖(∫ t in K, f t * D ω s t ∂ν) - V ω‖ₑ ∂P ≤ ENNReal.ofReal (cR C r * Real.exp (-(r * s)))) ∧
      ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ t in K, f t * (((2 ^ j : ℕ) : ℝ)⁻¹ *
        ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), D ω s t) ∂ν) atTop (𝓝 (V ω)) := by
  have := H.prob
  set Z : ℝ × Ω → ℝ := fun p => ∫ t in K, f t * D p.2 p.1 t ∂ν with hZd
  have hm : Measurable fun p : (ℝ × Ω) × X => f p.2 * D p.1.2 p.1.1 p.2 :=
    (hf.comp measurable_snd).mul (H.meas.comp ((measurable_swap.comp measurable_fst).prodMk measurable_snd))
  have hZ : Measurable Z := (hm.stronglyMeasurable.integral_prod_right' (ν := ν.restrict K)).measurable
  have hZe : ∀ s ω, ‖Z (s, ω)‖ₑ ≤ ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν := fun s ω => by
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
    rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg (H.nonneg _ _ _), Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (H.nonneg _ _ _) (hf1 t))
  have hae : ∀ s ≥ s₀, ∀ᵐ ω ∂P, Integrable (fun t => f t * D ω s t) (ν.restrict K) := fun s hs => by
    have hm1 : Measurable fun p : Ω × X => ENNReal.ofReal (D p.1 s p.2) := (H.ms s).ennreal_ofReal
    have h1 := (H.mass hs).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top H.fK)
    filter_upwards [ae_lt_top hm1.lintegral_prod_right' h1.ne] with ω hω
    refine ⟨(hf.mul ((H.ms s).comp measurable_prodMk_left)).aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun t => ?_) hω⟩
    rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg (H.nonneg _ _ _), Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (H.nonneg _ _ _) (hf1 t))
  obtain ⟨V, hV, h2⟩ := rate_lim (P := P) (s₀ := s₀) hZ H.C0 H.r0 fun s hs τ h0 h1 => by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (H.cau s hs τ h0 h1 f hf hf1)
    filter_upwards [hae s hs, hae (s + τ) (by linarith)] with ω i1 i2
    show ‖(∫ t in K, f t * D ω (s + τ) t ∂ν) - ∫ t in K, f t * D ω s t ∂ν‖ₑ = _
    rw [← integral_sub i2 i1]; congr 2; funext t; ring
  refine ⟨V, hV, h2, ?_⟩
  have h3 := avg_lim (P := P) (s₀ := s₀) (N := N * (ν K).toReal) hZ (cR_nonneg H.C0 H.r0) H.r0 hV (fun s hs => by
    refine (lintegral_mono fun ω => hZe s ω).trans ((H.mass hs).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal H.fK.ne]) h2
  filter_upwards [h3, H.ae_fin] with ω h4 h5
  refine h4.congr' ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge s₀
  filter_upwards [eventually_ge_atTop N₀] with j hj
  have hj1 : s₀ ≤ ((2 ^ j : ℕ) : ℝ) := hN₀.trans (Nat.cast_le.2 (hj.trans (Nat.lt_two_pow_self).le))
  have hle : ((2 ^ j : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by linarith [(Nat.cast_nonneg (2 ^ j) : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ))]
  have hi := H.fint hf hf1 (h5 _ hj1)
  rw [intervalIntegral.integral_of_le hle]
  have h6 := integral_integral_swap (f := fun (s : ℝ) (t : X) => f t * D ω s t) hi
  show _ * (∫ s in Ioc ((2 ^ j : ℕ) : ℝ) (2 * (2 ^ j : ℕ) : ℝ), ∫ t in K, f t * D ω s t ∂ν) = _
  rw [h6, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hle, integral_const_mul]; ring

end MoT.S03A1B
