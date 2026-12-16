import IGBlueprint.Lib.N6_1Lim
import InteractingSLE.Spec.Sec7.ContinuityProb5Girsanov
import InteractingSLE.WangWu.EscapeRemote

/-!
# Node 6.1: the Hellinger identity for Doléans densities

For bounded drifts `θ₁, θ₂` with average `θₐ = (θ₁ + θ₂)/2`,
`√(Z^{θ₁} Z^{θ₂}) = Z^{θₐ} exp(-∫(θ₁ - θ₂)²/8)` almost surely (additivity of the Itô integral of
Leo's library, `stochIntegral_add_ae_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Girsanov

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

theorem riemannSum_add (θ₁ θ₂ : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    riemannSum B (fun s ω => θ₁ s ω + θ₂ s ω) n t ω =
      riemannSum B θ₁ n t ω + riemannSum B θ₂ n t ω := by
  unfold riemannSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Additivity of the Itô integral.** -/
theorem stochIntegral_add_ae_eq [IsProbabilityMeasure P] (hB : IsFilteredPreBrownian B 𝓕 P)
    {θ₁ θ₂ : ℝ≥0 → Ω → ℝ} (h1m : StronglyAdapted 𝓕 θ₁) (h2m : StronglyAdapted 𝓕 θ₂)
    {C₁ C₂ : ℝ} (h1b : ∀ t ω, |θ₁ t ω| ≤ C₁) (h2b : ∀ t ω, |θ₂ t ω| ≤ C₂)
    (h1r : IsRiemannRegular P θ₁) (h2r : IsRiemannRegular P θ₂) (t : ℝ≥0) :
    stochIntegral P 𝓕 B (fun s ω => θ₁ s ω + θ₂ s ω) t =ᵐ[P]
      fun ω => stochIntegral P 𝓕 B θ₁ t ω + stochIntegral P 𝓕 B θ₂ t ω := by
  have hm : StronglyAdapted 𝓕 (fun s ω => θ₁ s ω + θ₂ s ω) := fun s => (h1m s).add (h2m s)
  have hb : ∀ s ω, |θ₁ s ω + θ₂ s ω| ≤ C₁ + C₂ := fun s ω =>
    (abs_add_le _ _).trans (add_le_add (h1b s ω) (h2b s ω))
  have hr : IsRiemannRegular P (fun s ω => θ₁ s ω + θ₂ s ω) := by
    filter_upwards [h1r, h2r] with ω h1 h2
    filter_upwards [h1, h2] with u hu1 hu2 using hu1.add hu2
  have L1 := isRiemannLimit_stochIntegral hB h1m h1b h1r t
  have L2 := isRiemannLimit_stochIntegral hB h2m h2b h2r t
  refine stochIntegral_ae_eq_of_isRiemannLimit hB hm hb hr ⟨L1.1.add L2.1, ?_⟩
  have hlim : Tendsto (fun n => eLpNorm (riemannSum B θ₁ n t - stochIntegral P 𝓕 B θ₁ t) 2 P +
      eLpNorm (riemannSum B θ₂ n t - stochIntegral P 𝓕 B θ₂ t) 2 P) atTop (𝓝 0) := by
    simpa using L1.2.add L2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    (fun n => ?_)
  have e : riemannSum B (fun s ω => θ₁ s ω + θ₂ s ω) n t -
      (fun ω => stochIntegral P 𝓕 B θ₁ t ω + stochIntegral P 𝓕 B θ₂ t ω) =
      (riemannSum B θ₁ n t - stochIntegral P 𝓕 B θ₁ t) +
        (riemannSum B θ₂ n t - stochIntegral P 𝓕 B θ₂ t) := by
    funext ω; simp only [Pi.sub_apply, Pi.add_apply, riemannSum_add]; ring
  simp only at e ⊢
  rw [e]
  exact eLpNorm_add_le ((memLp_riemannSum hB h1m h1b n t).aestronglyMeasurable.sub
    (L1.1.mono (𝓕.le t)).aestronglyMeasurable)
    ((memLp_riemannSum hB h2m h2b n t).aestronglyMeasurable.sub
    (L2.1.mono (𝓕.le t)).aestronglyMeasurable) (by norm_num)

/-- The average drift. -/
def avgDrift (θ₁ θ₂ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := fun s ω => (1 / 2 : ℝ) * (θ₁ s ω + θ₂ s ω)

theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ u, |f u| ≤ C)
    (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  show ‖f u‖ ≤ C
  rw [Real.norm_eq_abs]; exact hb u

theorem quadInt_avgDrift {θ₁ θ₂ : ℝ≥0 → Ω → ℝ} (h1 : IsStronglyProgressive 𝓕 θ₁)
    (h2 : IsStronglyProgressive 𝓕 θ₂) {C₁ C₂ : ℝ} (h1b : ∀ t ω, |θ₁ t ω| ≤ C₁)
    (h2b : ∀ t ω, |θ₂ t ω| ≤ C₂) (t : ℝ≥0) (ω : Ω) :
    quadInt (avgDrift θ₁ θ₂) t ω = quadInt θ₁ t ω / 2 + quadInt θ₂ t ω / 2 -
      quadInt (fun s ω => θ₁ s ω - θ₂ s ω) t ω / 4 := by
  have m1 := measurable_time_of_progressive h1 ω
  have m2 := measurable_time_of_progressive h2 ω
  have i1 : IntervalIntegrable (fun u : ℝ => θ₁ u.toNNReal ω ^ 2) MeasureTheory.volume 0 t :=
    intervalIntegrable_of_bdd (m1.pow_const 2) (C := C₁ ^ 2) (fun u => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h1b _ ω) 2) _ _
  have i2 : IntervalIntegrable (fun u : ℝ => θ₂ u.toNNReal ω ^ 2) MeasureTheory.volume 0 t :=
    intervalIntegrable_of_bdd (m2.pow_const 2) (C := C₂ ^ 2) (fun u => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h2b _ ω) 2) _ _
  have i3 : IntervalIntegrable (fun u : ℝ => (θ₁ u.toNNReal ω - θ₂ u.toNNReal ω) ^ 2)
      MeasureTheory.volume 0 t :=
    intervalIntegrable_of_bdd ((m1.sub m2).pow_const 2) (C := (C₁ + C₂) ^ 2) (fun u => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add (h1b _ ω) (h2b _ ω))) 2) _ _
  unfold quadInt avgDrift
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_add (i1.div_const _)
    (i2.div_const _), ← intervalIntegral.integral_sub ((i1.div_const _).add (i2.div_const _))
    (i3.div_const _)]
  congr 1; funext u; ring

/-- **The Hellinger identity at a finite time.** -/
theorem sqrt_doleans_mul_ae_eq [IsProbabilityMeasure P] (hB : IsFilteredPreBrownian B 𝓕 P)
    {θ₁ θ₂ : ℝ≥0 → Ω → ℝ} (h1 : IsStronglyProgressive 𝓕 θ₁) (h2 : IsStronglyProgressive 𝓕 θ₂)
    {C₁ C₂ : ℝ} (h1b : ∀ t ω, |θ₁ t ω| ≤ C₁) (h2b : ∀ t ω, |θ₂ t ω| ≤ C₂)
    (h1r : IsRiemannRegular P θ₁) (h2r : IsRiemannRegular P θ₂) (t : ℝ≥0) :
    (fun ω => √(doleansDensity P 𝓕 B θ₁ t ω * doleansDensity P 𝓕 B θ₂ t ω)) =ᵐ[P]
      fun ω => doleansDensity P 𝓕 B (avgDrift θ₁ θ₂) t ω *
        Real.exp (-(quadInt (fun s ω => θ₁ s ω - θ₂ s ω) t ω) / 8) := by
  have hm : StronglyAdapted 𝓕 (fun s ω => θ₁ s ω + θ₂ s ω) := fun s =>
    (h1.stronglyAdapted s).add (h2.stronglyAdapted s)
  have hb : ∀ s ω, |θ₁ s ω + θ₂ s ω| ≤ C₁ + C₂ := fun s ω =>
    (abs_add_le _ _).trans (add_le_add (h1b s ω) (h2b s ω))
  have hr : IsRiemannRegular P (fun s ω => θ₁ s ω + θ₂ s ω) := by
    filter_upwards [h1r, h2r] with ω h1 h2
    filter_upwards [h1, h2] with u hu1 hu2 using hu1.add hu2
  have hc := WangWu.Remote.stochIntegral_const_mul_ae_eq hB hm hb hr (1 / 2) t
  have ha := stochIntegral_add_ae_eq hB h1.stronglyAdapted h2.stronglyAdapted h1b h2b h1r h2r t
  filter_upwards [hc, ha] with ω hc ha
  unfold doleansDensity
  rw [show avgDrift θ₁ θ₂ = fun s ω => (1 / 2 : ℝ) * (θ₁ s ω + θ₂ s ω) from rfl, hc, ha,
    ← show avgDrift θ₁ θ₂ = fun s ω => (1 / 2 : ℝ) * (θ₁ s ω + θ₂ s ω) from rfl,
    quadInt_avgDrift h1 h2 h1b h2b, ← Real.exp_add, ← Real.exp_add]
  rw [show (-stochIntegral P 𝓕 B θ₁ t ω - quadInt θ₁ t ω / 2) +
      (-stochIntegral P 𝓕 B θ₂ t ω - quadInt θ₂ t ω / 2) =
      2 * ((-(1 / 2 * (stochIntegral P 𝓕 B θ₁ t ω + stochIntegral P 𝓕 B θ₂ t ω)) -
        (quadInt θ₁ t ω / 2 + quadInt θ₂ t ω / 2 -
          quadInt (fun s ω => θ₁ s ω - θ₂ s ω) t ω / 4) / 2) +
        -quadInt (fun s ω => θ₁ s ω - θ₂ s ω) t ω / 8) by ring]
  rw [show ∀ x : ℝ, Real.exp (2 * x) = Real.exp x ^ 2 from fun x => by
    rw [sq, ← Real.exp_add]; ring_nf, Real.sqrt_sq (Real.exp_pos _).le, Real.exp_add]

theorem quadInt_nonneg (θ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : 0 ≤ quadInt θ t ω :=
  intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ => sq_nonneg _

theorem isStronglyProgressive_avgDrift {θ₁ θ₂ : ℝ≥0 → Ω → ℝ} (h1 : IsStronglyProgressive 𝓕 θ₁)
    (h2 : IsStronglyProgressive 𝓕 θ₂) : IsStronglyProgressive 𝓕 (avgDrift θ₁ θ₂) := fun i =>
  ((h1 i).add (h2 i)).const_mul _

theorem abs_avgDrift_le {θ₁ θ₂ : ℝ≥0 → Ω → ℝ} {C₁ C₂ : ℝ} (h1b : ∀ t ω, |θ₁ t ω| ≤ C₁)
    (h2b : ∀ t ω, |θ₂ t ω| ≤ C₂) (t : ℝ≥0) (ω : Ω) : |avgDrift θ₁ θ₂ t ω| ≤ (C₁ + C₂) / 2 := by
  unfold avgDrift
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := (abs_add_le (θ₁ t ω) (θ₂ t ω)).trans (add_le_add (h1b t ω) (h2b t ω))
  linarith

theorem isRiemannRegular_avgDrift {θ₁ θ₂ : ℝ≥0 → Ω → ℝ} (h1r : IsRiemannRegular P θ₁)
    (h2r : IsRiemannRegular P θ₂) : IsRiemannRegular P (avgDrift θ₁ θ₂) := by
  filter_upwards [h1r, h2r] with ω h1 h2
  filter_upwards [h1, h2] with u hu1 hu2 using (hu1.add hu2).const_mul _

/-- Cauchy–Schwarz for nonnegative square integrable functions. -/
theorem integral_mul_le_sqrt {f g : Ω → ℝ} (hf0 : 0 ≤ᵐ[P] f) (hg0 : 0 ≤ᵐ[P] g)
    (hfm : AEStronglyMeasurable f P) (hgm : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun ω => f ω ^ 2) P) (hg2 : Integrable (fun ω => g ω ^ 2) P) :
    ∫ ω, f ω * g ω ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  have hf : MemLp f (ENNReal.ofReal 2) P := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact (memLp_two_iff_integrable_sq hfm).2 hf2
  have hg : MemLp g (ENNReal.ofReal 2) P := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact (memLp_two_iff_integrable_sq hgm).2 hg2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf0 hg0 hf hg
  simp only [Real.rpow_two] at h
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h

theorem sqrt_mul_le_half_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ (x + y) / 2 :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x - y)]⟩

theorem sqrt_exp_eq (K : ℝ) : √(Real.exp K) = Real.exp (K / 2) := by
  rw [show Real.exp K = Real.exp (K / 2) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]

section Tail

variable [IsProbabilityMeasure P] [hB : IsFilteredPreBrownian B 𝓕 P]

include hB

/-- **The second moment of the terminal density** (Fatou). -/
theorem integral_sq_tailDensity_le {θ : ℝ≥0 → Ω → ℝ} (hθ : IsStronglyProgressive 𝓕 θ) {C : ℝ}
    (hθb : ∀ t ω, |θ t ω| ≤ C) (hθreg : IsRiemannRegular P θ) {K : ℝ}
    (hK : ∀ᵐ ω ∂P, ∀ t, quadInt θ t ω ≤ K) :
    Integrable (fun ω => tailDensity P 𝓕 B θ ω ^ 2) P ∧
      ∫ ω, tailDensity P 𝓕 B θ ω ^ 2 ∂P ≤ Real.exp K := by
  have hlim := ae_tendsto_densAt (B := B) hθ hθb hθreg hK
  have hm : ∀ n, Measurable fun ω => ENNReal.ofReal (densAt P 𝓕 B θ n ω ^ 2) := fun n =>
    ((((stronglyMeasurable_doleansDensity (B := B) hθ hθb hθreg n).measurable.mono (𝓕.le _)
      le_rfl)).pow_const 2).ennreal_ofReal
  have hbd : ∀ n, ∫⁻ ω, ENNReal.ofReal (densAt P 𝓕 B θ n ω ^ 2) ∂P ≤ ENNReal.ofReal (Real.exp K) :=
    fun n => by
      have hi := (memLp_doleansDensity (B := B) hθ.stronglyAdapted hθb hθreg n).integrable_sq
      show ∫⁻ ω, ENNReal.ofReal (doleansDensity P 𝓕 B θ n ω ^ 2) ∂P ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (integral_sq_doleansDensity_le hB hθ hθb hθreg n
        (by filter_upwards [hK] with ω h using h n))
  have hfat := lintegral_liminf_le (μ := P) (u := atTop) hm
  have hle : ∫⁻ ω, ENNReal.ofReal (tailDensity P 𝓕 B θ ω ^ 2) ∂P ≤ ENNReal.ofReal (Real.exp K) := by
    calc ∫⁻ ω, ENNReal.ofReal (tailDensity P 𝓕 B θ ω ^ 2) ∂P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (densAt P 𝓕 B θ n ω ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω h
          have h2 : Tendsto (fun n => ENNReal.ofReal (densAt P 𝓕 B θ n ω ^ 2)) atTop
              (𝓝 (ENNReal.ofReal (tailDensity P 𝓕 B θ ω ^ 2))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_pow 2).tendsto _ |>.comp h)
          exact h2.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (densAt P 𝓕 B θ n ω ^ 2) ∂P) atTop := hfat
      _ ≤ ENNReal.ofReal (Real.exp K) := by
          refine liminf_le_of_le ⟨0, by simp⟩ fun b hb => ?_
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (hbd n)
  have hTm : Measurable (tailDensity P 𝓕 B θ) := measurable_tailDensity
  have hint : Integrable (fun ω => tailDensity P 𝓕 B θ ω ^ 2) P := by
    refine ⟨(hTm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos K).le,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
  exact hle


set_option maxHeartbeats 1000000 in
/-- **The Hellinger bound for terminal densities.** If `∫₀ⁿ (θ₁ - θ₂)² ≤ g` for all `n`, then
`1 - E √(Z^{θ₁}_∞ Z^{θ₂}_∞) ≤ e^{K/2} √(E min(1, g/8))`. -/
theorem one_sub_integral_sqrt_tail_le {θ₁ θ₂ : ℝ≥0 → Ω → ℝ} (h1 : IsStronglyProgressive 𝓕 θ₁)
    (h2 : IsStronglyProgressive 𝓕 θ₂) {C₁ C₂ : ℝ} (h1b : ∀ t ω, |θ₁ t ω| ≤ C₁)
    (h2b : ∀ t ω, |θ₂ t ω| ≤ C₂) (h1r : IsRiemannRegular P θ₁) (h2r : IsRiemannRegular P θ₂)
    {K : ℝ} (hK1 : ∀ᵐ ω ∂P, ∀ t, quadInt θ₁ t ω ≤ K) (hK2 : ∀ᵐ ω ∂P, ∀ t, quadInt θ₂ t ω ≤ K)
    {g : Ω → ℝ} (hgm : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgD : ∀ᵐ ω ∂P, ∀ n : ℕ, quadInt (fun s ω => θ₁ s ω - θ₂ s ω) n ω ≤ g ω) :
    1 - ∫ ω, √(tailDensity P 𝓕 B θ₁ ω * tailDensity P 𝓕 B θ₂ ω) ∂P ≤
      Real.exp (K / 2) * √(∫ ω, min 1 (g ω / 8) ∂P) := by
  have ha := isStronglyProgressive_avgDrift h1 h2
  have hab := abs_avgDrift_le h1b h2b
  have har := isRiemannRegular_avgDrift h1r h2r
  have hKa : ∀ᵐ ω ∂P, ∀ t, quadInt (avgDrift θ₁ θ₂) t ω ≤ K := by
    filter_upwards [hK1, hK2] with ω a b t
    rw [quadInt_avgDrift h1 h2 h1b h2b]
    have := quadInt_nonneg (fun s ω => θ₁ s ω - θ₂ s ω) t ω
    linarith [a t, b t]
  set T₁ := tailDensity P 𝓕 B θ₁
  set T₂ := tailDensity P 𝓕 B θ₂
  set Ta := tailDensity P 𝓕 B (avgDrift θ₁ θ₂)
  have hT1m : Measurable T₁ := measurable_tailDensity
  have hT2m : Measurable T₂ := measurable_tailDensity
  have hTam : Measurable Ta := measurable_tailDensity
  have hT1i : Integrable T₁ P := integrable_tailDensity (B := B) h1 h1b h1r hK1
  have hT2i : Integrable T₂ P := integrable_tailDensity (B := B) h2 h2b h2r hK2
  have hTai : Integrable Ta P := integrable_tailDensity (B := B) ha hab har hKa
  have hT10 := ae_tailDensity_nonneg (B := B) h1 h1b h1r hK1
  have hT20 := ae_tailDensity_nonneg (B := B) h2 h2b h2r hK2
  have hTa0 := ae_tailDensity_nonneg (B := B) ha hab har hKa
  -- the pointwise lower bound
  have hn : ∀ᵐ ω ∂P, ∀ n : ℕ, √(doleansDensity P 𝓕 B θ₁ n ω * doleansDensity P 𝓕 B θ₂ n ω) =
      doleansDensity P 𝓕 B (avgDrift θ₁ θ₂) n ω *
        Real.exp (-(quadInt (fun s ω => θ₁ s ω - θ₂ s ω) n ω) / 8) :=
    ae_all_iff.2 fun n => sqrt_doleans_mul_ae_eq hB h1 h2 h1b h2b h1r h2r n
  have hlow : ∀ᵐ ω ∂P, Ta ω * Real.exp (-g ω / 8) ≤ √(T₁ ω * T₂ ω) := by
    filter_upwards [hn, hgD, ae_tendsto_densAt (B := B) h1 h1b h1r hK1,
      ae_tendsto_densAt (B := B) h2 h2b h2r hK2, ae_tendsto_densAt (B := B) ha hab har hKa]
      with ω hn hg l1 l2 la
    have lim1 : Tendsto (fun n => √(densAt P 𝓕 B θ₁ n ω * densAt P 𝓕 B θ₂ n ω)) atTop
        (𝓝 (√(T₁ ω * T₂ ω))) := (Real.continuous_sqrt.tendsto _).comp (l1.mul l2)
    have lim2 := la.mul_const (Real.exp (-g ω / 8))
    refine le_of_tendsto_of_tendsto' lim2 lim1 fun n => ?_
    show doleansDensity P 𝓕 B (avgDrift θ₁ θ₂) n ω * Real.exp (-g ω / 8) ≤
      √(doleansDensity P 𝓕 B θ₁ n ω * doleansDensity P 𝓕 B θ₂ n ω)
    rw [hn n]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hg n]))
      (doleansDensity_pos _ ω).le
  -- integrability
  have hsqi : Integrable (fun ω => √(T₁ ω * T₂ ω)) P := by
    refine ((hT1i.add hT2i).div_const 2).mono' ((hT1m.mul hT2m).sqrt.aestronglyMeasurable) ?_
    filter_upwards [hT10, hT20] with ω a b
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_mul_le_half_add a b
  set u : Ω → ℝ := fun ω => 1 - Real.exp (-g ω / 8) with hu
  have hum : Measurable u := measurable_const.sub ((hgm.neg.div_const 8).exp)
  have hu0 : ∀ ω, 0 ≤ u ω := fun ω => by
    simp only [hu, sub_nonneg]
    exact Real.exp_le_one_iff.2 (by linarith [hg0 ω])
  have hu1 : ∀ ω, u ω ≤ 1 := fun ω => by simp only [hu]; linarith [Real.exp_pos (-g ω / 8)]
  have hug : ∀ ω, u ω ^ 2 ≤ min 1 (g ω / 8) := fun ω => by
    have e1 : u ω ^ 2 ≤ u ω := by nlinarith [hu0 ω, hu1 ω]
    have e2 : u ω ≤ g ω / 8 := by
      simp only [hu]; linarith [Real.add_one_le_exp (-g ω / 8)]
    exact le_min (e1.trans (hu1 ω)) (e1.trans e2)
  have hmi : Integrable (fun ω => min 1 (g ω / 8)) P :=
    (integrable_const (1 : ℝ)).mono' (measurable_const.min (hgm.div_const 8)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by linarith [hg0 ω]))]
        exact min_le_left _ _)
  have hu2i : Integrable (fun ω => u ω ^ 2) P :=
    hmi.mono' (hum.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hug ω)
  have hTa2 := integral_sq_tailDensity_le (B := B) ha hab har hKa
  have hTau : Integrable (fun ω => Ta ω * u ω) P :=
    hTai.mul_bdd hum.aestronglyMeasurable (c := 1) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu0 ω)]; exact hu1 ω)
  have hCS := integral_mul_le_sqrt (P := P) (f := Ta) (g := u) hTa0 (ae_of_all _ hu0)
    hTam.aestronglyMeasurable hum.aestronglyMeasurable hTa2.1 hu2i
  have hsplit : ∫ ω, Ta ω * Real.exp (-g ω / 8) ∂P = 1 - ∫ ω, Ta ω * u ω ∂P := by
    rw [← integral_tailDensity (B := B) ha hab har hKa, ← integral_sub hTai hTau]
    congr 1; funext ω; simp only [hu]; ring
  have hmono : ∫ ω, Ta ω * Real.exp (-g ω / 8) ∂P ≤ ∫ ω, √(T₁ ω * T₂ ω) ∂P :=
    integral_mono_ae (hTai.mul_bdd ((hgm.neg.div_const 8).exp).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by linarith [hg0 ω]))) hsqi hlow
  have hb1 : √(∫ ω, Ta ω ^ 2 ∂P) ≤ Real.exp (K / 2) := by
    rw [← sqrt_exp_eq]; exact Real.sqrt_le_sqrt hTa2.2
  have hb2 : √(∫ ω, u ω ^ 2 ∂P) ≤ √(∫ ω, min 1 (g ω / 8) ∂P) :=
    Real.sqrt_le_sqrt (integral_mono hu2i hmi hug)
  have : ∫ ω, Ta ω * u ω ∂P ≤ Real.exp (K / 2) * √(∫ ω, min 1 (g ω / 8) ∂P) :=
    hCS.trans (mul_le_mul hb1 hb2 (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  linarith

end Tail

end IGBlueprint.Lib.N6_1
