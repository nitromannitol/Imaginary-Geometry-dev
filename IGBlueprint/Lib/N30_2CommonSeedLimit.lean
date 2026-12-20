import IGBlueprint.Lib.N30_2VarianceMoment
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor

/-! The last step of the common-seed argument. Vanishing residuals and
unit plateau readings yield the integer difference as the almost-sure
subsequence limit of measurable geometric readings. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal
open IGBlueprint

namespace IGBlueprint.Lib.N30_2CommonSeedLimit

/-- A uniform second-moment bound tending to zero gives convergence
in measure of the real residuals to zero. -/
theorem tendstoInMeasure_zero_of_sqMoment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hYm : ∀ n, AEMeasurable (Y n) P) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hi : ∀ n, Integrable (fun ω => (Y n ω)^2) P)
    (hb : ∀ n, (∫ ω, (Y n ω)^2 ∂P) ≤ c n) : TendstoInMeasure P Y atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hp : 0 < ε^2 := sq_pos_of_pos hε
  have hb' (n : ℕ) : P {ω | ε ≤ ‖Y n ω-0‖} ≤ ENNReal.ofReal (c n) / ENNReal.ofReal (ε^2) := by
    have hsub : {ω | ε ≤ ‖Y n ω-0‖} ⊆ {ω | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((Y n ω)^2)} := by
      intro ω hw
      change ε ≤ ‖Y n ω-0‖ at hw
      rw [sub_zero,Real.norm_eq_abs] at hw
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_abs (Y n ω),abs_nonneg (Y n ω)])
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable ((hYm n).pow_const 2))
      (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).trans ?_)
    change (∫⁻ w, ENNReal.ofReal ((Y n w)^2) ∂P) / ENNReal.ofReal (ε^2) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (hb n)) _
  have ht : Tendsto (fun n => ENNReal.ofReal (c n) / ENNReal.ofReal (ε^2)) atTop (𝓝 0) := by
    rw [show (0:ℝ≥0∞) = 0 / ENNReal.ofReal (ε^2) by simp]
    apply ENNReal.Tendsto.div_const ?_ (Or.inr (ENNReal.ofReal_pos.2 hp).ne')
    simpa only [ENNReal.ofReal_zero,Function.comp_apply] using (ENNReal.tendsto_ofReal hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb'

/-- Integer recovery from an actual subsequence of Borel geometric
readings, with both residuals tending to zero in probability and both
plateau readings tending to one almost surely. -/
theorem recovers_relative_integer {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {R : Ω → X} (hR : AEMeasurable R P) {p : ℝ} (hp : 0 < p)
    {k₁ k₂ : Ω → ℤ} {Y₁ Y₂ U₁ U₂ : ℕ → Ω → ℝ}
    (hy₁ : TendstoInMeasure P Y₁ atTop (fun _ => 0)) (hy₂ : TendstoInMeasure P Y₂ atTop (fun _ => 0))
    (hu₁ : ∀ᵐ ω ∂P, Tendsto (fun n => U₁ n ω) atTop (𝓝 1))
    (hu₂ : ∀ᵐ ω ∂P, Tendsto (fun n => U₂ n ω) atTop (𝓝 1))
    {F : ℕ → X → ℝ} (hF : ∀ n, Measurable (F n))
    (hreading : ∀ n, ∀ᵐ ω ∂P, F n (R ω) = Y₁ n ω - Y₂ n ω + p*(k₁ ω:ℝ)*U₁ n ω - p*(k₂ ω:ℝ)*U₂ n ω) :
    Recovers P R (fun ω => k₁ ω-k₂ ω) := by
  obtain ⟨n,hn,hy₁'⟩ := hy₁.exists_seq_tendsto_ae
  obtain ⟨m,hm,hy₂'⟩ := (hy₂.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  let seq (j : ℕ) := n (m j)
  have hs : Tendsto seq atTop atTop := hn.tendsto_atTop.comp hm.tendsto_atTop
  let L (r : X) := limsup (fun j => F (seq j) r) atTop
  have hL : Measurable L := Measurable.limsup (fun j => hF (seq j))
  let g (r : X) : ℤ := Int.floor (L r/p)
  have hg : Measurable g := Int.measurable_floor.comp (hL.div_const p)
  refine ⟨hR,g,hg,?_⟩
  filter_upwards [hy₁',hy₂',hu₁,hu₂,ae_all_iff.2 hreading] with ω h₁ h₂ hu₁' hu₂' hread
  have h1 : Tendsto (fun j => Y₁ (seq j) ω) atTop (𝓝 0) := h₁.comp hm.tendsto_atTop
  have h2 : Tendsto (fun j => Y₂ (seq j) ω) atTop (𝓝 0) := h₂
  have hplateau₁ := (hu₁'.comp hs).const_mul (p*(k₁ ω:ℝ))
  have hplateau₂ := (hu₂'.comp hs).const_mul (p*(k₂ ω:ℝ))
  have ht : Tendsto (fun j => F (seq j) (R ω)) atTop (𝓝 (p*((k₁ ω-k₂ ω:ℤ):ℝ))) := by
    have ht := ((h1.sub h2).add hplateau₁).sub hplateau₂
    have he : 0-0+p*(k₁ ω:ℝ)*1-p*(k₂ ω:ℝ)*1 = p*((k₁ ω-k₂ ω:ℤ):ℝ) := by push_cast; ring
    rw [he] at ht
    exact ht.congr (fun j => (hread (seq j)).symm)
  change Int.floor (limsup (fun j => F (seq j) (R ω)) atTop/p) = _
  rw [ht.limsup_eq,mul_div_cancel_left₀ _ hp.ne',Int.floor_intCast]

end IGBlueprint.Lib.N30_2CommonSeedLimit
