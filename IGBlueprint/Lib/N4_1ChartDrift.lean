import IGBlueprint.Lib.N4_1MovingChart

/-! The time change, the Itô correction of the reflected map and all
shared forces combine into a continuous change of Brownian drift.
The remote force term is expressed in units of the chart derivative. -/
set_option autoImplicit false
noncomputable section
open Set Metric
namespace IGBlueprint.Lib.N4_1

variable {ι : Type} [Fintype ι]

def chartDrift (q : ℝ) (b : ι → ℝ) (f : ℂ → ℂ) (w : ℂ) (v : ι → ℂ) (R : ℝ) : ℝ :=
  (((q / 2 - 3 : ℝ) : ℂ) * deriv (deriv f) w / deriv f w -
    ∑ i, (b i : ℂ) * driverCorrection f w (v i) + R).re / Real.sqrt q

theorem chartDrift_identity {q : ℝ} (hq : 0 < q) (b : ι → ℝ) (f : ℂ → ℂ)
    (w : ℂ) (v : ι → ℂ) (R a : ℝ) (ha : deriv f w = a) (ha' : a ≠ 0)
    (hne : ∀ i, w ≠ v i) (hinj : ∀ i, f w ≠ f (v i)) :
    a * Real.sqrt q * chartDrift q b f w v R =
      (((q / 2 - 3 : ℝ) : ℂ) * deriv (deriv f) w +
        ∑ i, (b i : ℂ) * (deriv f w / (w-v i) - deriv f w ^ 2 / (f w - f (v i))) +
        deriv f w * R).re := by
  have hsum : (∑ i, (b i : ℂ) * (deriv f w / (w-v i) -
      deriv f w ^ 2 / (f w - f (v i)))) =
      -deriv f w * ∑ i, (b i : ℂ) * driverCorrection f w (v i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shared_force (hne i) (hinj i)]
    ring
  have hn : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha'
  rw [hsum,chartDrift,mul_assoc,mul_div_cancel₀ _ (Real.sqrt_pos_of_pos hq).ne',
    ← Complex.re_ofReal_mul,ha]
  congr 1
  field_simp
  ring

theorem continuous_chartDrift {X : Type} [TopologicalSpace X] {U : Set (X × ℂ)}
    (q : ℝ) (b : ι → ℝ) {w : X → ℂ} {v : X → ι → ℂ} {R : X → ℝ}
    {f : X → ℂ → ℂ} (ho : IsOpen U) (hw : Continuous w)
    (hv : ∀ i, Continuous fun x => v x i) (hR : Continuous R)
    (hwU : ∀ x, (x,w x) ∈ U) (hvU : ∀ i x, (x,v x i) ∈ U)
    (hf : ∀ x, DifferentiableOn ℂ (f x) {z | (x,z) ∈ U})
    (hi : ∀ x, InjOn (f x) {z | (x,z) ∈ U}) (ha : ∀ x, deriv (f x) (w x) ≠ 0)
    (h₀ : ContinuousOn (fun p : X × ℂ => f p.1 p.2) U)
    (h₁ : ContinuousOn (fun p : X × ℂ => deriv (f p.1) p.2) U)
    (h₂ : ContinuousOn (fun p : X × ℂ => deriv (deriv (f p.1)) p.2) U) :
    Continuous fun x => chartDrift q b (f x) (w x) (v x) (R x) := by
  have hd : Continuous fun x => deriv (f x) (w x) :=
    h₁.comp_continuous (continuous_id.prodMk hw) hwU
  have hd' : Continuous fun x => deriv (deriv (f x)) (w x) :=
    h₂.comp_continuous (continuous_id.prodMk hw) hwU
  have hs : Continuous fun x => ∑ i, (b i : ℂ) * driverCorrection (f x) (w x) (v x i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_correction_moving ho hw (hv i) hwU (hvU i) hf hi ha h₀ h₁ h₂)
  exact (Complex.continuous_re.comp
    ((((continuous_const.mul hd').div hd ha).sub hs).add
      (Complex.continuous_ofReal.comp hR))).div_const _

end IGBlueprint.Lib.N4_1
