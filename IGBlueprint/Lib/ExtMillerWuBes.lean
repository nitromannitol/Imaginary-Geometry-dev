import IGBlueprint.Lib.ExtMillerWuCan

/-!
# Miller–Wu, intersection dimension: the gap to the force point up to a time

Up to a time before which the other force points are absorbed in the Brownian path, the gap to the
force point at the origin is the Bessel path of the new Brownian path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- A Bessel path from `0` up to the time `S`. -/
structure BesOn (c : ℝ) (b X : ℝ≥0 → ℝ) (S : ℝ≥0) : Prop where
  cont : ContinuousOn X (Icc 0 S)
  nn : ∀ t ≤ S, 0 ≤ X t
  null : volume {s : ℝ | 0 ≤ s ∧ s.toNNReal ≤ S ∧ X s.toNNReal = 0} = 0
  int : ∀ t ≤ S, IntervalIntegrable (fun s : ℝ => (X s.toNNReal)⁻¹) volume 0 t
  eq : ∀ t ≤ S, X t = b t + ∫ s in (0 : ℝ)..t, c / X s.toNNReal

theorem BesOn.of_path {c : ℝ} {b X : ℝ≥0 → ℝ} (h : Bessel.IsBesselPath c 0 b X) (S : ℝ≥0) :
    BesOn c b X S :=
  ⟨h.1.continuousOn, fun t _ => h.2.1 t, measure_mono_null
    (fun s (hs : 0 ≤ s ∧ s.toNNReal ≤ S ∧ X s.toNNReal = 0) => (⟨hs.1, hs.2.2⟩ : 0 ≤ s ∧ X s.toNNReal = 0)) h.2.2.1,
    fun t _ => h.2.2.2.1 t, fun t _ => by rw [h.2.2.2.2 t, zero_add]⟩

theorem BesOn.cont_real {c : ℝ} {b X : ℝ≥0 → ℝ} {S : ℝ≥0} (h : BesOn c b X S) :
    ContinuousOn (fun s : ℝ => X s.toNNReal) (Icc 0 S) :=
  h.cont.comp continuous_real_toNNReal.continuousOn fun s hs =>
    ⟨zero_le, by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2⟩

theorem BesOn.int_div {c : ℝ} {b X : ℝ≥0 → ℝ} {S : ℝ≥0} (h : BesOn c b X S) {t : ℝ≥0} (ht : t ≤ S) :
    IntervalIntegrable (fun s : ℝ => c / X s.toNNReal) volume 0 t := by
  have := (h.int t ht).const_mul c
  simpa [div_eq_mul_inv] using this

theorem BesOn.le {c : ℝ} (hc : 0 < c) {b X Y : ℝ≥0 → ℝ} {S : ℝ≥0} (hX : BesOn c b X S)
    (hY : BesOn c b Y S) {t : ℝ≥0} (ht : t ≤ S) : X t ≤ Y t := by
  have key := Bessel.le_of_sub_eq_integral (T := S) (X := fun s : ℝ => X s.toNNReal)
    (Y := fun s : ℝ => Y s.toNNReal) (f := fun s => c / X s.toNNReal)
    (h := fun s => c / Y s.toNNReal) hX.cont_real hY.cont_real (hX.int_div le_rfl) (hY.int_div le_rfl)
    ?_ ?_ ?_ t ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
  · simpa using key
  · simp only [Real.toNNReal_zero]
    rw [hX.eq 0 zero_le, hY.eq 0 zero_le]
    simp
  · intro s hs
    have hsS : s.toNNReal ≤ S := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
    have hint := hX.int_div hsS
    have hint' := hY.int_div hsS
    rw [Real.coe_toNNReal s hs.1] at hint hint'
    simp only [Real.toNNReal_zero]
    rw [hX.eq _ hsS, hY.eq _ hsS, hX.eq 0 zero_le, hY.eq 0 zero_le,
      Real.coe_toNNReal s hs.1, intervalIntegral.integral_sub hint hint']
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
    ring
  · have h0 : ∀ᵐ s : ℝ ∂volume, s ∉ {s : ℝ | 0 ≤ s ∧ s.toNNReal ≤ S ∧ Y s.toNNReal = 0} :=
      measure_eq_zero_iff_ae_notMem.1 hY.null
    filter_upwards [h0] with s hYs hs hlt
    have hsS : s.toNNReal ≤ S := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
    have hYp : 0 < Y s.toNNReal := lt_of_le_of_ne (hY.nn _ hsS) fun h => hYs ⟨hs.1, hsS, h.symm⟩
    exact div_le_div_of_nonneg_left hc.le hYp hlt.le

theorem BesOn.unique {c : ℝ} (hc : 0 < c) {b X Y : ℝ≥0 → ℝ} {S : ℝ≥0} (hX : BesOn c b X S)
    (hY : BesOn c b Y S) {t : ℝ≥0} (ht : t ≤ S) : X t = Y t :=
  le_antisymm (hX.le hc hY ht) (hY.le hc hX ht)

/-- Brownian paths along which the Bessel process solves its equation. -/
def BesG (κ ρ : ℝ) : Set CPath :=
  {f | Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√κ * canonBM t f)) (cT κ ρ f)}

theorem ae_BesG {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) {μ : Measure CPath}
    (hμ : IsBrownianReal canonBM μ) : ∀ᵐ f ∂μ, f ∈ BesG κ ρ := by
  have h2 : (0 : ℝ) < ρ + 2 := by linarith
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hc : 0 < (ρ + 2) / κ := div_pos h2 hκ
  filter_upwards [Bessel.ae_isBesselPath hμ.toIsPreBrownianReal.neg
    (fun ω => (continuous_canonBM ω).neg) (fun r => (measurable_canonBM r).neg) hc le_rfl] with f h
  have h' := h.const_mul hsκ
  rw [Real.sq_sqrt hκ.le, mul_div_cancel₀ _ hκ.ne', mul_zero] at h'
  have e : (fun t => √κ * (-canonBM) t f) = fun t => -(√κ * canonBM t f) := by
    funext t; simp
  rw [e] at h'
  exact h'

/-- **The driver is read from the new Brownian path** as long as the left weights are absorbed. -/
theorem eq_cD_of_path {κ ρ : ℝ} {nL : ℕ} {xL : Fin nL → ℝ} {xR : Fin 1 → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin 1 → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} (hρ : -2 < ρ) (hx : xR 0 = 0) (hR : ρR 0 = ρ)
    (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ζ) {f : CPath} (hf : f ∈ BesG κ ρ) {S : ℝ≥0}
    (hS : (S : ℝ≥0∞) < ζ) (hb : ∀ t ≤ S, √κ * f.1 t = √κ * b t +
      ∑ i, ∫ s in (0 : ℝ)..t, ρL i / (w s.toNNReal - vL i s.toNNReal)) {t : ℝ≥0} (ht : t ≤ S) :
    w t = cD κ ρ f t := by
  obtain ⟨h0, -, hR0, hwc, -, hRc, -, -, hle, -, -, hint, hweq, -, hReq, -, hnull, -, -⟩ := h
  have h2 : (0 : ℝ) < ρ + 2 := by linarith
  have hlt : ∀ {t : ℝ≥0}, t ≤ S → (t : ℝ≥0∞) < ζ := fun ht =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hS
  have hsub : Icc 0 S ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} := fun t ht => hlt ht.2
  have hi : ∀ t : ℝ≥0, t ≤ S → IntervalIntegrable
      (fun s : ℝ => (vR 0 s.toNNReal - w s.toNNReal)⁻¹) volume 0 t := fun t ht =>
    ((hint t (hlt ht) 0).const_mul (-1)).congr fun s _ => by
      show -1 * (w s.toNNReal - vR 0 s.toNNReal)⁻¹ = _
      rw [← neg_sub (vR 0 s.toNNReal), inv_neg]; ring
  have hw' : ∀ t : ℝ≥0, t ≤ S → w t = √κ * f.1 t -
      ρ * ∫ s in (0 : ℝ)..t, (vR 0 s.toNNReal - w s.toNNReal)⁻¹ := fun t ht => by
    have h1 := hweq t (hlt ht)
    simp only [Finset.univ_unique, Finset.sum_singleton] at h1
    rw [h1, hb t ht, sub_eq_add_neg, ← mul_neg, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    congr 2
    funext s
    rw [show (default : Fin 1) = 0 from rfl, hR, ← neg_sub (vR 0 s.toNNReal), div_neg, div_eq_mul_inv]
    ring
  have hv' : ∀ t : ℝ≥0, t ≤ S → vR 0 t =
      2 * ∫ s in (0 : ℝ)..t, (vR 0 s.toNNReal - w s.toNNReal)⁻¹ := fun t ht => by
    rw [hReq t (hlt ht) 0, hx, zero_add, ← intervalIntegral.integral_const_mul]
    simp only [div_eq_mul_inv]
  have hX : BesOn (ρ + 2) (fun t => -(√κ * canonBM t f)) (fun t => vR 0 t - w t) S := by
    refine ⟨((hRc 0).mono hsub).sub (hwc.mono hsub), fun t ht => sub_nonneg.2 (hle t (hlt ht) 0),
      ?_, hi, fun t ht => ?_⟩
    · refine measure_mono_null (fun s hs => ?_) (hnull 0)
      exact ⟨hs.1, hlt hs.2.1, (sub_eq_zero.1 hs.2.2).symm⟩
    · have e : ∫ s in (0 : ℝ)..t, (ρ + 2) / (vR 0 s.toNNReal - w s.toNNReal) =
          (ρ + 2) * ∫ s in (0 : ℝ)..t, (vR 0 s.toNNReal - w s.toNNReal)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        simp only [div_eq_mul_inv]
      show vR 0 t - w t = -(√κ * f.1 t) + _
      rw [e]
      linear_combination hv' t ht - hw' t ht
  have hT := hX.unique h2 (BesOn.of_path hf S) ht
  have h3 := hv' t ht
  have h4 := hw' t ht
  show w t = 2 / (ρ + 2) * (cT κ ρ f t + √κ * f.1 t) - cT κ ρ f t
  rw [← hT]
  set J := ∫ s in (0 : ℝ)..t, (vR 0 s.toNNReal - w s.toNNReal)⁻¹
  field_simp
  linear_combination 2 * h4 + ρ * h3

end IGBlueprint.Lib.ExtMillerWu
