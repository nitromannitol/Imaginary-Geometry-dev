import IGBlueprint.Lib.P17ManyCompare
import IGBlueprint.Lib.P17ManyEstimateStmt

/-!
# One path: the swallowing time

If `x < y` is swallowed while `y` is alive, there is a time at which all force points below `y` have met the driver and the
distance of `y` is at most `(y - x) exp (- ∫ 2 / Z²)`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

variable {nL nR : ℕ}

/-- Two solutions of the centred equation: their difference decreases at least as fast as the derivative at the upper one. -/
theorem manySwallow_gap {w X Z : ℝ → ℝ} {x y v : ℝ} (hX : IsPosSol w x v X) (hZ : IsPosSol w y v Z)
    (hXZ : ∀ r ∈ Icc 0 v, X r < Z r) :
    ∀ r ∈ Icc 0 v, Z r - X r ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..r, 2 / Z s ^ 2) := by
  intro r hr
  have hv : 0 ≤ v := hr.1.trans hr.2
  have hX0 : ∀ s ∈ Icc 0 v, 0 < X s := fun s hs => (hX.2 s hs).1
  have hZ0 : ∀ s ∈ Icc 0 v, 0 < Z s := fun s hs => (hZ.2 s hs).1
  have cX : ContinuousOn (fun s => 2 / X s) (Icc 0 v) :=
    continuousOn_const.div hX.1 fun s hs => (hX0 s hs).ne'
  have cZ : ContinuousOn (fun s => 2 / Z s) (Icc 0 v) :=
    continuousOn_const.div hZ.1 fun s hs => (hZ0 s hs).ne'
  have cC : ContinuousOn (fun s => 2 / Z s ^ 2) (Icc 0 v) :=
    continuousOn_const.div (hZ.1.pow 2) fun s hs => (pow_pos (hZ0 s hs) 2).ne'
  have prim : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 v) →
      ContinuousOn (fun q => ∫ s in (0 : ℝ)..q, f s) (Icc 0 v) := by
    intro f hf
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f) (a := 0) (b := v)
      (by rw [uIcc_of_le hv]; exact hf.integrableOn_Icc)
    rwa [uIcc_of_le hv] at h1
  have der : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 v) → ∀ q ∈ Ioo 0 v,
      HasDerivAt (fun q => ∫ s in (0 : ℝ)..q, f s) (f q) q := by
    intro f hf q hq
    have hmem : Icc 0 v ∈ 𝓝 q := Icc_mem_nhds hq.1 hq.2
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hf.continuousAt hmem)
    · refine (hf.mono ?_).intervalIntegrable
      rw [uIcc_of_le hq.1.le]
      exact Icc_subset_Icc_right hq.2.le
    · exact ⟨Icc 0 v, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
  let D : ℝ → ℝ := fun q => (y - x) + ((∫ s in (0 : ℝ)..q, 2 / Z s) - ∫ s in (0 : ℝ)..q, 2 / X s)
  let C : ℝ → ℝ := fun q => ∫ s in (0 : ℝ)..q, 2 / Z s ^ 2
  have hD : ∀ q ∈ Icc 0 v, D q = Z q - X q := by
    intro q hq
    have e1 := (hX.2 q hq).2
    have e2 := (hZ.2 q hq).2
    simp only [D]
    linarith
  have hE : ContinuousOn (fun q => D q * Real.exp (C q)) (Icc 0 v) :=
    (continuousOn_const.add ((prim _ cZ).sub (prim _ cX))).mul
      (Real.continuous_exp.comp_continuousOn (prim _ cC))
  have hd : ∀ q ∈ Ioo 0 v, HasDerivAt (fun q => D q * Real.exp (C q))
      ((2 / Z q - 2 / X q) * Real.exp (C q) + D q * (Real.exp (C q) * (2 / Z q ^ 2))) q := fun q hq =>
    (((der _ cZ q hq).sub (der _ cX q hq)).const_add (y - x)).mul (der _ cC q hq).exp
  have hanti : AntitoneOn (fun q => D q * Real.exp (C q)) (Icc 0 v) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 v) hE ?_ ?_
    · rw [interior_Icc]
      exact fun q hq => (hd q hq).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro q hq
      have hq' : q ∈ Icc 0 v := Ioo_subset_Icc_self hq
      have h1 := hX0 q hq'
      have h2 := hZ0 q hq'
      have h3 := hXZ q hq'
      rw [(hd q hq).deriv, hD q hq']
      have e : (2 / Z q - 2 / X q) * Real.exp (C q) + (Z q - X q) * (Real.exp (C q) * (2 / Z q ^ 2)) =
          -(2 * (Z q - X q) ^ 2 / (Z q ^ 2 * X q) * Real.exp (C q)) := by
        field_simp
        ring
      rw [e]
      exact neg_nonpos.2 (mul_nonneg (div_nonneg (by positivity) (by positivity)) (Real.exp_pos _).le)
  have h0 : D 0 * Real.exp (C 0) = y - x := by simp [D, C]
  have h1 : D r * Real.exp (C r) ≤ y - x := by
    have := hanti ⟨le_rfl, hv⟩ hr hr.1
    simp only [h0] at this
    exact this
  rw [← hD r hr, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h1

theorem exists_swallow {κ y x : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ζ) (hx : 0 < x) (hxy : x < y) (hnear : ∀ i, xR i < y → xR i < x)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) {Z : ℝ → ℝ} (hZ : IsPosSol (fun u : ℝ => w u.toNNReal) y t Z)
    (hdead : ¬ Alive (fun u : ℝ => w u.toNNReal) x t) :
    ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ t ∧ (∀ q : ℝ≥0, q < τ → Alive (fun u : ℝ => w u.toNNReal) x q) ∧
      (∀ i, xR i < y → vR i τ = w τ) ∧ Z τ ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..τ, 2 / Z s ^ 2) := by
  obtain ⟨hw0, -, -, hwc, -, hvRc, -, -, hwR, -, -, hiR, -, -, hvReq, -⟩ := h
  have hlt : ∀ {r : ℝ≥0}, r ≤ t → (r : ℝ≥0∞) < ζ := fun hr => (ENNReal.coe_le_coe.2 hr).trans_lt ht
  have hT : (0 : ℝ) ≤ t := t.coe_nonneg
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, hT⟩
  have hto : ∀ {r : ℝ}, r ≤ t → r.toNNReal ≤ t := fun hr => Real.toNNReal_le_iff_le_coe.2 hr
  -- the driver, stopped at `t`
  let W : ℝ → ℝ := fun u => w (min u.toNNReal t)
  have hWc : Continuous W := hwc.comp_continuous (continuous_real_toNNReal.min continuous_const)
    fun u => hlt (min_le_right _ _)
  have hWw : ∀ {r : ℝ}, r ≤ t → W r = w r.toNNReal := fun {r} hr => by
    simp only [W, min_eq_left (hto hr)]
  have hcongr : ∀ (p v : ℝ) (X : ℝ → ℝ), v ≤ t →
      (IsPosSol (fun u : ℝ => w u.toNNReal) p v X ↔ IsPosSol W p v X) := by
    intro p v X hv
    refine and_congr_right fun _ => forall₂_congr fun s hs => ?_
    rw [hWw (hs.2.trans hv)]
  have hZ' : IsPosSol W y t Z := (hcongr y t Z le_rfl).1 hZ
  have hdead' : ¬ Alive W x t := fun ⟨X, hX⟩ => hdead ⟨X, (hcongr x t X le_rfl).2 hX⟩
  have hW0 : W 0 = 0 := by rw [hWw hT, Real.toNNReal_zero, hw0]
  have hcomp : ∀ {f : ℝ≥0 → ℝ}, ContinuousOn f {r : ℝ≥0 | (r : ℝ≥0∞) < ζ} →
      ContinuousOn (fun r : ℝ => f r.toNNReal) (Icc (0 : ℝ) t) := fun hf =>
    hf.comp continuous_real_toNNReal.continuousOn fun r hr => hlt (hto hr.2)
  have hZ0 : ∀ r ∈ Icc (0 : ℝ) t, 0 < Z r := fun r hr => (hZ'.2 r hr).1
  -- the estimates while `x` is alive
  have hgap : ∀ v ∈ Icc (0 : ℝ) t, Alive W x v →
      Z v - cflow W x v ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..v, 2 / Z s ^ 2) := by
    intro v hv ha
    refine manySwallow_gap (ha.isPosSol hWc) (hZ'.mono hv.2) (fun r hr => ?_) v ⟨hv.1, le_rfl⟩
    have h1 := (cflow_lt_and_sub_le hWc ha hxy hv.1 hr).1
    rwa [cflow_eq_of_isPosSol hWc hZ' ⟨hr.1, hr.2.trans hv.2⟩] at h1
  have hbelow : ∀ i, xR i < y → ∀ v ∈ Icc (0 : ℝ) t, Alive W x v →
      vR i v.toNNReal - w v.toNNReal ≤ cflow W x v := by
    intro i hi v hv ha
    have hX := ha.isPosSol hWc
    have hsub : Icc 0 v ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_right hv.2
    have hX0 : ∀ r ∈ Icc 0 v, 0 < cflow W x r := fun r hr => (hX.2 r hr).1
    have h1 : IntervalIntegrable (fun s : ℝ => (vR i s.toNNReal - w s.toNNReal)⁻¹) volume 0 v := by
      have h2 := (hiR v.toNNReal (hlt (hto hv.2)) i).neg
      rw [Real.coe_toNNReal v hv.1] at h2
      refine h2.congr_ae (ae_of_all _ fun s => ?_)
      simp only [Pi.neg_apply, ← inv_neg, neg_sub]
    refine loewner_le (V := W) (f := fun r => vR i r.toNNReal - w r.toNNReal) (g := cflow W x)
      (a := xR i) (b := x) (t := v) (((hcomp (hvRc i)).sub (hcomp hwc)).mono hsub) hX.1 h1 ?_
      (fun r hr => ?_) (fun r hr => ?_) (hnear i hi).le (fun r hr => (hX0 r hr).le)
      (ae_of_all _ fun s hs => (hX0 s (Ioc_subset_Icc_self hs)).ne') v ⟨hv.1, le_rfl⟩
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hv.1]
      exact hX.1.inv₀ fun r hr => (hX0 r hr).ne'
    · have h3 := hvReq r.toNNReal (hlt (hto (hr.2.trans hv.2))) i
      rw [Real.coe_toNNReal r hr.1] at h3
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at h3
      rw [hWw (hr.2.trans hv.2)]
      linarith
    · have h3 := (hX.2 r hr).2
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at h3
      exact h3
  -- times at which `x` is nearly swallowed
  have hseq : ∀ n : ℕ, ∃ v ∈ Icc (0 : ℝ) t, Alive W x v ∧ cflow W x v < 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra hc
    push Not at hc
    refine hdead' (Alive.of_forall_le_cflow hWc (s := 0) (c := 1 / ((n : ℝ) + 1)) ?_ le_rfl
      (by positivity) fun v hv hva => hc v hv hva)
    refine alive_of_forall_lt hWc le_rfl fun s hs => ?_
    have : s = 0 := le_antisymm hs.2 hs.1
    rw [this, hW0]
    exact hx
  choose v hv hva hvc using hseq
  obtain ⟨τ, hτ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hv
  have hlimw : Tendsto (v ∘ φ) atTop (𝓝[Icc (0 : ℝ) t] τ) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hv _⟩
  have hinv : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hEc : ContinuousOn (fun r => (y - x) * Real.exp (-∫ s in (0 : ℝ)..r, 2 / Z s ^ 2)) (Icc (0 : ℝ) t) := by
    have hc2 : ContinuousOn (fun s => 2 / Z s ^ 2) (Icc (0 : ℝ) t) :=
      continuousOn_const.div (hZ'.1.pow 2) fun r hr => (pow_pos (hZ0 r hr) 2).ne'
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s => 2 / Z s ^ 2) (a := 0) (b := (t : ℝ))
      (by rw [uIcc_of_le hT]; exact hc2.integrableOn_Icc)
    rw [uIcc_of_le hT] at h1
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h1.neg)
  have hzτ : Z τ ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..τ, 2 / Z s ^ 2) := by
    have h2 := ((hEc τ hτ).tendsto.comp hlimw).add hinv
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto' ((hZ'.1 τ hτ).tendsto.comp hlimw) h2 fun n => ?_
    have h1 := hgap _ (hv (φ n)) (hva (φ n))
    have h3 := hvc (φ n)
    simp only [Function.comp_apply]
    linarith
  have hDτ : ∀ i, xR i < y → vR i τ.toNNReal - w τ.toNNReal ≤ 0 := by
    intro i hi
    refine le_of_tendsto_of_tendsto' ((((hcomp (hvRc i)).sub (hcomp hwc)) τ hτ).tendsto.comp hlimw) hinv
      fun n => ?_
    exact (hbelow i hi _ (hv (φ n)) (hva (φ n))).trans (hvc (φ n)).le
  have hZ00 : Z 0 = y := by
    have h1 := (hZ'.2 0 h00).2
    rw [intervalIntegral.integral_same, hW0] at h1
    linarith
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h0 => ?_
    rw [← h0, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, hZ00] at hzτ
    linarith
  refine ⟨τ.toNNReal, Real.toNNReal_pos.2 hτ0, hto hτ.2, fun q hq => ?_, fun i hi => ?_, ?_⟩
  · have hq' : (q : ℝ) < τ := Real.lt_toNNReal_iff_coe_lt.1 hq
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_nhds hq')).exists
    obtain ⟨X, hX⟩ := (hva (φ n)).mono (show (q : ℝ) ≤ v (φ n) from hn.le)
    exact ⟨X, (hcongr x q X (hq'.le.trans hτ.2)).2 hX⟩
  · have h1 := hDτ i hi
    have h2 := hwR τ.toNNReal (hlt (hto hτ.2)) i
    linarith
  · rw [Real.coe_toNNReal τ hτ.1]
    exact hzτ

end IGBlueprint.Lib.BoundaryPoint.Many
