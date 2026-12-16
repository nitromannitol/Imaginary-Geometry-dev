import IGBlueprint.Lib.BesselHit
import InteractingSLE.Foundations.SLE.SpaceFilling.SwallowBessel

/-!
# Recurrence of Bessel processes of dimension in `(1, 2)`

Input (2b) of node 6.2 (card 0141): a Bessel process of drift `0 < c < 1/2` from `0` returns to
`0` at a positive time almost surely (`ae_exists_zero`), hence at arbitrarily small times
(`ae_zero_early_final`, with `BesselHit.ae_zero_early_of_rec`).

Route:
* `IsBesselPath.shift`: a Bessel path restarted at time `s₀` is a Bessel path from `X s₀`, driven by
  the increments of the driving path after `s₀`;
* `isForwardSol_of_bessel`: `√(2/c)` times a positive Bessel path is a real solution of the forward
  Loewner flow driven by `-√(2/c) b`;
* Leo's `ae_exists_not_alive` (real points are swallowed for `κ = 2/c > 4`) then forces a zero of the
  Bessel path from any level `x > 0` (`ae_exists_zero_of_pos`);
* comparison (`IsBesselPath.le`) of the restarted path with the path from a level above `X 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace IGBlueprint.Lib.BesselRec

open InteractingSLE.Bessel

/-! ## Restarting a Bessel path -/

theorem toNNReal_add_coe {s : ℝ} (hs : 0 ≤ s) (s₀ : ℝ≥0) : (s + s₀).toNNReal = s₀ + s.toNNReal := by
  rw [Real.toNNReal_add hs s₀.coe_nonneg, Real.toNNReal_coe, add_comm]

theorem IsBesselPath.shift {c x : ℝ} {b X : ℝ≥0 → ℝ} (h : IsBesselPath c x b X) (s₀ : ℝ≥0) :
    IsBesselPath c (X s₀) (fun u => b (s₀ + u) - b s₀) (fun u => X (s₀ + u)) := by
  have hle : ∀ t : ℝ≥0, (s₀ : ℝ) ≤ ((s₀ + t : ℝ≥0) : ℝ) := fun t => NNReal.coe_le_coe.2 le_self_add
  refine ⟨h.1.comp (continuous_const.add continuous_id), fun t => h.2.1 _, ?_, fun t => ?_,
    fun t => ?_⟩
  · have hsub : {s : ℝ | 0 ≤ s ∧ X (s₀ + s.toNNReal) = 0} ⊆
        (fun s => s + (s₀ : ℝ)) ⁻¹' {s : ℝ | 0 ≤ s ∧ X s.toNNReal = 0} := by
      rintro s ⟨hs, hz⟩
      refine ⟨by positivity, ?_⟩
      show X (s + s₀).toNNReal = 0
      rw [toNNReal_add_coe hs]
      exact hz
    refine measure_mono_null hsub ?_
    rw [measure_preimage_add_right]
    exact h.2.2.1
  · have h1 := ((h.2.2.2.1 (s₀ + t)).mono_set (by
      rw [uIcc_of_le (hle t), uIcc_of_le (s₀ + t).coe_nonneg]
      exact Icc_subset_Icc s₀.coe_nonneg le_rfl)).comp_add_right (s₀ : ℝ)
    rw [sub_self, NNReal.coe_add, add_sub_cancel_left] at h1
    refine intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 h1).congr_fun (fun u hu => ?_)
      measurableSet_uIoc)
    rw [uIoc_of_le t.coe_nonneg] at hu
    show (X (u + s₀).toNNReal)⁻¹ = (X (s₀ + u.toNNReal))⁻¹
    rw [toNNReal_add_coe hu.1.le]
  · have hint := h.intervalIntegrable_div (s₀ + t)
    have h1 : IntervalIntegrable (fun s : ℝ => c / X s.toNNReal) volume 0 (s₀ : ℝ) :=
      hint.mono_set (by
        rw [uIcc_of_le s₀.coe_nonneg, uIcc_of_le (s₀ + t).coe_nonneg]
        exact Icc_subset_Icc le_rfl (hle t))
    have h2 : IntervalIntegrable (fun s : ℝ => c / X s.toNNReal) volume (s₀ : ℝ)
        ((s₀ + t : ℝ≥0) : ℝ) :=
      hint.mono_set (by
        rw [uIcc_of_le (hle t), uIcc_of_le (s₀ + t).coe_nonneg]
        exact Icc_subset_Icc s₀.coe_nonneg le_rfl)
    have hsub : ∫ u in (0 : ℝ)..(t : ℝ), c / X (s₀ + u.toNNReal) =
        ∫ u in (s₀ : ℝ)..((s₀ + t : ℝ≥0) : ℝ), c / X u.toNNReal := by
      have e1 : ∫ u in (0 : ℝ)..(t : ℝ), c / X (s₀ + u.toNNReal) =
          ∫ u in (0 : ℝ)..(t : ℝ), (fun s : ℝ => c / X s.toNNReal) (u + s₀) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le t.coe_nonneg] at hu
        show c / X (s₀ + u.toNNReal) = c / X (u + s₀).toNNReal
        rw [toNNReal_add_coe hu.1]
      rw [e1, intervalIntegral.integral_comp_add_right (fun s : ℝ => c / X s.toNNReal) (s₀ : ℝ),
        zero_add, NNReal.coe_add, add_comm (t : ℝ)]
    show X (s₀ + t) = X s₀ + (b (s₀ + t) - b s₀) +
      ∫ u in (0 : ℝ)..(t : ℝ), c / X (s₀ + u.toNNReal)
    rw [hsub, h.2.2.2.2 (s₀ + t), h.2.2.2.2 s₀,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring

/-! ## A positive Bessel path is a real forward Loewner flow -/

theorem two_div_eq {c σ : ℝ} (hc : 0 < c) (hσ2 : σ * σ = 2 / c) (y : ℝ) :
    2 / (σ * y) = σ * (c / y) := by
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hσ2
    exact (div_pos two_pos hc).ne' hσ2.symm
  rcases eq_or_ne y 0 with hy | hy
  · simp [hy]
  · rw [div_eq_iff (mul_ne_zero hσ0 hy),
      show σ * (c / y) * (σ * y) = (σ * σ) * c * (y / y) by ring, hσ2, div_self hy, mul_one,
      div_mul_cancel₀ 2 hc.ne']

/-- `√(2/c)` times a Bessel path that is positive on `[0, n]` solves the forward Loewner flow
driven by `-√(2/c) b` on `[0, n]`. -/
theorem isForwardSol_of_bessel {c x : ℝ} {b Y : ℝ≥0 → ℝ} (hc : 0 < c) (h : IsBesselPath c x b Y)
    {n : ℝ} (hpos : ∀ r ∈ Icc (0 : ℝ) n, 0 < Y r.toNNReal) :
    QuantumZipper.IsForwardSol (fun r => √(2 / c) * -(b r.toNNReal)) ((√(2 / c) * x : ℝ) : ℂ) n
      (fun r => ((√(2 / c) * Y r.toNNReal : ℝ) : ℂ)) := by
  set σ := √(2 / c) with hσdef
  have hσ2 : σ * σ = 2 / c := Real.mul_self_sqrt (div_pos two_pos hc).le
  have hσ : 0 < σ := Real.sqrt_pos.2 (div_pos two_pos hc)
  refine ⟨(Complex.continuous_ofReal.comp (continuous_const.mul h.continuous_real)).continuousOn,
    fun t ht => ⟨?_, ?_⟩⟩
  · exact Complex.ofReal_ne_zero.2 (mul_pos hσ (hpos t ht)).ne'
  · have hI : ∫ s in (0 : ℝ)..t, (2 : ℂ) / ((σ * Y s.toNNReal : ℝ) : ℂ) =
        ((σ * ∫ s in (0 : ℝ)..t, c / Y s.toNNReal : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s _ => ?_
      show (2 : ℂ) / ((σ * Y s.toNNReal : ℝ) : ℂ) = ((σ * (c / Y s.toNNReal) : ℝ) : ℂ)
      rw [← two_div_eq hc hσ2]
      push_cast
      ring
    rw [hI]
    show ((σ * Y t.toNNReal : ℝ) : ℂ) = ((σ * x : ℝ) : ℂ) - ((σ * -(b t.toNNReal) : ℝ) : ℂ) +
      ((σ * ∫ s in (0 : ℝ)..t, c / Y s.toNNReal : ℝ) : ℂ)
    rw [h.2.2.2.2 t.toNNReal, Real.coe_toNNReal t ht.1]
    push_cast
    ring

/-! ## A Bessel path from a positive level returns to `0` -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {c : ℝ}

theorem four_lt_two_div {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) : 4 < 2 / c := by
  rw [lt_div_iff₀ hc]
  linarith

/-- **Recurrence from a positive level**: for `0 < c < 1/2` and `x > 0`, the Bessel process of drift
`c` from `x` vanishes at some positive time, almost surely. -/
theorem ae_exists_zero_of_pos (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (hB0 : ∀ ω, B 0 ω = 0) (hc : 0 < c) (hc2 : c < 1 / 2)
    {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, 0 < t ∧ besselProc c x B t ω = 0 := by
  have hBr : IsBrownianReal B P := ⟨hB, ae_of_all _ hBc⟩
  have hσ : 0 < √(2 / c) := Real.sqrt_pos.2 (div_pos two_pos hc)
  have hleo := InteractingSLE.ae_exists_not_alive hBr.neg (fun r => (hBm r).neg)
    (fun ω => (hBc ω).neg) (fun ω => by simp [hB0 ω]) (four_lt_two_div hc hc2)
    (mul_pos hσ hx)
  filter_upwards [hleo, ae_isBesselPath hB hBc hBm hc hx.le] with ω ⟨n, hn⟩ hX
  by_contra hno
  push_neg at hno
  apply hn
  refine ⟨_, isForwardSol_of_bessel hc hX (n := (n : ℝ)) fun r _ => ?_⟩
  rcases eq_zero_or_pos r.toNNReal with h0 | h0
  · have h00 : besselProc c x B 0 ω = x + B 0 ω +
        ∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ), c / besselProc c x B s.toNNReal ω := hX.2.2.2.2 0
    rw [h0, h00]
    simp [hB0 ω, hx]
  · exact lt_of_le_of_ne (hX.2.1 _) (hno _ h0).symm

/-! ## Recurrence from `0` -/

/-- The increments of `B` after time `1`. -/
def shiftBM (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := fun u ω => B (1 + u) ω - B 1 ω

/-- **Recurrence (input (2b))**: for `0 < c < 1/2` the Bessel process of drift `c` from `0` vanishes
at some positive time, almost surely. -/
theorem ae_exists_zero (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, 0 < t ∧ besselProc c 0 B t ω = 0 := by
  have hB' : IsPreBrownianReal (shiftBM B) P := hB.shift 1
  have hBc' : ∀ ω, Continuous (shiftBM B · ω) := fun ω =>
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hBm' : ∀ r, Measurable (shiftBM B r) := fun r => (hBm _).sub (hBm _)
  have hB0' : ∀ ω, shiftBM B 0 ω = 0 := fun ω => by simp [shiftBM]
  have hm : ∀ᵐ ω ∂P, ∀ m : ℕ,
      IsBesselPath c ((m : ℝ) + 1) (fun t => shiftBM B t ω)
        (fun t => besselProc c ((m : ℝ) + 1) (shiftBM B) t ω) ∧
      ∃ t : ℝ≥0, 0 < t ∧ besselProc c ((m : ℝ) + 1) (shiftBM B) t ω = 0 := by
    refine ae_all_iff.2 fun m => ?_
    filter_upwards [ae_isBesselPath hB' hBc' hBm' hc (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
      ae_exists_zero_of_pos hB' hBc' hBm' hB0' hc hc2 (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hm, ae_isBesselPath hB hBc hBm hc le_rfl] with ω hmω hX
  obtain ⟨m, hmx⟩ := exists_nat_ge (besselProc c 0 B 1 ω)
  obtain ⟨hY', u, hu, hzu⟩ := hmω m
  have hY := IsBesselPath.shift hX 1
  have hle := hY.le hc le_rfl (by linarith) hY' u
  refine ⟨1 + u, by positivity, le_antisymm ?_ (hX.2.1 _)⟩
  have : besselProc c 0 B (1 + u) ω ≤ besselProc c ((m : ℝ) + 1) (shiftBM B) u ω := hle
  rw [hzu] at this
  exact this

/-- **(2b)**: for `0 < c < 1/2` the Bessel process of drift `c` from `0` vanishes at arbitrarily
small positive times, almost surely. -/
theorem ae_zero_early_final (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ besselProc c 0 B t ω = 0 :=
  BesselHit.ae_zero_early_of_rec hB hBc hBm hc (ae_exists_zero hB hBc hBm hc hc2)

end IGBlueprint.Lib.BesselRec
