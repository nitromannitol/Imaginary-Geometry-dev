import IGBlueprint.Lib.N27_4FinNest
import IGBlueprint.Lib.N27_4FinGate

/-!
# Node 27.4: the turn of a wedge and the inverse clocks

`Wedge.turn`: the global two-point lift of a wedge, normalised by the lift of the derivative, reads
the principal arguments from the real root of the incoming line. `Rides.back`: the inverse clock of
a passage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint
open QuantumZipper (Hbar)

variable {e : Side} {Γ Δ : ℝ≥0 → ℂ} {s₁ t₁ : ℝ≥0} {xb : ℝ} {W : ℂ → ℂ} {α : ℂ → ℝ}

theorem Wedge.turn (h : Wedge e Γ Δ xb W α s₁ t₁) (hm : Γ s₁ = Δ t₁) (hΔ0 : Δ 0 = xb) (ht : 0 < t₁) :
    ∃ (L : ℂ → ℂ → ℝ) (Y : ℝ), 0 < Y ∧ W ((e.sign * Y : ℝ) : ℂ) = xb ∧ PairLift Hbar W L ∧
      (∀ z ∈ QuantumZipper.H, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) ∧
      L ((e.sign * Y : ℝ) : ℂ) 0 =
        (W 0 - W ((e.sign * Y : ℝ) : ℂ)).arg - (0 - ((e.sign * Y : ℝ) : ℂ)).arg := by
  obtain ⟨V, hV0, hV⟩ := h.clock
  have ht' : (0 : ℝ) < t₁ := ht
  set Y := V.symm t₁ with hY
  have hYp : 0 < Y := by rw [hY, OrderIso.lt_symm_apply, hV0]; exact ht'
  have hVY : V Y = t₁ := by rw [hY, OrderIso.apply_symm_apply]
  have hWY : W ((e.sign * Y : ℝ) : ℂ) = xb := by
    rw [hV, hVY, rim_pos hm ht'.le, back_ge hΔ0 le_rfl, sub_self, mul_zero, add_zero]
  have hfar : ∀ t : ℝ, Y < t → W ((e.sign * t : ℝ) : ℂ) = ((xb + e.sign * (V t - t₁) : ℝ) : ℂ) := by
    intro t htY
    have h1 : (t₁ : ℝ) < V t := by rw [← hVY]; exact V.strictMono htY
    rw [hV, rim_pos hm (ht'.trans h1).le, back_ge hΔ0 h1.le]
  obtain ⟨R, hR⟩ := h.tame (π / 2) (by positivity)
  set t := max R Y + 1 with htdef
  have htR : R < t := (le_max_left _ _).trans_lt (lt_add_one _)
  have htY : Y < t := (le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨h1, h2⟩ := hR t htR
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.mem_nhdsWithin_iff.1 h2
  obtain ⟨L, hL, hd, h0⟩ := exists_turn h.plate.cont h.plate.hol (bank_inj h.bank) h.plate.lift
    (y₀ := e.sign * t) (lt_min hρ₁ hρ₂)
    (fun z hz hzb => h2 ⟨ball_subset_ball (min_le_right _ _) hzb, hz⟩)
    fun x hx => h1 (by rw [Real.dist_eq]; exact hx.trans_le (min_le_left _ _))
  refine ⟨L, Y, hYp, hWY, hL, hd, ?_⟩
  set ρ := min ρ₁ ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hρ₂
  have hne : e.sign * t ≠ e.sign * t + ρ / 2 := by linarith [half_pos hρ0 |>.ne'] 
  have h0' := h0 (e.sign * t) (e.sign * t + ρ / 2) (by simpa using hρ0)
    (by rw [add_sub_cancel_left, abs_of_pos (half_pos hρ0)]; linarith) hne
  refine turn_far h.plate.cont (bank_inj h.bank) h.plate.maps hL (x := e.sign * t)
    (x' := e.sign * t + ρ / 2) (Y := e.sign * Y) ?_ ?_ ?_ h0' hne ?_ ?_ 0
    (by simpa using real_mem_Hbar 0) ?_
  · exact h1 (by simpa using hρ₁)
  · refine h1 ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hρ0)]
    linarith [min_le_left ρ₁ ρ₂]
  · rw [hWY, Complex.ofReal_im]
  · exact fun h => htY.ne (mul_left_cancel₀ (side_ne e) h)
  · have h3 : (0 : ℝ) < (V t - t₁) / (t - Y) :=
      div_pos (by rw [← hVY]; exact sub_pos.2 (V.strictMono htY)) (sub_pos.2 htY)
    have h4 : quot W ((e.sign * Y : ℝ) : ℂ) ((e.sign * t : ℝ) : ℂ) = (((V t - t₁) / (t - Y) : ℝ) : ℂ) := by
      unfold quot
      rw [hWY, hfar t htY, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div]
      congr 1
      rw [add_sub_cancel_left, ← mul_sub, mul_div_mul_left _ _ (side_ne e)]
    rw [h4, Complex.ofReal_re]
    exact h3
  · exact fun h => (mul_ne_zero (side_ne e) hYp.ne') (Complex.ofReal_eq_zero.1 h.symm)

/-- The inverse clock of a passage. -/
theorem Rides.back {a : Passage} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : Rides a Γ ζ τ) :
    ∃ u : ℝ≥0 → ℝ, (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → u t ∈ Ico (0 : ℝ) 1 ∧ τ (u t) = t) ∧
      (∀ v ∈ Ico (0 : ℝ) 1, u (τ v) = v) ∧
      (∀ s t : ℝ≥0, (t : ℝ≥0∞) < ζ → (s < t → u s < u t) ∧ (s ≤ t → u s ≤ u t)) ∧
      ContinuousOn u {t | (t : ℝ≥0∞) < ζ} := by
  classical
  choose! u hu hu' using h.surj
  have h1 : ∀ v ∈ Ico (0 : ℝ) 1, u (τ v) = v := fun v hv =>
    h.mono.injOn (hu _ (h.lt v hv)) hv (hu' _ (h.lt v hv))
  have h2 : ∀ s t : ℝ≥0, (t : ℝ≥0∞) < ζ → s < t → u s < u t := fun s t ht hst => by
    have hs : (s : ℝ≥0∞) < ζ := (ENNReal.coe_lt_coe.2 hst).trans ht
    rw [← h.mono.lt_iff_lt (hu s hs) (hu t ht), hu' s hs, hu' t ht]
    exact hst
  refine ⟨u, fun t ht => ⟨hu t ht, hu' t ht⟩, h1, fun s t ht => ⟨h2 s t ht, fun hst => ?_⟩, ?_⟩
  · rcases hst.eq_or_lt with rfl | h3
    · exact le_rfl
    · exact (h2 s t ht h3).le
  · have hO : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} := isOpen_Iio.preimage ENNReal.continuous_coe
    have hm : StrictMonoOn u {t | (t : ℝ≥0∞) < ζ} := fun s _ t ht hst => h2 s t ht hst
    intro t ht
    have hsurj : u '' {t | (t : ℝ≥0∞) < ζ} = Ico 0 1 := by
      ext v
      constructor
      · rintro ⟨t, ht, rfl⟩; exact hu t ht
      · exact fun hv => ⟨τ v, h.lt v hv, h1 v hv⟩
    let E : ({t : ℝ≥0 | (t : ℝ≥0∞) < ζ} : Set ℝ≥0) ≃o (u '' {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} : Set ℝ) :=
      hm.orderIso _ _
    have : OrdConnected {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} :=
      ⟨fun x _ y hy z hz => (ENNReal.coe_le_coe.2 hz.2).trans_lt hy⟩
    have : OrdConnected (u '' {t : ℝ≥0 | (t : ℝ≥0∞) < ζ}) := by rw [hsurj]; infer_instance
    have h3 : Continuous fun x : {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} => u x :=
      continuous_subtype_val.comp E.continuous
    exact (continuousOn_iff_continuous_domRestrict.2 h3) t ht

end IGBlueprint.Lib.N27_4Fin
