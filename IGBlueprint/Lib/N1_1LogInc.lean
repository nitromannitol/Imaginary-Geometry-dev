import IGBlueprint.Lib.N1_1TailClock

/-!
# Node 1.1, step 4(b), item 2: the log-gap of the tail is the increment of the log-gap

With the stage driver of the tail `d` the shifted, scaled driver of `c` after the capacity `T`
(`hWd`) and the mark of `d` started at `v = X_T / α`:
* `sT_strictMono`: the s-clock is strictly increasing while finite (its density `1 / X²` is positive);
* `sInvT_sT`: `T` is the first passage of the s-clock at its own value `σ₀ = sT_c(T)`;
* **`sInvT_tail`**: `sInvT_d(σ) = (sInvT_c(σ₀ + σ) − T) / α²`;
* **`logGap_tail`**: `logGap_d(σ) = logGap_c(σ₀ + σ) − logGap_c(σ₀)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

theorem sDen_ne_zero (E : Set Curve) (x : ℝ) (c : Curve) (t : ℝ) : sDen E x c t ≠ 0 :=
  ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top

/-- The s-clock over `[T₁, T₂)` adds. -/
theorem sT_add {E : Set Curve} {x : ℝ} {c : Curve} {T₁ T₂ : ℝ} (h0 : 0 ≤ T₁) (h12 : T₁ ≤ T₂) :
    sT E x c T₂ = sT E x c T₁ + ∫⁻ t in Ico T₁ T₂, sDen E x c t := by
  unfold sT
  rw [← lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same), Ico_union_Ico_eq_Ico h0 h12]

/-- **The s-clock is strictly increasing while finite.** -/
theorem sT_lt {E : Set Curve} {x : ℝ} {c : Curve} {T₁ T₂ : ℝ} (h0 : 0 ≤ T₁) (h12 : T₁ < T₂)
    (hfin : sT E x c T₁ ≠ ⊤) : sT E x c T₁ < sT E x c T₂ := by
  rw [sT_add h0 h12.le]
  refine ENNReal.lt_add_right hfin ((setLIntegral_pos_iff (measurable_sDen E x c)).2 ?_).ne'
  have hs : Function.support (sDen E x c) = univ :=
    eq_univ_of_forall fun t => sDen_ne_zero E x c t
  rw [hs, univ_inter, Real.volume_Ico]
  exact ENNReal.ofReal_pos.2 (by linarith)

/-- **`T` is the first passage of the s-clock at its own value.** -/
theorem sInvT_sT {E : Set Curve} {x : ℝ} {c : Curve} {T : ℝ} (hT : 0 ≤ T)
    (hfin : sT E x c T ≠ ⊤) : sInvT E x c (sT E x c T) = T := by
  unfold sInvT
  refine IsLeast.csInf_eq ⟨⟨hT, le_rfl⟩, fun T' hT' => ?_⟩
  by_contra hlt
  push Not at hlt
  exact absurd hT'.2 (not_le.2 (sT_lt hT'.1 hlt (ne_top_of_le_ne_top hfin
    (sT_mono E x c hlt.le))))

theorem sInvT_nonneg (E : Set Curve) (x : ℝ) (c : Curve) (σ : ℝ≥0∞) : 0 ≤ sInvT E x c σ :=
  Real.sInf_nonneg fun _ h => h.1

section Tail

variable {E : Set Curve} {c d : Curve} {x T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
  (hWd : ∀ s : ℝ, 0 ≤ s →
    WE E d s.toNNReal = shiftScale (fun r : ℝ => WE E c r.toNNReal) T α s)
include hT hα hWd

/-- **The first passages of the tail's s-clock.** -/
theorem sInvT_tail (hfin : sT E x c T ≠ ⊤) {σ : ℝ≥0∞}
    (hreach : ∃ T', 0 ≤ T' ∧ sT E x c T + σ ≤ sT E x c T') :
    sInvT E x c (sT E x c T + σ) =
      T + α ^ 2 * sInvT E ((VE E x c T.toNNReal - WE E c T.toNNReal) / α) d σ := by
  set v := (VE E x c T.toNNReal - WE E c T.toNNReal) / α with hvdef
  have hα2 : 0 < α ^ 2 := pow_pos hα 2
  set Sd := {S : ℝ | 0 ≤ S ∧ σ ≤ sT E v d S} with hSd
  set Sc := {T' : ℝ | 0 ≤ T' ∧ sT E x c T + σ ≤ sT E x c T'} with hSc
  have himg : Sc = (fun S => T + α ^ 2 * S) '' Sd := by
    ext T'
    constructor
    · rintro ⟨hT'0, hle⟩
      have hTT' : T ≤ T' := by
        by_contra hlt
        push Not at hlt
        have h1 := sT_lt hT'0 hlt (ne_top_of_le_ne_top hfin (sT_mono E x c hlt.le))
        have h2 : sT E x c T ≤ sT E x c T + σ := le_self_add
        exact absurd (h2.trans hle) (not_le.2 h1)
      have hS0 : 0 ≤ (T' - T) / α ^ 2 := div_nonneg (by linarith) hα2.le
      have hT'e : T + α ^ 2 * ((T' - T) / α ^ 2) = T' := by field_simp; ring
      refine ⟨(T' - T) / α ^ 2, ⟨hS0, ?_⟩, hT'e⟩
      have h := sT_tail hT hα hWd (x := x) hS0
      rw [hT'e] at h
      rw [← h] at hle
      exact (ENNReal.add_le_add_iff_left hfin).1 hle
    · rintro ⟨S, ⟨hS0, hle⟩, rfl⟩
      refine ⟨by positivity, ?_⟩
      rw [← sT_tail hT hα hWd (x := x) hS0]
      exact add_le_add_right hle _
  have hne : Sd.Nonempty := by
    obtain ⟨T', hT'0, hle⟩ := hreach
    have : T' ∈ Sc := ⟨hT'0, hle⟩
    rw [himg] at this
    obtain ⟨S, hS, -⟩ := this
    exact ⟨S, hS⟩
  have hbdd : BddBelow Sd := ⟨0, fun _ h => h.1⟩
  have hmono : Monotone fun S : ℝ => T + α ^ 2 * S := fun a b h => by
    have := mul_le_mul_of_nonneg_left h hα2.le
    linarith
  have hcont : ContinuousAt (fun S : ℝ => T + α ^ 2 * S) (sInf Sd) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
  show sInf Sc = T + α ^ 2 * sInf Sd
  rw [himg]
  exact (hmono.map_csInf_of_continuousAt hcont hne hbdd).symm

/-- **The log-gap of the tail is the increment of the log-gap** at the s-time `σ₀ = sT_c(T)`. -/
theorem logGap_tail (hx : 0 < x) (hfin : sT E x c T ≠ ⊤) (hX : 0 < gapR E x c T) {σ : ℝ≥0∞}
    (hreach : ∃ T', 0 ≤ T' ∧ sT E x c T + σ ≤ sT E x c T')
    (hg : gapR E x c (sInvT E x c (sT E x c T + σ)) ≠ 0) :
    logGap E ((VE E x c T.toNNReal - WE E c T.toNNReal) / α) d σ =
      logGap E x c (sT E x c T + σ) - logGap E x c (sT E x c T) := by
  set v := (VE E x c T.toNNReal - WE E c T.toNNReal) / α with hvdef
  have hvX : v = gapR E x c T / α := rfl
  have hS0 := sInvT_nonneg E v d σ
  have hpass := sInvT_tail hT hα hWd hfin hreach
  unfold logGap
  rw [gapR_tail hT hα hWd hS0, ← hpass, sInvT_sT hT hfin, hvX, abs_div, abs_of_pos hα,
    abs_of_pos hX]
  set g := |gapR E x c (sInvT E x c (sT E x c T + σ))| with hgdef
  have hg0 : g ≠ 0 := abs_ne_zero.2 hg
  rw [← Real.log_div (div_ne_zero hg0 hx.ne') (div_ne_zero hX.ne' hx.ne')]
  congr 1
  field_simp

end Tail

end IGBlueprint.Lib.N1_1
