import IGBlueprint.Lib.RadSewC
import IGBlueprint.Lib.RadWinC

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.RadSew

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW

/-! # Windows cover compact intervals: a deterministic criterion for `Radial.valid`

`WinTraced W s T x`: every Schramm–Wilson window of the driver after time `s`, on `[0, T]`, with
pole started at `x` and chordal driver started at `0`, has a continuous chordal trace up to its
chordal horizon. If this holds for all rational `s ≥ 0`, `T > 0` and `x`, the radial chain of a
continuous driver is generated at every time with a continuous tip (`generated_of_traced`), and
a radial path with infinite lifetime is valid (`valid_of_traced`).

The proof covers `[0, t]` by consecutive windows of one rational length `τ`: with the pole started
at a rational point near the antipode of the driver, the pole stays at clearance (speed of the
clamped pole at most `2`, driver oscillation at most `π/8` over `τ` by uniform continuity), so the
window exists by `pole_of_clamp` and `exists_window`; each window is generated
(`IsWindow.diskGenerated_of_window`) and the windows are sewn (`diskGenerated_add`,
`continuousOn_tip_add`). -/

/-- Every window after time `s` on `[0, T]` with pole started at `x` has a continuous chordal
trace. -/
def WinTraced (W : Angle) (s : ℝ≥0) (T x : ℝ) : Prop :=
  ∀ θ A C u : ℝ → ℝ, θ 0 = x → IsWindow (shiftW W s) T θ A C u →
    chordDriver A C θ (shiftW W s) u T 0 = 0 →
    ∃ η : ℝ → ℂ, InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ (shiftW W s) u T) (u T) η ∧
      ContinuousOn η (Icc 0 (u T))

theorem sin_ge_half {d : ℝ} (hd : |d - π| < 3 * π / 8) : 1 / 2 ≤ Real.sin (d / 2) := by
  have e : Real.sin (d / 2) = Real.cos (π / 2 - d / 2) := (Real.cos_pi_div_two_sub _).symm
  rw [e]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := π / 2 - d / 2)
  have h2 := abs_lt.1 hd
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hy : (π / 2 - d / 2) ^ 2 < (3 * π / 16) ^ 2 := by
    have ha : -(3 * π / 16) < π / 2 - d / 2 := by linarith
    have hb : π / 2 - d / 2 < 3 * π / 16 := by linarith
    nlinarith
  nlinarith

variable {W : Angle} (hW : Continuous W)
include hW

theorem continuous_toNNReal_comp : Continuous fun r : ℝ => W r.toNNReal :=
  hW.comp continuous_real_toNNReal

/-- One window after a rational time `s`, of rational length `τ`, along which the driver moves less
than `π/8`. -/
theorem window_step (htr : ∀ s T x : ℚ, 0 ≤ s → 0 < T → WinTraced W (s : ℝ).toNNReal T x)
    {s τ : ℚ} (hs : 0 ≤ s) (hτ : 0 < τ) (hτ2 : (τ : ℝ) ≤ π / 16)
    (hcl : ∀ r ∈ Icc (0 : ℝ) τ,
      |W ((s : ℝ).toNNReal + r.toNNReal) - W (s : ℝ).toNNReal| < π / 8) :
    (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ τ → diskGenerated (shiftW W (s : ℝ).toNNReal) ρ) ∧
      ContinuousOn (radialTip (shiftW W (s : ℝ).toNNReal)) {t : ℝ≥0 | (t : ℝ) ≤ τ} := by
  set s' : ℝ≥0 := (s : ℝ).toNNReal
  set W' := shiftW W s'
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hW'c : ContinuousOn (fun r : ℝ => W' r.toNNReal) (Icc 0 (τ : ℝ)) :=
    (continuous_toNNReal_comp (continuous_shiftW hW s')).continuousOn
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show W s' - π - π / 8 < W s' - π + π / 8 by
    linarith [Real.pi_pos])
  have hx : |(x : ℝ) - (W s' - π)| < π / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hτ0.le hW'c hk (x : ℝ)
  -- the clamped pole moves at speed at most `2`
  have hθb : ∀ r ∈ Icc (0 : ℝ) τ, |θ r - x| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) τ, 1 / 2 ≤ Real.sin ((W' r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := hcl r hr
    have h2 := hθb r hr
    have e : W' r.toNNReal - θ r - π =
        (W (s' + r.toNNReal) - W s') + ((W s' - π) - x) + (x - θ r) := by
      simp only [W', shiftW]; ring
    rw [e]
    calc |(W (s' + r.toNNReal) - W s') + ((W s' - π) - x) + (x - θ r)|
        ≤ |W (s' + r.toNNReal) - W s'| + |(W s' - π) - x| + |x - θ r| := abs_add_three _ _ _
      _ < π / 8 + π / 8 + π / 8 := by
          rw [abs_sub_comm ((W s' - π)) x, abs_sub_comm (x : ℝ) (θ r)]
          linarith
      _ = 3 * π / 8 := by ring
  have hpole := pole_of_clamp (W := W') hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) τ, Real.sin ((θ r - W' r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W' r.toNNReal) / 2 = -((W' r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  obtain ⟨A, C, u, hwin, hA0, hC0⟩ :=
    exists_window hτ0.le hW'c hpole hsep (one_pos) (-(zc θ W' 0))
  have hc0 : chordDriver A C θ W' u τ 0 = 0 := by
    rw [hwin.chordDriver_zero, wch, hA0, hC0]; ring
  obtain ⟨η, hη, hηc⟩ := htr s τ x hs hτ θ A C u hθ0 hwin hc0
  exact ⟨fun ρ hρ => hwin.diskGenerated_of_window hc0 hη hηc hτ0 hρ,
    hwin.continuousOn_radialTip hc0 hη hηc⟩

theorem shiftW_zero : shiftW W 0 = W := funext fun r => by simp [shiftW]

/-- **Generation at every time from traced windows.** -/
theorem generated_of_traced (htr : ∀ s T x : ℚ, 0 ≤ s → 0 < T → WinTraced W (s : ℝ).toNNReal T x)
    (t : ℝ≥0) : diskGenerated W t ∧ ContinuousOn (radialTip W) (Icc 0 t) := by
  set g : ℝ → ℝ := fun r => W r.toNNReal
  have hg : Continuous g := continuous_toNNReal_comp hW
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := t + 2)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (π / 8) (by positivity)
  obtain ⟨τ, hτ1, hτ2⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (min 1 (π / 16)) by
    positivity)
  have hτ0 : (0 : ℚ) < τ := by exact_mod_cast hτ1
  have hτδ : (τ : ℝ) < δ := hτ2.trans_le (min_le_left _ _)
  have hτ1' : (τ : ℝ) ≤ 1 := hτ2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτπ : (τ : ℝ) ≤ π / 16 := hτ2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- one window after each grid time below `t + 1`
  have hstep : ∀ n : ℕ, ((n * τ : ℚ) : ℝ) ≤ t + 1 →
      (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ τ → diskGenerated (shiftW W ((n * τ : ℚ) : ℝ).toNNReal) ρ) ∧
      ContinuousOn (radialTip (shiftW W ((n * τ : ℚ) : ℝ).toNNReal))
        {t : ℝ≥0 | (t : ℝ) ≤ τ} := by
    intro n hn
    have hs : (0 : ℚ) ≤ n * τ := by positivity
    have hs' : (0 : ℝ) ≤ ((n * τ : ℚ) : ℝ) := by exact_mod_cast hs
    refine window_step hW htr hs hτ0 hτπ fun r hr => ?_
    have h1 : ((n * τ : ℚ) : ℝ) ∈ Icc (0 : ℝ) (t + 2) := ⟨hs', by linarith⟩
    have h2 : ((n * τ : ℚ) : ℝ) + r ∈ Icc (0 : ℝ) (t + 2) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have := hδc _ h2 _ h1 (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1]; linarith [hr.2])
    rw [Real.dist_eq] at this
    have e : (((n * τ : ℚ) : ℝ) + r).toNNReal = ((n * τ : ℚ) : ℝ).toNNReal + r.toNNReal :=
      Real.toNNReal_add hs' hr.1
    simpa only [g, e] using this
  -- induction along the grid
  have key : ∀ n : ℕ, ((n * τ : ℚ) : ℝ) ≤ t + 1 →
      (∀ t' : ℝ≥0, (t' : ℝ) ≤ ((n * τ : ℚ) : ℝ) → diskGenerated W t') ∧
      ContinuousOn (radialTip W) {t' : ℝ≥0 | (t' : ℝ) ≤ ((n * τ : ℚ) : ℝ)} := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 := hstep 0 (by simp; positivity)
      simp only [Nat.cast_zero, zero_mul, Rat.cast_zero, Real.toNNReal_zero,
        shiftW_zero hW] at h0
      refine ⟨fun t' ht' => h0.1 t' (ht'.trans (by simp; positivity)), ?_⟩
      refine Set.Subsingleton.continuousOn ?_ _
      intro a ha b hb
      have ha' : (a : ℝ) ≤ 0 := by simpa using ha
      have hb' : (b : ℝ) ≤ 0 := by simpa using hb
      exact NNReal.coe_injective (by linarith [a.coe_nonneg, b.coe_nonneg])
    | succ n ih =>
      intro hn
      have hle : ((n * τ : ℚ) : ℝ) ≤ ((((n + 1 : ℕ) : ℚ) * τ : ℚ) : ℝ) := by
        push_cast; nlinarith
      obtain ⟨ih1, ih2⟩ := ih (hle.trans hn)
      obtain ⟨hs1, hs2⟩ := hstep n (hle.trans hn)
      have hs' : (0 : ℝ) ≤ ((n * τ : ℚ) : ℝ) := by
        have : (0 : ℚ) ≤ n * τ := by positivity
        exact_mod_cast this
      set s : ℝ≥0 := ((n * τ : ℚ) : ℝ).toNNReal with hsdef
      have hsc : (s : ℝ) = ((n * τ : ℚ) : ℝ) := Real.coe_toNNReal _ hs'
      have hnext : ((((n + 1 : ℕ) : ℚ) * τ : ℚ) : ℝ) = (s : ℝ) + τ := by
        rw [hsc]; push_cast; ring
      have hgen : diskGenerated W s := ih1 s hsc.le
      have hτ0' : (0 : ℝ) ≤ τ := hτ1.le
      set τ' : ℝ≥0 := (τ : ℝ).toNNReal
      have hτc : (τ' : ℝ) = τ := Real.coe_toNNReal _ hτ0'
      refine ⟨fun t' ht' => ?_, ?_⟩
      · by_cases hts : (t' : ℝ) ≤ s
        · exact ih1 t' (hts.trans hsc.le)
        · have hst : s ≤ t' := (not_le.1 hts).le
          have he : t' = s + (t' - s) := (add_tsub_cancel_of_le hst).symm
          rw [he]
          refine diskGenerated_add hW hgen fun ρ' hρ' => hs1 ρ' ?_
          have : ((t' - s : ℝ≥0) : ℝ) = t' - s := NNReal.coe_sub hst
          have h3 : (ρ' : ℝ) ≤ ((t' - s : ℝ≥0) : ℝ) := hρ'
          rw [hnext] at ht'
          linarith
      · have hIcc1 : Icc (0 : ℝ≥0) s = {t' : ℝ≥0 | (t' : ℝ) ≤ ((n * τ : ℚ) : ℝ)} := by
          ext a; simp only [mem_Icc, mem_setOf_eq, ← hsc, NNReal.coe_le_coe]
          exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
        have hIcc2 : Icc (0 : ℝ≥0) τ' = {t' : ℝ≥0 | (t' : ℝ) ≤ τ} := by
          ext a; simp only [mem_Icc, mem_setOf_eq, ← hτc, NNReal.coe_le_coe]
          exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
        have hIcc3 : Icc (0 : ℝ≥0) (s + τ') =
            {t' : ℝ≥0 | (t' : ℝ) ≤ ((((n + 1 : ℕ) : ℚ) * τ : ℚ) : ℝ)} := by
          ext a; simp only [mem_Icc, mem_setOf_eq, hnext, ← hτc, ← NNReal.coe_add,
            NNReal.coe_le_coe]
          exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
        rw [← hIcc3]
        refine continuousOn_tip_add hW hgen (fun ρ' hρ' => hs1 ρ' ?_) (hIcc1 ▸ ih2)
          (hIcc2 ▸ hs2)
        rw [← hτc]; exact_mod_cast hρ'
  -- the grid passes `t` below `t + 1`
  set n : ℕ := ⌈(t : ℝ) / τ⌉₊
  have hn1 : (t : ℝ) ≤ ((n * τ : ℚ) : ℝ) := by
    push_cast
    have := Nat.le_ceil ((t : ℝ) / τ)
    rwa [div_le_iff₀ hτ1] at this
  have hn2 : ((n * τ : ℚ) : ℝ) ≤ t + 1 := by
    push_cast
    have := Nat.ceil_lt_add_one (div_nonneg t.coe_nonneg hτ1.le)
    have h4 : (n : ℝ) * τ < ((t : ℝ) / τ + 1) * τ := mul_lt_mul_of_pos_right this hτ1
    rw [add_mul, div_mul_cancel₀ _ hτ1.ne', one_mul] at h4
    linarith
  obtain ⟨k1, k2⟩ := key n hn2
  exact ⟨k1 t hn1, k2.mono fun a ha => (NNReal.coe_le_coe.2 ha.2).trans hn1⟩

/-- **Validity of a radial path with infinite lifetime from traced windows.** -/
theorem valid_of_traced {r : Radial} (hr : r.W = W) (hlife : r.life = ⊤)
    (htr : ∀ s T x : ℚ, 0 ≤ s → 0 < T → WinTraced W (s : ℝ).toNNReal T x) : r.valid := by
  have hset : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by
    ext t; simp [hlife]
  refine ⟨?_, fun t _ => hr ▸ (generated_of_traced hW htr t).1⟩
  rw [hset, continuousOn_univ, continuous_iff_continuousAt]
  intro t
  have h := (generated_of_traced hW htr (t + 1)).2
  have hnhd : Icc (0 : ℝ≥0) (t + 1) ∈ 𝓝 t :=
    mem_of_superset (Iic_mem_nhds (lt_add_one t)) fun a ha => ⟨bot_le, ha⟩
  show ContinuousAt (radialTip r.W) t
  rw [hr]
  exact h.continuousAt hnhd

omit hW in
/-- **The restart identities of `Radial.resume`** from boundary continuity of the inverse maps
before and after `s`. -/
theorem resume_of_continuous {r : Radial} (hc : Continuous r.W) {s : ℝ≥0}
    (h1 : ContinuousOn (radialInv r.W s) (closure D))
    (h2 : ∀ t : ℝ≥0, ContinuousOn (radialInv (shiftW r.W s) t) (closure D)) : r.resume s := by
  intro t _
  exact ⟨radialTip_add hc h1 (h2 t), fun z hz => radialInv_add_closure hc h1 (h2 t) hz⟩

omit hW in
/-- **Almost sure validity from almost sure traced windows**, one rational window at a time. -/
theorem ae_valid_of_traced {ν : MeasureTheory.Measure Radial}
    (hlife : ∀ᵐ r ∂ν, r.life = ⊤) (hc : ∀ᵐ r ∂ν, Continuous r.W)
    (htr : ∀ s T x : ℚ, 0 ≤ s → 0 < T → ∀ᵐ r ∂ν, WinTraced r.W (s : ℝ).toNNReal T x) :
    ∀ᵐ r ∂ν, r.life = ⊤ ∧ r.valid := by
  have hall : ∀ᵐ r ∂ν, ∀ s T x : ℚ, 0 ≤ s → 0 < T → WinTraced r.W (s : ℝ).toNNReal T x := by
    rw [MeasureTheory.ae_all_iff]; intro s
    rw [MeasureTheory.ae_all_iff]; intro T
    rw [MeasureTheory.ae_all_iff]; intro x
    by_cases hs : 0 ≤ s
    · by_cases hT : 0 < T
      · filter_upwards [htr s T x hs hT] with r hr _ _ using hr
      · exact Filter.Eventually.of_forall fun r _ h => absurd h hT
    · exact Filter.Eventually.of_forall fun r h => absurd h hs
  filter_upwards [hlife, hc, hall] with r h1 h2 h3
  exact ⟨h1, valid_of_traced h2 rfl h1 h3⟩

end IGBlueprint.Lib.RadSew
