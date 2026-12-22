import IGBlueprint.Lib.N8_2NearPath

/-!
# Node 8.2, D1a: hitting times, angle and generator for the marks `(0⁻, e)`

The facts used by Leo's proof of the Jacobi martingale problem (`TwoSeedLawBridge`), for a path whose
right mark starts at `e > 0`. They are read off the concatenation of `N8_2NearPath`: above the level
`log e` the hitting times are shifted by the length of the prefix and the angle is the same; below it
the hitting time is `0` and the angle is `0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.TwoSeed
open IGBlueprint.Lib.N8_2NearPath

namespace IGBlueprint.Lib.N8_2NearHit

/-- The concatenated driving path. -/
def catW (e : ℝ) (w : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := cat (preT e) (wPath (preU e)) w

/-- The concatenated left mark. -/
def catL (e : ℝ) (vL : Fin 1 → ℝ≥0 → ℝ) (i : Fin 1) : ℝ≥0 → ℝ :=
  cat (preT e) (vLPath (preU e) i) (vL i)

/-- The concatenated right mark. -/
def catR (e : ℝ) (vR : Fin 1 → ℝ≥0 → ℝ) (i : Fin 1) : ℝ≥0 → ℝ :=
  cat (preT e) (vRPath (preU e) i) (vR i)

/-- The concatenated Brownian path. -/
def catB (κ : ℝ) (ρL ρR : Fin 1 → ℝ) (e : ℝ) (b : ℝ≥0 → ℝ) : ℝ≥0 → ℝ :=
  cat (preT e) (bPath κ ρL ρR (preU e)) b

theorem continuous_catB {κ : ℝ} (hκ : 0 < κ) {ρL ρR : Fin 1 → ℝ} (hρL : ∀ i, -2 < ρL i)
    (hρR : ∀ i, -2 < ρR i) (e : ℝ) {b : ℝ≥0 → ℝ} (hb : Continuous b) :
    Continuous (catB κ ρL ρR e b) := by
  have hp := pre_path e hκ hρL hρR
  have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := eq_univ_of_forall fun t => ENNReal.coe_lt_top
  have hw : Continuous (wPath (preU e)) := by
    have := path_continuousOn_w hp; rwa [huniv, continuousOn_univ] at this
  have hL : Continuous (vLPath (preU e) 0) := by
    have := path_continuousOn_vL hp; rwa [huniv, continuousOn_univ] at this
  have hR : Continuous (vRPath (preU e) 0) := by
    have := path_continuousOn_vR hp; rwa [huniv, continuousOn_univ] at this
  have hbp : Continuous (bPath κ ρL ρR (preU e)) :=
    ((hw.add (continuous_const.mul hL)).add (continuous_const.mul hR)).div_const _
  exact (hbp.comp (continuous_id.min continuous_const)).add
    ((hb.comp (continuous_id.sub continuous_const)).sub continuous_const)

section Raw

variable {κ e : ℝ} {ρL ρR : Fin 1 → ℝ} {w : ℝ≥0 → ℝ} {vL vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
  {ζ : ℝ≥0∞} (h : IsIntegratedSLEPath κ (fun _ => 0) (fun _ => e) ρL ρR w vL vR b ζ)
include h

theorem near_w_zero : w 0 = 0 := by obtain ⟨h, -⟩ := h; exact h

theorem near_vL_zero : vL 0 0 = 0 := by obtain ⟨-, h, -⟩ := h; exact h 0

theorem near_vR_zero : vR 0 0 = e := by obtain ⟨-, -, h, -⟩ := h; exact h 0

theorem near_continuousOn_w : ContinuousOn w {t | (t : ℝ≥0∞) < ζ} := by
  obtain ⟨-, -, -, h, -⟩ := h; exact h

theorem near_continuousOn_vL : ContinuousOn (vL 0) {t | (t : ℝ≥0∞) < ζ} := by
  obtain ⟨-, -, -, -, h, -⟩ := h; exact h 0

theorem near_continuousOn_vR : ContinuousOn (vR 0) {t | (t : ℝ≥0∞) < ζ} := by
  obtain ⟨-, -, -, -, -, h, -⟩ := h; exact h 0

theorem near_vL_le_w {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) : vL 0 t ≤ w t := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := h; exact h t ht 0

theorem near_w_le_vR {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) : w t ≤ vR 0 t := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := h; exact h t ht 0

theorem near_sepN_zero : sepN vL vR 0 = e := by
  rw [sepN, near_vL_zero h, near_vR_zero h, sub_zero]

end Raw

section Path

variable {κ e : ℝ} {ρL ρR : Fin 1 → ℝ} {w : ℝ≥0 → ℝ} {vL vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
  {ζ : ℝ≥0∞} (he : 0 < e) (hκ : 0 < κ) (hρL : -2 < ρL 0) (hρR : -2 < ρR 0)
  (h : IsIntegratedSLEPath κ (fun _ => 0) (fun _ => e) ρL ρR w vL vR b ζ)

theorem fin1 {ρ : Fin 1 → ℝ} (hρ : -2 < ρ 0) (i : Fin 1) : -2 < ρ i := by
  rw [Subsingleton.elim i 0]; exact hρ

include he hκ hρL hρR h in
theorem near_cat : IsIntegratedSLEPath κ (fun _ => 0) (fun _ => 0) ρL ρR (catW e w) (catL e vL)
    (catR e vR) (catB κ ρL ρR e b) (preT e + ζ) :=
  cat_path (preT_pos e) (pre_path e hκ (fin1 hρL) (fin1 hρR)) (fun _ => pre_gapL e)
    (fun _ => pre_gapR he) h (fin1 hρL) (fin1 hρR)

/-! ### Values of the concatenation after the prefix -/

include h in
theorem catW_add (s : ℝ≥0) : catW e w (preT e + s) = wPath (preU e) (preT e) + w s := by
  rw [catW, cat_add, near_w_zero h, sub_zero]

include h in
theorem catL_add (s : ℝ≥0) : catL e vL 0 (preT e + s) = wPath (preU e) (preT e) + vL 0 s := by
  rw [catL, cat_add, near_vL_zero h, sub_zero, pre_gapL]

include he h in
theorem catR_add (s : ℝ≥0) : catR e vR 0 (preT e + s) = wPath (preU e) (preT e) + vR 0 s := by
  rw [catR, cat_add, near_vR_zero h, pre_gapR he]; ring

include he h in
theorem sepN_cat (s : ℝ≥0) : sepN (catL e vL) (catR e vR) (preT e + s) = sepN vL vR s := by
  rw [sepN, sepN, catL_add h, catR_add he h]; ring

theorem add_lt_add_life {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ) :
    ((preT e + s : ℝ≥0) : ℝ≥0∞) < preT e + ζ := by
  rw [ENNReal.coe_add]
  exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).2 hs

theorem lt_life_of_add {s : ℝ≥0} (hs : ((preT e + s : ℝ≥0) : ℝ≥0∞) < preT e + ζ) :
    (s : ℝ≥0∞) < ζ := by
  rw [ENNReal.coe_add] at hs
  exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 hs

/-! ### The separation -/

include hρL hρR h in
theorem near_life_pos : 0 < ζ := lifetime_pos h (fin1 hρL) (fin1 hρR)

include he hκ hρL hρR h in
theorem near_sepN_lt {t₀ : ℝ≥0} (ht₀ : (t₀ : ℝ≥0∞) < ζ) {s₁ s₂ : ℝ≥0} (h12 : s₁ < s₂)
    (h2 : s₂ ≤ t₀) : sepN vL vR s₁ < sepN vL vR s₂ := by
  have := sepN_lt_sepN (near_cat he hκ hρL hρR h) (add_lt_add_life ht₀)
    (add_lt_add_right h12 (preT e)) (add_le_add_right h2 (preT e))
  rwa [sepN_cat he h, sepN_cat he h] at this

include he hκ hρL hρR h in
theorem near_le_sepN_of_le {t₀ : ℝ≥0} (ht₀ : (t₀ : ℝ≥0∞) < ζ) {s₁ s₂ : ℝ≥0} (h12 : s₁ ≤ s₂)
    (h2 : s₂ ≤ t₀) : sepN vL vR s₁ ≤ sepN vL vR s₂ := by
  rcases h12.eq_or_lt with rfl | h12
  · exact le_rfl
  · exact (near_sepN_lt he hκ hρL hρR h ht₀ h12 h2).le

include he hκ hρL hρR h in
theorem near_le_sepN {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) : e ≤ sepN vL vR t := by
  rw [← near_sepN_zero h]
  exact near_le_sepN_of_le he hκ hρL hρR h ht zero_le le_rfl

/-! ### Hitting times -/

include he hρL hρR h in
theorem near_hitTime_of_le {u : ℝ} (hu : u ≤ log e) : hitTime vL vR ζ u = 0 := by
  refine nonpos_iff_eq_zero.1 (csInf_le (OrderBot.bddBelow _) ⟨?_, ?_⟩)
  · simpa using near_life_pos hρL hρR h
  · rw [near_sepN_zero h]; exact (le_log_iff_exp_le he).1 hu

variable (hb : Continuous b)

include he hκ hρL hρR h hb in
/-- Above the level `log e` the hitting time is that of the concatenation minus the prefix. -/
theorem near_hitTime_spec {u : ℝ} (hu : log e ≤ u) :
    (hitTime vL vR ζ u : ℝ≥0∞) < ζ ∧ sepN vL vR (hitTime vL vR ζ u) = exp u ∧
      hitTime (catL e vL) (catR e vR) (preT e + ζ) u = preT e + hitTime vL vR ζ u := by
  have hc := near_cat he hκ hρL hρR h
  have hbc := continuous_catB hκ (fin1 hρL) (fin1 hρR) e hb
  obtain ⟨hlt, hs⟩ := hitTime_lt_and_sepN hc hbc hρL hρR u
  set τ := hitTime (catL e vL) (catR e vR) (preT e + ζ) u with hτ
  have h0ζ : ((0 : ℝ≥0) : ℝ≥0∞) < ζ := by simpa using near_life_pos hρL hρR h
  have hTζ := add_lt_add_life (e := e) h0ζ
  rw [add_zero] at hTζ
  have hT : preT e ≤ τ := by
    by_contra hcon
    have h1 := sepN_lt_sepN hc hTζ (not_le.1 hcon) le_rfl
    have h2 := sepN_cat he h 0
    rw [add_zero, near_sepN_zero h] at h2
    rw [hs, h2] at h1
    exact absurd ((log_le_iff_le_exp he).1 hu) (not_le.2 h1)
  obtain ⟨r, hr⟩ := exists_add_of_le hT
  rw [hr] at hlt hs
  rw [sepN_cat he h] at hs
  have hrζ : (r : ℝ≥0∞) < ζ := lt_life_of_add hlt
  have hleast : IsLeast {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ∧ exp u ≤ sepN vL vR s} r := by
    refine ⟨⟨hrζ, hs.ge⟩, fun s ⟨hsζ, hsu⟩ => ?_⟩
    have hle : τ ≤ preT e + s :=
      csInf_le (OrderBot.bddBelow _) ⟨add_lt_add_life hsζ, by rwa [sepN_cat he h]⟩
    rw [hr] at hle
    exact le_of_add_le_add_left hle
  have hhit : hitTime vL vR ζ u = r := hleast.csInf_eq
  rw [hhit]
  exact ⟨hrζ, hs, hr⟩

include he hκ hρL hρR h hb in
theorem near_hitTime_lt (u : ℝ) : (hitTime vL vR ζ u : ℝ≥0∞) < ζ := by
  rcases le_total u (log e) with hu | hu
  · rw [near_hitTime_of_le he hρL hρR h hu]; simpa using near_life_pos hρL hρR h
  · exact (near_hitTime_spec he hκ hρL hρR h hb hu).1

include he hκ hρL hρR h hb in
theorem near_hitTime_le_iff (u : ℝ) (t : ℝ≥0) :
    hitTime vL vR ζ u ≤ t ↔ ((t : ℝ≥0∞) < ζ ∧ exp u ≤ sepN vL vR t) ∨ ζ ≤ t := by
  have hlt := near_hitTime_lt he hκ hρL hρR h hb u
  constructor
  · intro hle
    by_cases ht : (t : ℝ≥0∞) < ζ
    · refine Or.inl ⟨ht, ?_⟩
      rcases le_total u (log e) with hu | hu
      · exact ((le_log_iff_exp_le he).1 hu).trans (near_le_sepN he hκ hρL hρR h ht)
      · rw [← (near_hitTime_spec he hκ hρL hρR h hb hu).2.1]
        exact near_le_sepN_of_le he hκ hρL hρR h ht hle le_rfl
    · exact Or.inr (not_lt.1 ht)
  · rintro (⟨ht, hle⟩ | hζ)
    · exact csInf_le (OrderBot.bddBelow _) ⟨ht, hle⟩
    · exact_mod_cast (lt_of_lt_of_le hlt hζ).le

include he hκ hρL hρR h hb in
theorem near_hitTime_mono {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    hitTime vL vR ζ u₁ ≤ hitTime vL vR ζ u₂ := by
  rw [near_hitTime_le_iff he hκ hρL hρR h hb]
  refine Or.inl ⟨near_hitTime_lt he hκ hρL hρR h hb u₂, ?_⟩
  have h2 := (near_hitTime_le_iff he hκ hρL hρR h hb u₂ _).1 le_rfl
  rcases h2 with ⟨-, h2⟩ | h2
  · exact (exp_le_exp.2 hu).trans h2
  · exact absurd (near_hitTime_lt he hκ hρL hρR h hb u₂) (not_lt.2 h2)

include he hκ hρL hρR h hb in
theorem near_eight_mul_hitTime_le (u : ℝ) : 8 * (hitTime vL vR ζ u : ℝ) ≤ exp u ^ 2 := by
  rcases le_total u (log e) with hu | hu
  · rw [near_hitTime_of_le he hρL hρR h hu, NNReal.coe_zero, mul_zero]; positivity
  · have h1 := eight_mul_hitTime_le (near_cat he hκ hρL hρR h)
      (continuous_catB hκ (fin1 hρL) (fin1 hρR) e hb) hρL hρR u
    rw [(near_hitTime_spec he hκ hρL hρR h hb hu).2.2, NNReal.coe_add] at h1
    linarith [(preT e).coe_nonneg]

/-! ### The angle -/

include he hρL hρR h in
theorem near_logAngle_of_le {u : ℝ} (hu : u ≤ log e) : logAngle w vL vR ζ u = 0 := by
  rw [logAngle, near_hitTime_of_le he hρL hρR h hu, near_w_zero h, near_vL_zero h, sub_zero,
    zero_div]

include he hκ hρL hρR h hb in
theorem near_logAngle_of_ge {u : ℝ} (hu : log e ≤ u) :
    logAngle (catW e w) (catL e vL) (catR e vR) (preT e + ζ) u = logAngle w vL vR ζ u := by
  rw [logAngle, logAngle, (near_hitTime_spec he hκ hρL hρR h hb hu).2.2, catW_add h, catL_add h,
    add_sub_add_left_eq_sub]

include he hκ hρL hρR h hb in
theorem near_logAngle_eq : logAngle w vL vR ζ = fun u => if u ≤ log e then 0 else
    logAngle (catW e w) (catL e vL) (catR e vR) (preT e + ζ) u := by
  funext u
  beta_reduce
  split_ifs with hu
  · exact near_logAngle_of_le he hρL hρR h hu
  · exact (near_logAngle_of_ge he hκ hρL hρR h hb (not_le.1 hu).le).symm

include he hκ hρL hρR h hb in
theorem near_continuous_logAngle : Continuous (logAngle w vL vR ζ) := by
  rw [near_logAngle_eq he hκ hρL hρR h hb]
  refine continuous_const.if_le (logAngle_spec (near_cat he hκ hρL hρR h)
    (continuous_catB hκ (fin1 hρL) (fin1 hρR) e hb) (fin1 hρL) (fin1 hρR)).1 continuous_id
    continuous_const fun u hu => ?_
  have hu' : u = log e := hu
  rw [hu', near_logAngle_of_ge he hκ hρL hρR h hb le_rfl,
    near_logAngle_of_le he hρL hρR h le_rfl]

include he hκ hρL hρR h hb in
theorem near_logAngle_mem (u : ℝ) : logAngle w vL vR ζ u ∈ Icc (0 : ℝ) 1 := by
  rcases le_total u (log e) with hu | hu
  · rw [near_logAngle_of_le he hρL hρR h hu]; exact ⟨le_rfl, zero_le_one⟩
  · rw [← near_logAngle_of_ge he hκ hρL hρR h hb hu]
    exact (logAngle_spec (near_cat he hκ hρL hρR h)
      (continuous_catB hκ (fin1 hρL) (fin1 hρR) e hb) (fin1 hρL) (fin1 hρR)).2.1 u

/-! ### Coordinates and generator -/

theorem toNNReal_add_coe {T : ℝ≥0} {r : ℝ} (hr : 0 ≤ r) :
    ((T : ℝ) + r).toNNReal = T + r.toNNReal := by
  rw [Real.toNNReal_add T.coe_nonneg hr, Real.toNNReal_coe]

include he h in
theorem acDens_cat {r : ℝ} (hr : 0 ≤ r) :
    acDens ρL ρR (catW e w) (catL e vL) (catR e vR) (preT e + r) = acDens ρL ρR w vL vR r := by
  have hL : gapLR (catW e w) (catL e vL) (preT e + r) = gapLR w vL r := by
    rw [gapLR, gapLR, toNNReal_add_coe hr, catW_add h, catL_add h, add_sub_add_left_eq_sub]
  have hR : gapRR (catW e w) (catR e vR) (preT e + r) = gapRR w vR r := by
    rw [gapRR, gapRR, toNNReal_add_coe hr, catW_add h, catR_add he h, add_sub_add_left_eq_sub]
  simp only [acDens, sepRate, hL, hR]

/-- The shift of the Brownian path across the prefix. -/
def shB (κ : ℝ) (ρL ρR : Fin 1 → ℝ) (e : ℝ) (b : ℝ≥0 → ℝ) : ℝ :=
  bPath κ ρL ρR (preU e) (preT e) - b 0

theorem catB_add (s : ℝ≥0) : catB κ ρL ρR e b (preT e + s) = b s + shB κ ρL ρR e b := by
  rw [catB, cat_add, shB]; ring

include he h in
theorem acCoord_cat (s : ℝ≥0) :
    acCoord κ (catW e w) (catL e vL) (catR e vR) (catB κ ρL ρR e b) (preT e + s) =
      acCoord κ w vL vR b s + (-(Real.sqrt κ * shB κ ρL ρR e b), 0) := by
  rw [acCoord, acCoord, sepN_cat he h, catW_add h, catL_add h, catB_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.mk_add_mk]; ring
  · simp only [Prod.mk_add_mk, add_zero]

include he hκ hρL hρR h in
theorem near_intervalIntegrable_acDens {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) :
    IntervalIntegrable (acDens ρL ρR w vL vR) volume 0 t := by
  have h1 := intervalIntegrable_acDens (near_cat he hκ hρL hρR h) (add_lt_add_life ht)
  have hTt : (preT e : ℝ) ≤ ((preT e + t : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 le_self_add
  have h2 : IntervalIntegrable (acDens ρL ρR (catW e w) (catL e vL) (catR e vR)) volume
      (preT e) (preT e + t : ℝ≥0) := h1.mono_set (by
    rw [uIcc_of_le hTt, uIcc_of_le (NNReal.coe_nonneg _)]
    exact Icc_subset_Icc_left (NNReal.coe_nonneg _))
  have h3 := h2.comp_add_left (preT e : ℝ)
  rw [sub_self, NNReal.coe_add, add_sub_cancel_left] at h3
  refine h3.congr fun r hr => ?_
  rw [uIoc_of_le t.coe_nonneg] at hr
  exact acDens_cat he h hr.1.le

include he hκ hρL hρR h in
theorem near_acCoord_eq_add_integral {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) :
    acCoord κ w vL vR b t =
      acCoord κ w vL vR b 0 + ∫ s in (0 : ℝ)..t, acDens ρL ρR w vL vR s := by
  have hc := near_cat he hκ hρL hρR h
  have ht' := add_lt_add_life (e := e) ht
  have h0' : ((preT e + 0 : ℝ≥0) : ℝ≥0∞) < preT e + ζ :=
    add_lt_add_life (by simpa using near_life_pos hρL hρR h)
  have h1 := acCoord_eq_integral hc ht'
  have h0 := acCoord_eq_integral hc h0'
  have hi := intervalIntegrable_acDens hc ht'
  have hi0 := intervalIntegrable_acDens hc h0'
  have hsub := intervalIntegral.integral_interval_sub_left hi hi0
  rw [← h1, ← h0, acCoord_cat he h, acCoord_cat he h, add_sub_add_right_eq_sub] at hsub
  have hshift : ∫ s in ((preT e + 0 : ℝ≥0) : ℝ)..((preT e + t : ℝ≥0) : ℝ),
      acDens ρL ρR (catW e w) (catL e vL) (catR e vR) s =
      ∫ s in (0 : ℝ)..t, acDens ρL ρR w vL vR s := by
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_zero,
      ← intervalIntegral.integral_comp_add_left
        (acDens ρL ρR (catW e w) (catL e vL) (catR e vR)) (preT e : ℝ)]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    exact acDens_cat he h hr.1
  rw [hshift] at hsub
  exact (sub_eq_iff_eq_add'.1 hsub)

include he hκ hρL hρR h in
theorem near_integral_norm_acDens_le {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) :
    ∫ s in (0 : ℝ)..t, ‖acDens ρL ρR w vL vR s‖ ≤
      (|ρL 0 + 2| + |ρR 0| + 2) / 2 * sepN vL vR t := by
  have hc := near_cat he hκ hρL hρR h
  have ht' := add_lt_add_life (e := e) ht
  have h1 := integral_norm_acDens_le hc ht'
  rw [sepN_cat he h] at h1
  have hTt : (preT e : ℝ) ≤ ((preT e + t : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 le_self_add
  have hmono : ∫ s in (preT e : ℝ)..((preT e + t : ℝ≥0) : ℝ),
      ‖acDens ρL ρR (catW e w) (catL e vL) (catR e vR) s‖ ≤
      ∫ s in (0 : ℝ)..((preT e + t : ℝ≥0) : ℝ),
        ‖acDens ρL ρR (catW e w) (catL e vL) (catR e vR) s‖ :=
    intervalIntegral.integral_mono_interval (NNReal.coe_nonneg _) hTt le_rfl
      (Eventually.of_forall fun s => norm_nonneg _) (intervalIntegrable_acDens hc ht').norm
  refine le_trans (le_of_eq ?_) (hmono.trans h1)
  have hs : ∫ s in (preT e : ℝ)..((preT e + t : ℝ≥0) : ℝ),
      ‖acDens ρL ρR (catW e w) (catL e vL) (catR e vR) s‖ =
      ∫ s in ((preT e : ℝ) + 0)..((preT e : ℝ) + t),
        ‖acDens ρL ρR (catW e w) (catL e vL) (catR e vR) s‖ := by
    rw [add_zero, NNReal.coe_add]
  rw [hs, ← intervalIntegral.integral_comp_add_left (fun s =>
    ‖acDens ρL ρR (catW e w) (catL e vL) (catR e vR) s‖)]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le t.coe_nonneg] at hr
  simp only [acDens_cat he h hr.1]

include he hκ hρL hρR h hb in
/-- The angle observable at a hitting time above `log e` is the power of the angle. -/
theorem near_angleObs_hitTime {c : ℝ} (hc : 0 < c) (n : ℕ) {u : ℝ} (hu : log e ≤ u)
    (hcu : c / 2 ≤ exp u) :
    angleObs κ c n (acCoord κ w vL vR b (hitTime vL vR ζ u), b (hitTime vL vR ζ u)) =
      logAngle w vL vR ζ u ^ n := by
  have hs := (near_hitTime_spec he hκ hρL hρR h hb hu).2.1
  simp only [angleObs, acCoord]
  rw [hs, cutψ_of_le hc hcu, logAngle]
  congr 2
  ring

/-- The generator of the angle observable does not see a shift of the Brownian path. -/
theorem itoGen_angleObs_shift {c : ℝ} (hc : 0 < c) (n : ℕ) (q : ℝ × ℝ) (x d : ℝ)
    (hq : c / 2 < q.2) (v : ℝ × ℝ) :
    Ito.itoGen (angleObs κ c n) (q + (-(Real.sqrt κ * d), 0), x + d) v =
      Ito.itoGen (angleObs κ c n) (q, x) v := by
  have hq' : c / 2 < ((q + (-(Real.sqrt κ * d), 0), x + d) : (ℝ × ℝ) × ℝ).1.2 := by
    simpa using hq
  rw [itoGen_angleObs κ hc n hq', itoGen_angleObs κ hc n (p := (q, x)) hq]
  have h1 : Real.sqrt κ * (x + d) + (q + (-(Real.sqrt κ * d), 0)).1 = Real.sqrt κ * x + q.1 := by
    simp only [Prod.fst_add]; ring
  have h2 : (q + (-(Real.sqrt κ * d), (0 : ℝ))).2 = q.2 := by simp only [Prod.snd_add, add_zero]
  simp only [h1, h2]

include he hκ hρL hρR h hb in
/-- Between `τ_{w₀}`, `w₀ ≥ log e`, and a later time `σ ≤ τ_{v₀}`, the generator integral is a
logarithmic-clock integral. -/
theorem near_integral_itoGen_angleObs_upTo {w₀ v₀ : ℝ} (hw₀ : log e ≤ w₀) {σ : ℝ≥0}
    (hσw : hitTime vL vR ζ w₀ < σ) (hσv : σ ≤ hitTime vL vR ζ v₀) (n : ℕ) :
    ∃ u₂, w₀ ≤ u₂ ∧ u₂ ≤ v₀ ∧
      ∫ s in (hitTime vL vR ζ w₀ : ℝ)..(σ : ℝ),
          Ito.itoGen (angleObs κ (exp w₀) n) (acCoord κ w vL vR b s.toNNReal, b s.toNNReal)
            (acDens ρL ρR w vL vR s) =
        ∫ x in w₀..u₂, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n)
          (logAngle w vL vR ζ x) := by
  have hv₀ : log e ≤ v₀ := by
    by_contra hcon
    rw [near_hitTime_of_le he hρL hρR h (not_le.1 hcon).le] at hσv
    exact absurd (lt_of_lt_of_le hσw hσv) (not_lt.2 zero_le)
  obtain ⟨-, hsw, hhw⟩ := near_hitTime_spec he hκ hρL hρR h hb hw₀
  obtain ⟨hvζ, -, hhv⟩ := near_hitTime_spec he hκ hρL hρR h hb hv₀
  have hσζ : (σ : ℝ≥0∞) < ζ := lt_of_le_of_lt (by exact_mod_cast hσv) hvζ
  obtain ⟨u₂, hu1, hu2, hint⟩ := integral_itoGen_angleObs_upTo (near_cat he hκ hρL hρR h)
    (continuous_catB hκ (fin1 hρL) (fin1 hρR) e hb) hρL hρR hκ.le (w₀ := w₀) (v₀ := v₀)
    (σ := preT e + σ) (by rw [hhw]; exact add_lt_add_right hσw _)
    (by rw [hhv]; exact add_le_add_right hσv _) n
  refine ⟨u₂, hu1, hu2, ?_⟩
  have hR : ∫ x in w₀..u₂, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n)
      (logAngle (catW e w) (catL e vL) (catR e vR) (preT e + ζ) x) =
      ∫ x in w₀..u₂, Jacobi.gen κ (ρL 0 + 2) (ρR 0 + 2) (fun y => y ^ n)
        (logAngle w vL vR ζ x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hu1] at hx
    simp only [near_logAngle_of_ge he hκ hρL hρR h hb (hw₀.trans hx.1)]
  rw [← hR, ← hint, hhw, NNReal.coe_add, NNReal.coe_add,
    ← intervalIntegral.integral_comp_add_left (fun s => Ito.itoGen (angleObs κ (exp w₀) n)
      (acCoord κ (catW e w) (catL e vL) (catR e vR) (catB κ ρL ρR e b) s.toNNReal,
        catB κ ρL ρR e b s.toNNReal) (acDens ρL ρR (catW e w) (catL e vL) (catR e vR) s))]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.2 hσw.le)] at hr
  have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1
  have hle : exp w₀ ≤ sepN vL vR r.toNNReal := by
    rw [← hsw]
    exact near_le_sepN_of_le he hκ hρL hρR h hσζ (le_toNNReal hr.1)
      (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have hq : exp w₀ / 2 < (acCoord κ w vL vR b r.toNNReal).2 :=
    lt_of_lt_of_le (by linarith [exp_pos w₀]) hle
  simp only [toNNReal_add_coe hr0, acCoord_cat he h, catB_add, acDens_cat he h hr0]
  exact (itoGen_angleObs_shift (exp_pos _) n _ _ _ hq _).symm

/-! ### Recovery of the path from the angle -/

/-- The increments of the clock integrals only see the angle on the interval. -/
theorem setIntegral_Iic_sub {F G : ℝ → ℝ} {a u : ℝ} (hau : a ≤ u)
    (hF : ∀ v, IntegrableOn F (Iic v)) (hG : ∀ v, IntegrableOn G (Iic v))
    (hFG : ∀ v, a ≤ v → F v = G v) :
    (∫ v in Iic u, F v) - ∫ v in Iic a, F v = (∫ v in Iic u, G v) - ∫ v in Iic a, G v := by
  rw [intervalIntegral.integral_Iic_sub_Iic (hF a) (hF u),
    intervalIntegral.integral_Iic_sub_Iic (hG a) (hG u)]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hau] at hv
  exact hFG v hv.1

include he hκ hρL hρR h hb in
/-- **Recovery.** At the time when the separation is `e^u`, `u ≥ log e`, the path is `e` plus the
two-seed functions of its own angle (which is `0` below `log e`). -/
theorem near_recover {u : ℝ} (hu : log e ≤ u) :
    vL 0 (hitTime vL vR ζ u) = e + lowerL (logAngle w vL vR ζ) u ∧
    vR 0 (hitTime vL vR ζ u) = e + upperL (logAngle w vL vR ζ) u ∧
    w (hitTime vL vR ζ u) = e + driver (logAngle w vL vR ζ) u := by
  have hc := near_cat he hκ hρL hρR h
  have hbc := continuous_catB hκ (fin1 hρL) (fin1 hρR) e hb
  obtain ⟨hUc, hU01, -, hspec⟩ := logAngle_spec hc hbc (fin1 hρL) (fin1 hρR)
  have hVc := near_continuous_logAngle he hκ hρL hρR h hb
  have hV01 := near_logAngle_mem he hκ hρL hρR h hb
  set U := logAngle (catW e w) (catL e vL) (catR e vR) (preT e + ζ) with hU
  set V := logAngle w vL vR ζ with hV
  have hUV : ∀ v, log e ≤ v → U v = V v := fun v hv => near_logAngle_of_ge he hκ hρL hρR h hb hv
  -- the left mark of the concatenation at the two levels
  have key : ∀ v, log e ≤ v →
      wPath (preU e) (preT e) + vL 0 (hitTime vL vR ζ v) = lowerL U v := by
    intro v hv
    obtain ⟨hlt, hs, -⟩ := near_hitTime_spec he hκ hρL hρR h hb hv
    have := (hspec (preT e + hitTime vL vR ζ v) (add_lt_add_life hlt)
      (lt_of_lt_of_le (preT_pos e) le_self_add)).2.1
    rwa [sepN_cat he h, hs, log_exp, catL_add h] at this
  have hinc := setIntegral_Iic_sub (F := fun v => exp v * (1 - U v))
    (G := fun v => exp v * (1 - V v)) hu (integrableOn_exp_mul_one_sub hUc hU01)
    (integrableOn_exp_mul_one_sub hVc hV01) fun v hv => by simp only [hUV v hv]
  have hV0 : ∀ v ∈ Iic (log e), exp v * (1 - V v) = exp v := fun v hv => by
    rw [hV, near_logAngle_of_le he hρL hρR h hv, sub_zero, mul_one]
  have hbase : ∫ v in Iic (log e), exp v * (1 - V v) = e :=
    (setIntegral_congr_fun measurableSet_Iic hV0).trans (by rw [integral_exp_Iic, exp_log he])
  have k1 := key u hu
  have k0 := key (log e) le_rfl
  rw [near_hitTime_of_le he hρL hρR h le_rfl, near_vL_zero h, add_zero] at k0
  have hleft : vL 0 (hitTime vL vR ζ u) = e + lowerL V u := by
    simp only [lowerL] at k1 k0 ⊢
    linarith [hinc, hbase, k1, k0]
  obtain ⟨-, hs, -⟩ := near_hitTime_spec he hκ hρL hρR h hb hu
  have hsum := upperL_sub_lowerL hVc hV01 u
  refine ⟨hleft, ?_, ?_⟩
  · rw [sepN] at hs
    linarith
  · have hang : exp u * V u = w (hitTime vL vR ζ u) - vL 0 (hitTime vL vR ζ u) := by
      rw [hV, logAngle]; field_simp
    rw [driver]
    linarith

end Path

end IGBlueprint.Lib.N8_2NearHit
