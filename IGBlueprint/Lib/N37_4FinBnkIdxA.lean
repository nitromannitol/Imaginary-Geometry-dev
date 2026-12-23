import IGBlueprint.Lib.N37_4FinBnkTwB
import IGBlueprint.Lib.N28_2P3Nes

/-!
# Node 37.4, `IndexStep`: a chart of the family below an edge map

`edge_cap`: an edge map on a symmetric interval which vanishes at the origin is a cap chart. `Mob`: a real Moebius map which fixes the origin and
sends a symmetric interval, longer than `(-1, 1)`, onto a given interval. `exists_mob`: it exists, and a given smaller interval comes from `(-1, 1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H)
open IGBlueprint.Lib.N27_1Fin (CapChart hat hat_up)
open IGBlueprint.Lib.N28_2P5 (mv mv_im mv_den)
open IGBlueprint.Lib.N28_2P3 (nv nv_mv mv_nv nv_im nv_real mv_zero_real)

variable {ψ k : ℂ → ℂ} {δ : ℝ}

/-- **An edge map on a symmetric interval is a cap chart.** -/
theorem edge_cap (hδ : 0 < δ) (E : Edge ψ (Ioo (-δ) δ)) (h0 : Tendsto ψ (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0)) : ∃ k, CapChart ψ δ k := by
  obtain ⟨k, hk, he⟩ := N27_1Fin.exists_flat_ext (φ := ψ) (x := 0) hδ (E.diff.mono inter_subset_left) (E.inj.mono inter_subset_left)
    (E.maps.mono_left inter_subset_left) fun t ht => by
      have ht' : t ∈ Ioo (-δ) δ := by have := Edge.real_ball.1 ht; rwa [zero_sub, zero_add] at this
      exact (E.lim t ht').mono_left (nhdsWithin_mono _ inter_subset_right)
  have hb : ball ((0 : ℝ) : ℂ) δ = ball (0 : ℂ) δ := by rw [Complex.ofReal_zero]
  refine ⟨k, hδ, E.diff, E.inj, E.maps, hk, ?_, fun z hz => (he ⟨hz.1, by rw [hb]; exact hz.2⟩).symm⟩
  have := Lfa.neBot_real 0
  have h1 : ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := mem_ball_self hδ
  have h2 : Tendsto k (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (k ((0 : ℝ) : ℂ))) :=
    (hk.diff.differentiableAt (isOpen_ball.mem_nhds h1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h3 := tendsto_nhds_unique h2 (h0.congr' (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h1)] with z a1 a2 using (he ⟨a1, a2⟩).symm))
  rwa [Complex.ofReal_zero] at h3

/-- The real values of a cap chart are limits. -/
theorem cap_val (C : CapChart ψ δ k) {t : ℝ} (ht : t ∈ Ioo (-δ) δ) {y : ℂ} (hy : Tendsto ψ (𝓝[H] (t : ℂ)) (𝓝 y)) : hat ψ k t = y := by
  have := Lfa.neBot_real t
  have h1 : Tendsto (hat ψ k) (𝓝[H] (t : ℂ)) (𝓝 (hat ψ k t)) :=
    (C.analyticAt (Or.inr (C.real_mem ht))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (hy.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz using (hat_up hz).symm

/-- **A real Moebius map** `M` with inverse `n`, from the base `(-δ, δ)` to the base `(x₁, x₂)`. -/
structure Mob (M n : ℂ → ℂ) (x₁ x₂ δ : ℝ) : Prop where
  diff : ∀ z ∈ H, DifferentiableAt ℂ M z
  diffR : ∀ t ∈ Ioo (-δ) δ, DifferentiableAt ℂ M (t : ℂ)
  maps : MapsTo M H H
  real : ∀ t ∈ Ioo (-δ) δ, ∃ y ∈ Ioo x₁ x₂, M t = ((y : ℝ) : ℂ)
  zero : M 0 = 0
  left : ∀ z ∈ H, n (M z) = z
  ndiff : ∀ z ∈ H, DifferentiableAt ℂ n z
  ndiffR : ∀ x ∈ Ioo x₁ x₂, DifferentiableAt ℂ n (x : ℂ)
  nmaps : MapsTo n H H
  right : ∀ z ∈ H, M (n z) = z
  rightR : ∀ x ∈ Ioo x₁ x₂, M (n x) = x

/-- **The Moebius map exists.** -/
theorem exists_mob {x₁ x₂ l r : ℝ} (hl : x₁ < l) (hl0 : l < 0) (hr0 : 0 < r) (hr : r < x₂) :
    ∃ (M n : ℂ → ℂ) (δ : ℝ), 1 < δ ∧ Mob M n x₁ x₂ δ ∧ ∀ x ∈ Icc l r, ∃ t ∈ Ioo (-1 : ℝ) 1, n x = ((t : ℝ) : ℂ) := by
  have h1 : x₁ < 0 := hl.trans hl0
  have h2 : 0 < x₂ := hr0.trans hr
  have h1' := h1.ne
  obtain ⟨c, d, hdc, hdc'⟩ : ∃ c d : ℝ, (d + c) * x₂ = 1 ∧ (d - c) * x₁ = -1 :=
    ⟨(1 / x₂ + 1 / x₁) / 2, (1 / x₂ - 1 / x₁) / 2, by field_simp; ring, by field_simp; ring⟩
  have k1 : 0 < d + c := by by_contra! h; nlinarith
  have k2 : 0 < d - c := by by_contra! h; nlinarith
  have hd : 0 < d := by linarith
  have hnr : ∀ x ∈ Ioo x₁ x₂, 0 < 1 - c * x ∧ |d * x / (1 - c * x)| < 1 := fun x hx => by
    have h4 : (d + c) * x < 1 := by rw [← hdc]; exact mul_lt_mul_of_pos_left hx.2 k1
    have h5 : -1 < (d - c) * x := by rw [← hdc']; exact mul_lt_mul_of_pos_left hx.1 k2
    have h3 : 0 < 1 - c * x := by nlinarith
    refine ⟨h3, abs_lt.2 ⟨?_, ?_⟩⟩
    · rw [lt_div_iff₀ h3]; linarith
    · rw [div_lt_iff₀ h3]; linarith
  have hsub : Icc l r ⊆ Ioo x₁ x₂ := fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  -- the room
  obtain ⟨δ, hδ, hroom⟩ : ∃ δ : ℝ, 1 < δ ∧ ∀ x ∈ Icc l r, δ * |d * x / (1 - c * x)| < 1 := by
    have hc : ContinuousOn (fun x : ℝ => |d * x / (1 - c * x)|) (Icc l r) := fun x hx =>
      (ContinuousAt.abs (ContinuousAt.div (continuous_const.mul continuous_id).continuousAt
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt (hnr x (hsub hx)).1.ne')).continuousWithinAt
    obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hl0.le, hr0.le⟩ hc
    set ρ := |d * z / (1 - c * z)| with hρ
    have h3 : ρ < 1 := (hnr z (hsub hz)).2
    have h0 : 0 ≤ ρ := abs_nonneg _
    refine ⟨2 / (1 + ρ), by rw [lt_div_iff₀ (by linarith)]; linarith, fun x hx => ?_⟩
    have h4 : |d * x / (1 - c * x)| ≤ ρ := hm hx
    calc 2 / (1 + ρ) * |d * x / (1 - c * x)| ≤ 2 / (1 + ρ) * ρ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hδ0 : 0 < δ := one_pos.trans hδ
  have hD : 0 < d * δ := mul_pos hd hδ0
  have hden : ∀ s ∈ Ioo (-δ) δ, 0 < d * δ + c * s := fun s hs => by
    nlinarith [mul_pos k1 (show 0 < δ + s by linarith [hs.1]), mul_pos k2 (show 0 < δ - s by linarith [hs.2])]
  have hmd : ∀ z : ℂ, ((d * δ : ℝ) : ℂ) + c * (z - (0 : ℝ)) ≠ 0 → DifferentiableAt ℂ (mv 0 c (d * δ)) z := fun z hz => by
    have : mv 0 c (d * δ) = fun ζ : ℂ => (ζ - (0 : ℝ)) / (((d * δ : ℝ) : ℂ) + c * (ζ - (0 : ℝ))) := rfl
    rw [this]; exact DifferentiableAt.div (by fun_prop) (by fun_prop) hz
  have hnd : ∀ z : ℂ, 1 - (c : ℂ) * z ≠ 0 → DifferentiableAt ℂ (nv c (d * δ)) z := fun z hz => by
    have : nv c (d * δ) = fun ζ : ℂ => ((d * δ : ℝ) : ℂ) * ζ / (1 - c * ζ) := rfl
    rw [this]; exact DifferentiableAt.div (by fun_prop) (by fun_prop) hz
  have hnu : ∀ z ∈ H, 1 - (c : ℂ) * z ≠ 0 := fun z hz h => by
    have hz' : 0 < z.im := hz
    have e1 := congrArg Complex.im h
    have e2 := congrArg Complex.re h
    simp at e1 e2
    rcases e1 with e1 | e1
    · rw [e1] at e2; simp at e2
    · exact hz'.ne' e1
  have hnR : ∀ x ∈ Ioo x₁ x₂, 1 - (c : ℂ) * (x : ℂ) ≠ 0 := fun x hx h => (hnr x hx).1.ne' (by exact_mod_cast h)
  refine ⟨mv 0 c (d * δ), nv c (d * δ), δ, hδ, ⟨fun z hz => hmd z (mv_den hD hz), fun t ht => hmd t ?_, fun z hz => ?_, fun t ht => ?_, ?_,
    fun z hz => nv_mv hD (mv_den hD hz), fun z hz => hnd z (hnu z hz), fun x hx => hnd x (hnR x hx), fun z hz => ?_,
    fun z hz => mv_nv hD (hnu z hz), fun x hx => mv_nv hD (hnR x hx)⟩, fun x hx => ?_⟩
  · have := (hden t ht).ne'
    rw [Complex.ofReal_zero, sub_zero]; exact_mod_cast this
  · show 0 < (mv 0 c (d * δ) z).im
    rw [mv_im]; exact div_pos (mul_pos hD hz) (Complex.normSq_pos.2 (mv_den hD hz))
  · have h3 := hden t ht
    refine ⟨t / (d * δ + c * t), ⟨?_, ?_⟩, mv_zero_real t⟩
    · rw [lt_div_iff₀ h3]
      have : 0 < (d - c) * (t - x₁ * (d * δ + c * t)) := by
        have : (d - c) * (t - x₁ * (d * δ + c * t)) = d * (δ + t) := by linear_combination (-(d * δ + c * t)) * hdc'
        rw [this]; exact mul_pos hd (by linarith [ht.1])
      linarith [(mul_pos_iff_of_pos_left k2).1 this]
    · rw [div_lt_iff₀ h3]
      have : 0 < (d + c) * (x₂ * (d * δ + c * t) - t) := by
        have : (d + c) * (x₂ * (d * δ + c * t) - t) = d * (δ - t) := by linear_combination (d * δ + c * t) * hdc
        rw [this]; exact mul_pos hd (by linarith [ht.2])
      linarith [(mul_pos_iff_of_pos_left k1).1 this]
  · simp [mv]
  · show 0 < (nv c (d * δ) z).im
    rw [nv_im]; exact div_pos (mul_pos hD hz) (Complex.normSq_pos.2 (hnu z hz))
  · refine ⟨d * δ * x / (1 - c * x), abs_lt.1 ?_, nv_real x⟩
    have h3 : d * δ * x / (1 - c * x) = δ * (d * x / (1 - c * x)) := by ring
    rw [h3, abs_mul, abs_of_pos hδ0]; exact hroom x hx

end IGBlueprint.Lib.N37_4Fin
