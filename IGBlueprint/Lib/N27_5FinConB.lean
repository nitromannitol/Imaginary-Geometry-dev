import IGBlueprint.Lib.N27_5FinHRTip
import IGBlueprint.Lib.N27_5FinConA

/-!
# Node 27.5, the conic side: a chart at a new tip and the caps

`exists_tipN`: the tip chart of a cut disc at all heights, with small preimages near the tip. `exists_cap`: an arc
which starts at the tip and stays in the component of the disc without the past lies in the image of one cap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im
open IGBlueprint.Lib.N30_2Fin (cell isOpen_cell isSimplyConnected_cell cell_subset)

variable {e : PlaneRay} {T τ : ℝ} {p : Seed} {V : Window}

/-- A set in the half-plane which is small near the start lies in one cap. -/
theorem exists_cap {u : ℝ → ℂ} {σ v : ℝ} (hσ : σ < v) (hc : ContinuousOn u (Ioc σ v)) (hu : ∀ y ∈ Ioc σ v, u y ∈ H)
    (h0 : Tendsto u (𝓝[>] σ) (𝓝 0)) {d : ℝ} (hd : 0 < d) : ∃ n : ℕ, ∀ y ∈ Ioc σ v, u y ∈ kcap (n + 1) d := by
  have hin : ∀ {w : ℂ}, w ∈ H → w ∈ ball (0 : ℂ) d → ∀ n : ℕ, w ∈ kcap (n + 1) d := fun {w} h1 h2 n => by
    have h3 : 0 < w.im := h1
    refine ⟨h3, ?_⟩
    have h4 := mem_ball_zero_iff.1 h2
    have h5 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h6 : ‖w‖ ^ 2 < d ^ 2 := pow_lt_pow_left₀ h4 (norm_nonneg _) two_ne_zero
    have h7 : (0 : ℝ) ≤ 2 * (n + 1) * w.im := by positivity
    linarith
  obtain ⟨s, hs, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h0 (ball_mem_nhds (0 : ℂ) hd))
  have hs : σ < s := hs
  set s' := min ((σ + s) / 2) v with hs'
  have a1 : σ < s' := lt_min (by linarith) hσ
  have a2 : s' < s := (min_le_left _ _).trans_lt (by linarith)
  have hsub : Icc s' v ⊆ Ioc σ v := fun y hy => ⟨a1.trans_le hy.1, hy.2⟩
  have hne : (Icc s' v).Nonempty := ⟨v, min_le_right _ _, le_rfl⟩
  obtain ⟨y₁, hy₁, h2⟩ := isCompact_Icc.exists_isMinOn hne (Complex.continuous_im.comp_continuousOn (hc.mono hsub))
  obtain ⟨y₂, hy₂, h3⟩ := isCompact_Icc.exists_isMaxOn hne ((hc.mono hsub).norm)
  have hm : 0 < (u y₁).im := hu y₁ (hsub hy₁)
  obtain ⟨n, hn⟩ := exists_nat_ge (‖u y₂‖ ^ 2 / (u y₁).im)
  refine ⟨n, fun y hy => ?_⟩
  rcases lt_or_ge y s' with h4 | h4
  · exact hin (hu y hy) (h1 ⟨hy.1, h4.trans a2⟩) n
  · have h5 : (u y₁).im ≤ (u y).im := h2 ⟨h4, hy.2⟩
    have h6 : ‖u y‖ ≤ ‖u y₂‖ := h3 ⟨h4, hy.2⟩
    have h7 : 0 < (u y).im := hu y hy
    refine ⟨h7, ?_⟩
    have h8 : ‖u y‖ ^ 2 = (u y).re ^ 2 + (u y).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h9 : ‖u y‖ ^ 2 ≤ ‖u y₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    have h10 : ‖u y₂‖ ^ 2 ≤ n * (u y₁).im := (div_le_iff₀ hm).1 hn
    have h11 : (n : ℝ) * (u y₁).im ≤ n * (u y).im := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n)
    have h12 : (0 : ℝ) ≤ n * (u y).im := by positivity
    have h13 : 0 < d ^ 2 := by positivity
    nlinarith

/-- **A tip chart of a cut disc**, as `exists_tipX`, with the neighbourhoods of the tip. -/
theorem exists_tipN (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) (hp : p.good) {c : ℂ} {ρ : ℝ}
    (hmem : e.η τ ∈ ball c ρ) (h0 : (0 : ℂ) ∉ ball c ρ) (hV : closure (ball c ρ) ⊆ points V) :
    ∃ (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (q : ℂ),
      (∀ a > 0, TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a 1) ∧ BijOn (chartMap e τ o G) H (cell c ρ q (e.trace τ)) ∧
      ∀ ε > 0, ∃ s > 0, ball (e.η τ) s \ e.trace τ ⊆ chartMap e τ o G '' (H ∩ ball 0 ε) := by
  have hh := hull_trace hg hτ
  have hhul : hul 0 (N27_3K7.rcd e τ) = e.trace τ := by
    rw [N27_3K7.hul_eq]; simp
  have hcrv : N27_3K7.crv 0 e τ = e.η τ := by simp [N27_3K7.crv]
  obtain ⟨ψ, q, d1, d2, d3, d4, -⟩ := N27_3K7.common_chart (e := fun _ => e) (T := fun _ => T)
    (τ := fun _ => τ) (z := fun _ => 0) (fun _ => hN) (fun _ => hg) (fun _ => hτ) rfl (by rwa [hcrv]) (fun _ => h0)
    rfl
  rw [hhul] at d2
  obtain ⟨κ, δ₀, hδ₀, f1, f2, f3⟩ := d4 0
  have hbk : ∀ u, N27_3Fin.bank 0 (N27_3K7.rcd e τ) u = F (e.trace τ) (E (u - (e.U τ : ℂ))) := fun u => by
    rw [N27_3K7.bank_eq, add_zero]
  rw [Complex.ofReal_zero] at f2 f3
  have hb0 : ball ((0 : ℝ) : ℂ) δ₀ = ball (0 : ℂ) δ₀ := by rw [Complex.ofReal_zero]
  obtain ⟨G₁, k₁, δ₁, C₁, e₁⟩ := N27_3K4.exists_tip hg hτ d1 d2.injOn (fun u hu h => d3 0 hu (hhul ▸ h)) hδ₀
    (hb0 ▸ f1.diff.continuousOn) (fun u hu => f1.up u (hb0 ▸ hu.2) hu.1)
    (fun t ht => f1.real _ (hb0 ▸ ht) (by simp)) f2 (fun u hu => by rw [f3 hu, Function.comp_apply, hbk])
  -- the usable opening
  have hρ : -2 < p.ρ := hp.2
  obtain ⟨o, o1, o2, o3, c₀, hc₀, o4⟩ := exists_opening (w := -e.U τ) (x := e.X τ) (ρ := p.ρ) hN.X hρ
  have hoz : 0 < o.z.im := (N24_1Fin.geo_of_valid o2).z_pos
  have how : o.a = e.lifted p.ρ τ := by
    rw [o1]; show _ = CircleWord.reciprocal (-e.U τ) (-(e.U τ + e.X τ)) p.ρ
    congr 1; ring
  obtain ⟨G₂, k₂, δ₂, C₂, e₂⟩ := C₁.change hoz (by rw [o1]; rfl)
  -- the scale
  have hkc : ContinuousAt k₂ 0 := by
    have := C₂.chart.flat.diff.continuousOn
    rw [Complex.ofReal_zero] at this
    exact this.continuousAt (ball_mem_nhds _ C₂.chart.pos)
  obtain ⟨r₁, hr₁, hsm⟩ := Metric.eventually_nhds_iff_ball.1
    (hkc.norm.eventually_lt continuousAt_const (show ‖k₂ 0‖ < c₀ by rw [C₂.chart.zero, norm_zero]; exact hc₀))
  set r := min δ₂ r₁ / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min C₂.chart.pos hr₁)
  have hrd : r < δ₂ := by have := min_le_left δ₂ r₁; have := C₂.chart.pos; linarith
  have hrr : r < r₁ := by have := min_le_right δ₂ r₁; linarith
  have C := tip_scale hr0 C₂
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, a3, b3, c3⟩ := C.exists_logs
  have hval : ∀ u ∈ H, chartMap e τ o (fun u => G₂ (r * u)) u = ψ (r * u) := fun u hu => by
    have h1 := (scale_H hr0).2 hu
    show phys (e.trace τ) o (G₂ (r * u)) = _
    rw [e₂ _ h1, e₁ _ h1]
  have hbij : BijOn (fun u : ℂ => (r : ℂ) * u) H H := by
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    refine ⟨fun u hu => (scale_H hr0).2 hu, fun u _ v _ h => mul_left_cancel₀ hrc h, fun u hu =>
      ⟨(r : ℂ)⁻¹ * u, ?_, by simp only; rw [mul_inv_cancel_left₀ hrc]⟩⟩
    rw [← scale_H hr0, mul_inv_cancel_left₀ hrc]; exact hu
  have hB : BijOn (chartMap e τ o fun u => G₂ (r * u)) H (cell c ρ q (e.trace τ)) :=
    (d2.comp hbij).congr fun u hu => (hval u hu).symm
  refine ⟨o, fun u => G₂ (r * u), fun u => k₂ (r * u), δ₂ / r, ℓ₁, ℓ₂, ℓ₃, q, fun a ha => ?_, hB, fun ε hε => ?_⟩
  · have hδ : 1 < δ₂ / r := by rwa [one_lt_div hr0]
    refine ⟨C, ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩, ha, one_pos, hδ, how, o2, o3, outer_out C ha one_pos hδ,
      ⟨c₀, hc₀, o4, fun z hz => hsm _ ?_⟩, ?_⟩
    · rw [scale_ball hr0]
      exact ball_subset_ball ((one_lt_div hr0).2 hrr).le hz
    · refine (outer_maps C ha one_pos hδ isClosed_closure fun u hu => ?_).mono_right hV
      exact subset_closure (cell_subset _ _ _ _ (hB.mapsTo hu)).1
  · obtain ⟨s, hs, d5⟩ := N27_5FinHR.tip_onto hN hg hτ (d4 0) (mul_pos hr0 hε)
    refine ⟨s, hs, fun y hy => ?_⟩
    obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := d5 hy
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have h1 : (r : ℂ) * ((r : ℂ)⁻¹ * u) = u := mul_inv_cancel_left₀ hrc u
    have h2 : (r : ℂ)⁻¹ * u ∈ H := by rw [← scale_H hr0, h1]; exact hu
    refine ⟨(r : ℂ)⁻¹ * u, ⟨h2, ?_⟩, by rw [hval _ h2, h1]⟩
    have h3 := (scale_ball (u := (r : ℂ)⁻¹ * u) (δ := r * ε) hr0).1 (by rw [h1]; exact hu')
    rwa [mul_div_cancel_left₀ _ hr0.ne'] at h3

end IGBlueprint.Lib.N27_5Fin
