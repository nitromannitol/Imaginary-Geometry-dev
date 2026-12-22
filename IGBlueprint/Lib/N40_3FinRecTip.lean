import IGBlueprint.Lib.N40_3FinRecOpn

/-!
# Node 40.3: the tip chart of a cut disc with a given opening

`exists_tipO`: the tip chart of node 27.5 (`N27_5Fin.exists_tipN`), built with a given opening, on a scale at which the
image of the unit disc is as small as wanted.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im
open IGBlueprint.Lib.N30_2Fin (cell isOpen_cell isSimplyConnected_cell cell_subset)

variable {e : PlaneRay} {T τ : ℝ} {p : Seed} {V : Window}

/-- **A tip chart of a cut disc** with the given opening. -/
theorem exists_tipO (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) {c : ℂ} {ρ : ℝ}
    (hmem : e.η τ ∈ ball c ρ) (h0 : (0 : ℂ) ∉ ball c ρ) (hV : closure (ball c ρ) ⊆ points V)
    {o : Opening} (how : o.a = e.lifted p.ρ τ) (o2 : o.valid) (o3 : o.unforced) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (o4 : Clear o.word c₀) :
    ∃ (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (q : ℂ),
      (∀ a > 0, TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖k₀ z‖ < c₀) ∧
      BijOn (chartMap e τ o G) H (cell c ρ q (e.trace τ)) ∧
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
  have hoz : 0 < o.z.im := (N24_1Fin.geo_of_valid o2).z_pos
  obtain ⟨G₂, k₂, δ₂, C₂, e₂⟩ := C₁.change hoz (by rw [how]; rfl)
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
  have hsm' : ∀ z ∈ ball (0 : ℂ) 1, ‖k₂ (r * z)‖ < c₀ := fun z hz => hsm _ (by
    rw [scale_ball hr0]; exact ball_subset_ball ((one_lt_div hr0).2 hrr).le hz)
  refine ⟨fun u => G₂ (r * u), fun u => k₂ (r * u), δ₂ / r, ℓ₁, ℓ₂, ℓ₃, q, fun a ha => ?_, hsm', hB, fun ε hε => ?_⟩
  · have hδ : 1 < δ₂ / r := by rwa [one_lt_div hr0]
    refine ⟨C, ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩, ha, one_pos, hδ, how, o2, o3, outer_out C ha one_pos hδ,
      ⟨c₀, hc₀, o4, hsm'⟩, ?_⟩
    refine (outer_maps C ha one_pos hδ isClosed_closure fun u hu => ?_).mono_right hV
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

end IGBlueprint.Lib.N40_3Fin
