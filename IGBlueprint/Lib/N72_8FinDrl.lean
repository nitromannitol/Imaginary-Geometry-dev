import IGBlueprint.Lib.N72_8FinDrlDsc

/-!
# Node 72.8, `LineRay`

`line_ray`: countably many small discs and levels of `disc_ray`. `lineRay`: the two wall lines are conic lines of the angles `s.θ + π`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Drl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_4Fin (Phys)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_4Fin (srcP src_facts)
open IGBlueprint.Lib.N55_1Fin (wa wc)
open Dry

/-- **One line**, for almost every field of the plane and ALL half-plane fields. -/
theorem line_ray {p : Seed} (hp : p.good) (hq : p.q < 4) {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray} (F : N54_2Fin.Frame p Φ S) (α : ℝ) {j : Dsc} (hj : j.ok)
    {z : ℕ → ℂ} (hz : denseList hWin z) : ∀ᵐ g ∂N28_4Fin.plaw p, ∀ (b : Steps) (G : HField),
      restrictField (win uB) G = coordField (win uB) j.to (fun _ => 0) (chi p.q) ((sheetAt j.1.1 j.1.2).field (sheetWin j.1.1) p g) →
      (∀ (m : ℤ) i, Phys p.q ((α * p.σ + m * p.r) / chi p.q) b (z i) G) → ∀ s, Complex.exp ((sheets p α (S α g) 0).pos s) ∈ ball j.2.1 j.2.2 →
        ∃ m : ℤ, ∃ i, ∃ σ ∈ Lv p.q ((α * p.σ + m * p.r) / chi p.q) b (z i) G,
          Germ (fun v => j.back (Complex.exp ((sheets p α (S α g) 0).pos v))) (Xr p.q ((α * p.σ + m * p.r) / chi p.q) b (z i) G) s σ := by
  have hchi : 0 < chi p.q := N28_4Fin.chi_pos' ⟨hp.1, hq⟩
  have H : ∀ᵐ g ∂N28_4Fin.plaw p, ∀ (c : ℚ × ℚ) (ρ : ℚ) (m : ℤ), 0 < (ρ : ℝ) → ball (ratC c) ρ ⊆ ball j.2.1 j.2.2 → ∀ (b : Steps) (G : HField),
      restrictField (win uB) G = coordField (win uB) j.to (fun _ => 0) (chi p.q) ((sheetAt j.1.1 j.1.2).field (sheetWin j.1.1) p g) →
      (∀ i, Phys p.q ((α * p.σ + m * p.r) / chi p.q) b (z i) G) → ∀ s, (sheetAt j.1.1 j.1.2).marked (Background.plane p.r).U (S α g) s m →
        Complex.exp ((sheets p α (S α g) 0).pos s) ∈ ball (ratC c) (ρ / 4) → ∃ i, ∃ σ ∈ Lv p.q ((α * p.σ + m * p.r) / chi p.q) b (z i) G,
          Germ (fun v => j.back (Complex.exp ((sheets p α (S α g) 0).pos v))) (Xr p.q ((α * p.σ + m * p.r) / chi p.q) b (z i) G) s σ := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ρ => ae_all_iff.2 fun m => ?_
    by_cases h : 0 < (ρ : ℝ) ∧ ball (ratC c) ρ ⊆ ball j.2.1 j.2.2
    · filter_upwards [disc_ray hp hq F α hj hz h.1 h.2 m (N27_5Fin.angle_eq hchi.ne' α p.σ (m * p.r))] with g hg _ _ using hg
    · exact ae_of_all _ fun g h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [H, N28_4Fin.Rk.ae_sample_shift hp (N54_2Fin.frame_pair hp F α α) (N28_4Fin.Rk.ae_logProps hp hq)] with g h1 h2 b G hG hPh s hs
  obtain ⟨c, ρ, hρ, hcl, -, hmem⟩ := exists_ratball4 isOpen_ball hs (Complex.exp_ne_zero _)
  obtain ⟨e, he, i₀, hi₀⟩ := h2 0
  obtain ⟨m, hm⟩ := mark_of he hi₀ α s j.1.1 j.1.2
  exact ⟨m, h1 c ρ m hρ (ball_subset_closedBall.trans hcl) b G hG (hPh m) s hm hmem⟩

/-- **A wall line runs along a listed ray, at each time.** -/
theorem lineRay : LineRay := by
  intro p hp s j hj b hb z hz Ω _ P _ x G hx hGm hxl hGl hfit
  obtain ⟨-, -, -, hs, hr⟩ := src_facts hp
  have hg := hs.2.2.1
  have hk := N40_2Rep.sector_q_lt hs
  have hfl : flowing (dual p.K) := ⟨hg.1, hk⟩
  have hchi : chi (dual p.K) ≠ 0 := (N28_4Fin.chi_pos' hfl).ne'
  obtain ⟨Φ, S, F, hW⟩ := N54_3Fin.walls_step hg hk
  have hPh : ∀ᵐ ω ∂P, ∀ (m : ℤ) i, Phys (dual p.K) (((s.θ + π) * (srcP p).σ + m * (srcP p).r) / chi (dual p.K)) b (z i) (G ω) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun i => ae_of_ae_map hGm (hGl.ae_le (N43_4Fin.ae_phys hfl hb (hz.1 (mem_range_self i))))
  filter_upwards [ae_of_ae_map hx (hxl.ae_le (N40_3Fin.of_plaw hg (line_ray hg hk F (s.θ + π) hj hz))), ae_of_ae_map hx (hxl.ae_le hW), hPh, hfit] with ω h1 ⟨e1, e2⟩ h3 h4 τ hτ
  have hw : (wln p (x ω).rep s).pos = (sheets (srcP p) (s.θ + π) (S (s.θ + π) (x ω).rep) 0).pos := by
    cases s
    · have : Side.left.θ + π = 3 * π / 2 := by simp only [Side.θ, Side.sign]; ring
      rw [this]; show (wc (srcP p) (x ω).rep).pos = _; rw [e2]; rfl
    · have : Side.right.θ + π = π / 2 := by simp only [Side.θ, Side.sign]; ring
      rw [this]; show (wa (srcP p) (x ω).rep).pos = _; rw [e1]; rfl
  rw [hw] at hτ ⊢
  obtain ⟨m, i, σ, hσ, hE⟩ := h1 b (G ω) h4 h3 τ hτ
  have hφ : ((s.θ + π) * (srcP p).σ + m * (srcP p).r) / chi (srcP p).q = s.θ + π + lat p (-m) 0 / chi (dual p.K) := by
    show ((s.θ + π) * chi (dual p.K) + m * (srcP p).r) / chi (dual p.K) = _
    rw [hr]; unfold lat; push_cast; field_simp; ring
  rw [hφ] at hσ hE
  exact ⟨-m, 0, i, σ, hσ, hE⟩

end IGBlueprint.Lib.N72_8Fin.Drl
