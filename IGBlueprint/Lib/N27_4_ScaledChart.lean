import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4_CapOrientation

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper.RS (shiftDrive)

theorem scaled_chart {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ : ℝ} {σ : ℝ}
    {h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁}
    {K' : Set ℂ} {F G J : ℂ → ℂ} {ε : ℝ} {q : ℚ}
    (he : 0 < ε) (hi : InjOn J (ball 0 (2*ε))) (hg : CapInverse J G ε q)
    (hk : IsCompact K') (hs : K' ⊆ K) (hm : MapsTo F (halfDisk 4) K')
    (heq : ∀ z ∈ halfDisk 4, f (F z) = h.shore (G z)) :
    CapChart h K' F G := by
  have h4 : halfDisk 4 ⊆ ball (0:ℂ) 4 := fun z hz => hz.2
  have hmem : ∀ x ∈ Ioo (-4:ℝ) 4, (x:ℂ) ∈ ball (0:ℂ) 4 := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  have c : CapRead h K' F G :=
    { cpt := hk, sub := hs, maps := hm, G_diff := hg.diff, G_H := hg.upper, G_real := hg.real
      G_mono := hg.mono
      G_inj := hg.inj.mono (union_subset h4 (by rintro _ ⟨x, hx, rfl⟩; exact hmem x hx))
      eq := heq }
  have hG0 : G 0 = 0 := by
    have h0 : (0:ℂ) ∈ ball (0:ℂ) 4 := mem_ball_self (by norm_num)
    have h1 := hg.eq 0 h0
    rw [mul_zero, zero_add] at h1
    exact hi (ball_subset_ball (by linarith) (hg.into h0)) (mem_ball_self (by linarith)) h1
  have h0 := c.spec c.zero_mem
  have h1 := h0.2.1
  rw [hG0, h.shore_zero] at h1
  have hF0 : extH F 0 = a s₀ := by
    rw [h.land]; exact h.f_inj (c.ext_H c.zero_mem) (h.K_sub h.land_mem) h1
  have hy : ∀ n : ℕ, I * ((1/((n:ℝ)+1) : ℝ) : ℂ) ∈ halfDisk 4 := by
    intro n
    have hp : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have hle : 1/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    refine ⟨?_, ?_⟩
    · change 0 < (I * ((1/((n:ℝ)+1) : ℝ) : ℂ)).im
      rw [Complex.I_mul_im, Complex.ofReal_re]; exact hp
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hp]
      linarith
  have hlim : Tendsto (fun n : ℕ => I * ((1/((n:ℝ)+1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h3 := h2.const_mul I
    simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using h3
  refine { c with tip := ⟨fun n => I * ((1/((n:ℝ)+1) : ℝ) : ℂ), hy, hlim, ?_⟩ }
  rw [← hF0]
  exact h0.2.2.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hy n).1⟩)

end IGBlueprint.Lib.N27_4
