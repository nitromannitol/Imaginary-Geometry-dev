import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4StageLanding
import QuantumZipper.Proofs.Loewner.CaraRZ

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4LandingBank IGBlueprint.N27_4CapBoundary
open QuantumZipper (fwdHull fwdMapInv Hbar)
open QuantumZipper.RS (shiftDrive)
local notation "ZH" => QuantumZipper.H

theorem front_interval {W : ℝ → ℝ} {η : ℝ → ℂ} {σ R ε a : ℝ} {p : ℂ}
    (hs : σ = 1 ∨ σ = -1) (hb : Banks W η σ R (η R).re)
    (hi : (η R).im = 0)
    (hc : ContinuousOn (extendFrom ZH (fwdMapInv W R)) Hbar)
    (h0 : η R ∈ closedBall p a)
    (he : extendFrom ZH (fwdMapInv W R) ((σ * ε : ℝ) : ℂ) ∈ closedBall p a)
    {x : ℝ} (hx : 0 < σ*x) (hx' : σ*x ≤ ε) :
    extendFrom ZH (fwdMapInv W R) (x : ℂ) ∈ closedBall p a := by
  have hσ2 : σ * σ = 1 := by rcases hs with h|h <;> simp [h]
  have hσσ : ∀ t : ℝ, σ * (σ * t) = t := fun t => by rw [← mul_assoc, hσ2, one_mul]
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ,
      ∀ t, D t = σ * (extendFrom ZH (fwdMapInv W R) ((σ * t : ℝ) : ℂ)).re := ⟨_, fun _ => rfl⟩
  have hDc : Continuous D := by
    have h1 : Continuous fun t : ℝ => extendFrom ZH (fwdMapInv W R) ((σ * t : ℝ) : ℂ) := by
      refine hc.comp_continuous (by fun_prop) (fun t => ?_)
      show 0 ≤ ((σ * t : ℝ) : ℂ).im
      rw [Complex.ofReal_im]
    rw [funext hD]
    exact continuous_const.mul (Complex.continuous_re.comp h1)
  have hfr : ∀ t : ℝ, 0 < t → ∃ y : ℝ, σ * (η R).re + t ≤ σ * y ∧
      extendFrom ZH (fwdMapInv W R) ((σ * t : ℝ) : ℂ) = (y : ℂ) := by
    intro t ht
    obtain ⟨y, hy, hey⟩ := hb.front (σ * t) (by rw [hσσ]; exact ht)
    rw [hσσ] at hy
    exact ⟨y, hy, hey⟩
  have hreal : ∀ t : ℝ, 0 < t → extendFrom ZH (fwdMapInv W R) ((σ * t : ℝ) : ℂ)
      = (((extendFrom ZH (fwdMapInv W R) ((σ * t : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    intro t ht
    obtain ⟨y, _, hey⟩ := hfr t ht
    rw [hey, Complex.ofReal_re]
  have htip : extendFrom ZH (fwdMapInv W R) ((σ * 0 : ℝ) : ℂ) = η R := by
    rw [mul_zero, Complex.ofReal_zero]; exact hb.tip
  have hD0 : D 0 = σ * (η R).re := by rw [hD, htip]
  have hDlt : ∀ t : ℝ, 0 < t → D 0 < D t := by
    intro t ht
    obtain ⟨y, hy, hey⟩ := hfr t ht
    have h1 : D t = σ * y := by rw [hD, hey, Complex.ofReal_re]
    rw [hD0, h1]; linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = σ * x := ⟨_, rfl⟩
  have hb0 : 0 < b := hbdef ▸ hx
  have hbε : b ≤ ε := hbdef ▸ hx'
  have hε0 : 0 < ε := hb0.trans_le hbε
  have hle : D b ≤ D ε := by
    by_contra hcon
    push Not at hcon
    have hmem : D ε ∈ Icc (D 0) (D b) := ⟨(hDlt ε hε0).le, hcon.le⟩
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hb0.le hDc.continuousOn hmem
    have hc0 : 0 < c := by
      rcases hc1.1.eq_or_lt with h|h
      · rw [← h] at hc2; exact absurd hc2 (hDlt ε hε0).ne
      · exact h
    have hcε : c ≠ ε := by
      intro h
      have h1 : c = b := le_antisymm hc1.2 (h.symm ▸ hbε)
      rw [h1] at hc2; exact absurd hc2 hcon.ne'
    have hre : (extendFrom ZH (fwdMapInv W R) ((σ * c : ℝ) : ℂ)).re
        = (extendFrom ZH (fwdMapInv W R) ((σ * ε : ℝ) : ℂ)).re := by
      have h1 := congrArg (fun u => σ * u) hc2
      simp only [hD, hσσ] at h1
      exact h1
    have heq : extendFrom ZH (fwdMapInv W R) ((σ * c : ℝ) : ℂ)
        = extendFrom ZH (fwdMapInv W R) ((σ * ε : ℝ) : ℂ) := by
      rw [hreal c hc0, hreal ε hε0, hre]
    have h2 := hb.front_inj (σ*c) (σ*ε) (by rw [hσσ]; exact hc0) (by rw [hσσ]; exact hε0) heq
    have h3 := congrArg (fun u => σ * u) h2
    simp only [hσσ] at h3
    exact hcε h3
  have hgap : 0 < D ε - D 0 := sub_pos.2 (hDlt ε hε0)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (D b - D 0) / (D ε - D 0) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ div_nonneg (sub_nonneg.2 (hDlt b hb0).le) hgap.le
  have hl1 : l ≤ 1 := by rw [hl]; exact (div_le_one hgap).2 (by linarith)
  have hk : l * (D ε - D 0) = D b - D 0 := by rw [hl]; exact div_mul_cancel₀ _ hgap.ne'
  have hcvx := (convex_closedBall p a) h0 he (sub_nonneg.2 hl1) hl0 (by ring : (1-l) + l = 1)
  have hσb : σ * b = x := by rw [hbdef, hσσ]
  have hFx : extendFrom ZH (fwdMapInv W R) (x : ℂ)
      = (1-l) • η R + l • extendFrom ZH (fwdMapInv W R) ((σ * ε : ℝ) : ℂ) := by
    rw [← hσb]
    refine Complex.ext ?_ ?_
    · have hb1 : (extendFrom ZH (fwdMapInv W R) ((σ * b : ℝ) : ℂ)).re = σ * D b := by
        rw [hD, hσσ]
      have he1 : (extendFrom ZH (fwdMapInv W R) ((σ * ε : ℝ) : ℂ)).re = σ * D ε := by
        rw [hD, hσσ]
      have h01 : (η R).re = σ * D 0 := by rw [hD0, hσσ]
      rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
        hb1, he1, h01]
      linear_combination (-σ) * hk
    · have hb2 : (extendFrom ZH (fwdMapInv W R) ((σ * b : ℝ) : ℂ)).im = 0 := by
        rw [hreal b hb0, Complex.ofReal_im]
      have he2 : (extendFrom ZH (fwdMapInv W R) ((σ * ε : ℝ) : ℂ)).im = 0 := by
        rw [hreal ε hε0, Complex.ofReal_im]
      rw [Complex.add_im, Complex.smul_im, Complex.smul_im, hb2, he2, hi]
      simp
  rw [hFx]; exact hcvx

end IGBlueprint.Lib.N27_4
