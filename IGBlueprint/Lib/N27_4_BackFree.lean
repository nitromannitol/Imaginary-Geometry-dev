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

theorem back_free {W : ℝ → ℝ} {η : ℝ → ℂ}
    (hg : IsLoewnerTrace W η) (hc : Continuous W) (hz : W 0 = 0)
    {R T σ : ℝ} (hr : 0 < R) (ht : R ≤ T) (hs : σ = 1 ∨ σ = -1)
    (hi : InjOn η (Ici 0))
    (hh : ∀ u : ℝ, 0 < u → (η u).im = 0 → 0 < σ * (η u).re)
    (hb : Banks W η σ R (η R).re) {x : ℝ} (hx : σ * x < 0) :
    (x : ℂ) ∉ closure (fwdHull (shiftDrive W R) (T - R)) := by
  obtain ⟨hγ, hcomp⟩ := hg.isLoewnerTrace_shift_and_extendFrom hc hz hr.le
  have hne : ∀ u : ℝ, 0 ≤ u → ∀ v : ℝ, σ * v < 0 →
      loewnerTip (shiftDrive W R) u ≠ (v:ℂ) := by
    intro u hu v hv h
    have h1 : extendFrom ZH (fwdMapInv W R) (v:ℂ) = η (R + u) := by
      rw [← h]; exact hcomp u hu
    rcases hb.back v hv with ⟨ρ, hρ, h2⟩ | ⟨y, hy, h2⟩
    · have h3 : ρ = R + u := hi (le_of_lt hρ.1 : ρ ∈ Ici (0:ℝ))
        (show R + u ∈ Ici (0:ℝ) from by rw [mem_Ici]; linarith) (h2.symm.trans h1)
      linarith [hρ.2]
    · have h3 : η (R+u) = (y:ℂ) := h1.symm.trans h2
      have h4 := hh (R+u) (by linarith) (by rw [h3]; simp)
      rw [h3, Complex.ofReal_re] at h4
      linarith
  have hcpt : IsCompact (loewnerTip (shiftDrive W R) '' Icc 0 (T - R)) :=
    isCompact_Icc.image_of_continuousOn (hγ.2.1.mono Icc_subset_Ici_self)
  rw [hγ.2.2 (T - R) (sub_nonneg.2 ht)]
  have hcont : Continuous fun t : ℝ => ((x - σ * t : ℝ) : ℂ) := by fun_prop
  refine Sec7.Lemma76Exit.notMem_closure_fillH_of_ray hcpt
    (X := (fun t : ℝ => ((x - σ * t : ℝ) : ℂ)) '' Ici 0)
    (isPreconnected_Ici.image _ hcont.continuousOn) ?_ ?_ ⟨0, self_mem_Ici, by simp⟩
  · intro hbd
    obtain ⟨C, hC⟩ := hbd.exists_norm_le
    have ht0 : (0:ℝ) ≤ |C| + |x| + 1 := by positivity
    have h0 := hC _ ⟨|C| + |x| + 1, ht0, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs] at h0
    have h1 : |σ * (|C| + |x| + 1)| = |C| + |x| + 1 := by
      have h1' : |σ| = 1 := by rcases hs with h|h <;> simp [h]
      rw [abs_mul, h1', one_mul, abs_of_nonneg ht0]
    have h2 := abs_sub_abs_le_abs_sub (σ * (|C| + |x| + 1)) x
    rw [h1, abs_sub_comm] at h2
    linarith [le_abs_self C]
  · rintro _ ⟨t, ht', rfl⟩
    refine ⟨by simp, ?_⟩
    rintro ⟨u, hu, he⟩
    have hσ2 : σ * σ = 1 := by rcases hs with h|h <;> simp [h]
    have hv : σ * (x - σ * t) < 0 := by
      have e : σ * (x - σ * t) = σ * x - t := by
        linear_combination (-t) * hσ2
      rw [e]; rw [mem_Ici] at ht'; linarith
    exact hne u hu.1 _ hv he

end IGBlueprint.Lib.N27_4
