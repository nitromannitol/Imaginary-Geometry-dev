import IGBlueprint.Lib.ExtMillerWuCx
import IGBlueprint.Lib.ExtMillerWuOcc

/-!
# Miller–Wu, intersection dimension: the sum for a finite-force evolution
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Dimension
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

theorem gw_congr {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hW' : Continuous W') (hW0' : W' 0 = 0) {T : ℝ}
    (hT : 0 ≤ T) (h : EqOn W W' (Icc 0 T)) {M : ℕ} (a : ℝ) {n i : ℕ} (hi : i < gN M n) :
    gw M a T W n i = gw M a T W' n i := by
  have hz := (gz_facts M n i hi).1
  have h1 : ∀ z ∈ QuantumZipper.H, fwdMapInv W T z = fwdMapInv W' T z := fun z hz =>
    ExtBeffara.fwdMapInv_congr hW hW0 hW' hW0' hT h hz
  have h2 : deriv (fwdMapInv W T) (gz M n i) = deriv (fwdMapInv W' T) (gz M n i) :=
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (QuantumZipper.isOpen_H.mem_nhds hz) h1)
  unfold gw dV
  rw [h1 _ hz, h2]

/-- The rational times. -/
def qt (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞}
  {κ r : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- **The one-point sums along the evolution.** -/
theorem evo_sum [IsProbabilityMeasure P] (hκ : 0 < κ) (hr : 0 ≤ r) (hrz : 0 ≤ rsZeta κ r) (hlam : 0 < rsLam κ r) {α : ℝ}
    (hs : 1 < α + rsLam κ r - gg κ r) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤) :
    ∀ᵐ ω ∂P, ∀ (q u : ℚ) (M n : ℕ), 0 < M → (∀ s : ℝ≥0, qt q ≤ s → s ≤ qt q + qt u →
      GapsGE (1 / ((n : ℝ) + 1)) (W s ω) (fun i => VL i s ω) (fun i => VR i s ω)) →
      ∑' p : GI M, ENNReal.ofReal (gw M (rsLam κ r) (qt u) (drA (W · ω) (qt q)) p.1 p.2) *
        ENNReal.ofReal ((gR M p - gL M p) ^ α) ≠ ∞ := by
  refine ae_all_iff.2 fun q => ae_all_iff.2 fun u => ae_all_iff.2 fun M => ae_all_iff.2 fun n => ?_
  by_cases hM : 0 < M
  swap; · exact Eventually.of_forall fun ω h => absurd h hM
  obtain ⟨X, hXm, μ, hμ, hμB, hac, hid⟩ := exists_brownian_localization hκ hE (qt q) (qt u) (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  have h1 := (gb_cB hμB).upper_sum hκ hr hrz hlam hs (qt u) hM
  filter_upwards [ae_of_ae_map hXm.aemeasurable (hac.ae_le h1), hid, hζ, hE.2.2.2.2] with ω h2 h3 h4 h5 _ hg
  have hu : {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} = univ := by ext t; simp [h4]
  have hWc : Continuous (W · ω) := by
    have := h5.2.2.2.1; rwa [hu, continuousOn_univ] at this
  have key : ∀ t ≤ qt u, W (qt q + t) ω - W (qt q) ω = √κ * (X ω).1 t := fun t ht =>
    h3 t ht (by rw [h4]; exact ENNReal.coe_lt_top) fun s h6 h7 => hg s h6 (h7.trans (by gcongr))
  have hX0 : √κ * (X ω).1 0 = 0 := by rw [← key 0 zero_le, add_zero, sub_self]
  have hX0' : (X ω).1 0 = 0 := (mul_eq_zero.1 hX0).resolve_left (Real.sqrt_pos.2 hκ).ne'
  have hEq : EqOn (drA (W · ω) (qt q)) (drive κ cB (X ω)) (Icc 0 (qt u : ℝ)) := fun t ht => by
    have h8 := key t.toNNReal (NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ht.1]; exact ht.2))
    show W (qt q + t.toNNReal) ω - W (qt q) ω = √κ * ((X ω).1 t.toNNReal - (X ω).1 0)
    rw [h8, hX0', sub_zero]
  rw [sum_eq]
  have e : ∀ m, ∑ i ∈ Finset.range (gN M m), ENNReal.ofReal (gw M (rsLam κ r) (qt u) (drA (W · ω) (qt q)) m i) =
      ∑ i ∈ Finset.range (gN M m), ENNReal.ofReal (gw M (rsLam κ r) (qt u) (drive κ cB (X ω)) m i) := fun m =>
    Finset.sum_congr rfl fun i hi => by
      rw [gw_congr (drA_cont hWc _) (drA_zero _ _) ((gb_cB hμB).dc κ _) ((gb_cB hμB).d0 κ _) (qt u).coe_nonneg hEq _
        (Finset.mem_range.1 hi)]
  simp only [e]
  exact h2

end IGBlueprint.Lib.ExtMillerWu
