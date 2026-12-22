import IGBlueprint.Lib.N33_1FinArDet
import InteractingSLE.Spec.Dimension.Finite
import InteractingSLE.SLE8.SpaceFilling.InitialDisc
import InteractingSLE.Foundations.SLE.SpaceFilling.HitFinal

/-!
# Node 33.1: near an interior visit the future is an ordinary chord

`ae_fine`: at `K ≥ 8` the hull of an ordinary chord at a fixed time has a null boundary and contains a half-disc.
`ae_local`: by the bounded change of measure after rational times this holds for every evolution near every visit of
the open half-plane, because there all force gaps are positive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull fwdMapInv drive)
open QuantumZipper.RS (shiftDrive canonBM CPath)
open InteractingSLE (IsIntegratedSLEEvolution)
open InteractingSLE.Dimension (GapsGE)
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N33_1FinAr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N33_1FinHo
open IGBlueprint.Lib.N33_1Fin (real_cont real_zero)

local notation "ℍp" => QuantumZipper.H

variable {K : ℝ}

/-- The hull of the chain of `W` at duration `u` looks ordinary. -/
def Plain (W : ℝ → ℝ) (u : ℝ) : Prop :=
  volume (closure (ℍp \ fwdHull W u) \ (ℍp \ fwdHull W u)) = 0 ∧ InteractingSLE.HullContainsHalfBall W u

/-- **An ordinary chord at a fixed time.** -/
theorem ae_fine (hK : 8 ≤ K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {u : ℝ} (hu : 0 < u) : ∀ᵐ ω ∂P, Plain (drive K B ω) u := by
  rcases hK.eq_or_lt with rfl | hK
  · filter_upwards [InteractingSLE.SLE8.SpaceFilling.ae_volume_frontier_eq_zero hB hu.le,
      InteractingSLE.SLE8.ae_forall_hullContainsHalfBall_eight hB] with ω h1 h2
    refine ⟨measure_mono_null (fun z hz => ?_) h1, h2 u hu⟩
    exact ⟨hz.1, fun h => hz.2 (interior_subset h)⟩
  · have h3 : ∀ᵐ ω ∂P, ∀ t > (0 : ℝ), InteractingSLE.HullContainsHalfBall (drive K B ω) t := by
      obtain ⟨t₀, ht₀, h⟩ := InteractingSLE.exists_measure_hullContainsHalfBall_ne_zero_of_eight_lt hB hK
      exact InteractingSLE.ae_forall_hullContainsHalfBall_of_measure_ne_zero hB K ht₀ h
    filter_upwards [InteractingSLE.ae_volume_closure_diff_eq_zero hB hK hu.le, h3] with ω h1 h2
    exact ⟨h1, h2 u hu⟩

/-- The hull only depends on the driver up to its time. -/
theorem hull_congr {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hW' : Continuous W') (hW0' : W' 0 = 0)
    {u : ℝ} (hu : 0 ≤ u) (h : EqOn W W' (Icc 0 u)) : fwdHull W u = fwdHull W' u := by
  have h1 : ℍp \ fwdHull W u = ℍp \ fwdHull W' u := by
    rw [← QuantumZipper.RS.image_fwdMapInv_H hW hW0 hu, ← QuantumZipper.RS.image_fwdMapInv_H hW' hW0' hu]
    exact image_congr (QuantumZipper.RegCont.fwdMapInv_congr hW hW0 hW' hW0' h ⟨hu, le_rfl⟩)
  have hsub : ∀ V : ℝ → ℝ, fwdHull V u ⊆ ℍp := fun V _ hz => hz.1
  rw [← sdiff_sdiff_cancel_left (hsub W), h1, sdiff_sdiff_cancel_left (hsub W')]

/-- **The future near an interior visit is ordinary.** -/
theorem ae_local (hK : 8 ≤ K) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Stage} (hX : ∀ᵐ ω ∂P, Nice (X ω)) {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {𝓕 : Filtration ℝ≥0 mΩ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hE : IsIntegratedSLEEvolution K xL xR ρL ρR P 𝓕 (fun t ω => (X ω).W t) VL VR B fun ω => (X ω).life) :
    ∀ᵐ ω ∂P, Local (X ω) := by
  have hK0 : 0 < K := by linarith
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hloc := fun p : (ℚ × ℚ) × ℕ => InteractingSLE.Dimension.exists_brownian_localization hK0 hE
    (p.1.1 : ℝ).toNNReal (p.1.2 : ℝ).toNNReal (hδ p.2)
  choose Y hYm μ hμp hμB hac hYeq using hloc
  have hgood : ∀ p : (ℚ × ℚ) × ℕ, ∀ᵐ ω ∂P, 0 < (p.1.2 : ℝ) → Plain (drive K canonBM (Y p ω)) p.1.2 := fun p => by
    by_cases hp : 0 < (p.1.2 : ℝ)
    · have := hμp p
      exact (ae_of_ae_map (hYm p).aemeasurable ((hac p).ae_le (ae_fine hK (hμB p) hp))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hp
  filter_upwards [ae_all_iff.2 hgood, ae_all_iff.2 hYeq, hE.ae_forall_ne_of_mem_H, hE.2.2.2.2, hX] with ω hg hy hgap
    hp ha t ht hz
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < (X ω).life := fun s => by rw [ha.2.1]; exact ENNReal.coe_lt_top
  obtain ⟨hgL, hgR⟩ := hgap (X ω).η ha.1.1 t.toNNReal (hlt _) hz
  obtain ⟨ε, hε, hεgap⟩ := InteractingSLE.Dimension.exists_gap_half_lt hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
    (hlt t.toNNReal)
  have hevn : ∀ᶠ n : ℕ in atTop, (∀ i, 1 / ((n : ℝ) + 1) < |(X ω).W t.toNNReal - VL i t.toNNReal ω| / 2) ∧
      ∀ i, 1 / ((n : ℝ) + 1) < |(X ω).W t.toNNReal - VR i t.toNNReal ω| / 2 := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine (Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_)).and
      (Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_))
    · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgL i)))
    · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgR i)))
  obtain ⟨n, hnL, hnR⟩ := hevn.exists
  refine ⟨ε, hε, fun q u hq hqε hu hquε => ?_⟩
  have hkey : ∀ v : ℝ≥0, v ≤ (u : ℝ).toNNReal → (X ω).W ((q : ℝ).toNNReal + v) - (X ω).W (q : ℝ).toNNReal =
      Real.sqrt K * (Y ((q, u), n) ω).1 v := fun v hv => by
    refine hy ((q, u), n) v hv (hlt _) fun s hs1 hs2 => ?_
    have hsd : dist s t.toNNReal < ε := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ ht.le, abs_lt]
      have h1 := NNReal.coe_le_coe.2 hs1
      have h2 := NNReal.coe_le_coe.2 (hs2.trans (add_le_add_right hv _))
      rw [Real.coe_toNNReal _ hq] at h1
      rw [NNReal.coe_add, Real.coe_toNNReal _ hq, Real.coe_toNNReal _ hu.le] at h2
      constructor <;> linarith
    obtain ⟨hL, hR⟩ := hεgap s hsd
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rcases hL i with h | h
      · exact (hnL i).le.trans h.le
      · exact absurd h (hgL i)
    · rcases hR i with h | h
      · exact (hnR i).le.trans h.le
      · exact absurd h (hgR i)
  have hEq : EqOn (shiftDrive (X ω).realDriver q) (drive K canonBM (Y ((q, u), n) ω)) (Icc 0 u) := fun r hr => by
    have h1 := hkey r.toNNReal (Real.toNNReal_le_toNNReal hr.2)
    show (X ω).W ((q : ℝ) + r).toNNReal - (X ω).W (q : ℝ).toNNReal = _
    rw [Real.toNNReal_add hq hr.1]
    exact h1
  have hD : Continuous (drive K canonBM (Y ((q, u), n) ω)) :=
    QuantumZipper.RS.continuous_drive_path (Y ((q, u), n) ω).2
  have hS := QuantumZipper.RS.continuous_shiftDrive (real_cont ha) (q : ℝ)
  have hD0 : drive K canonBM (Y ((q, u), n) ω) 0 = 0 := by
    rw [← hEq ⟨le_rfl, hu.le⟩, QuantumZipper.RS.shiftDrive_zero]
  have hH := hull_congr hS (QuantumZipper.RS.shiftDrive_zero _ _) hD hD0 hu.le hEq
  have h2 := hg ((q, u), n) hu
  unfold Plain InteractingSLE.HullContainsHalfBall at h2
  unfold Fine rim InteractingSLE.HullContainsHalfBall
  rw [hH]
  exact h2

end IGBlueprint.Lib.N33_1FinAr
