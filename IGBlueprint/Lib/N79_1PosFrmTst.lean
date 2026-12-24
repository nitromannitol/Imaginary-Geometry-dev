import IGBlueprint.Lib.N79_1PosFrmVar
import IGBlueprint.Lib.N79_1PosFldVan
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N21_3Var
import InteractingSLE.GFF.LocalSets.BoundaryVanishing

/-!
# `RemainderStep` of 79.1: tests for the remainder in the coordinate of the strip

`Rd`: a window `O` of the strip on which `E` is injective. `tst z`: the bump at `z` of radius `k * edge s z` and mass 1. For the field `h` of `U`
and its part `v` in `E O` the pairings with `tst z` have variance at most `var1 k`, and they tend weakly to 0 when `z` goes to an edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper InteractingSLE.GFF IGBlueprint.Lib.N4_1
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N79_2 (Cover strip isOpen_strip)
open IGBlueprint.Lib.N79_1Pos.Fld (edge)

variable {s k : ℝ} {E σ : ℂ → ℂ} {U O : Window}

structure Rd (s : ℝ) (E σ : ℂ → ℂ) (U O : Window) : Prop where
  adm : ZBAdmissible U
  cov : Cover s E σ
  img : (U : Set ℂ) = E '' strip s
  sub : points O ⊆ strip s
  inj : InjOn E (points O)

/-- The image of the window. -/
def Rd.W (H : Rd s E σ U O) : Window := imgWin O E (H.cov.diff.mono H.sub) H.inj

theorem Rd.bij (H : Rd s E σ U O) : IsConformalBijection E (O : Set ℂ) (H.W : Set ℂ) := bij_imgWin (H.cov.diff.mono H.sub) H.inj

theorem Rd.le (H : Rd s E σ U O) : H.W ≤ U := fun z hz => by
  rw [← SetLike.mem_coe, H.img]; exact image_mono H.sub hz

theorem Rd.admW (H : Rd s E σ U O) : ZBAdmissible H.W := zbAdmissible_mono H.le H.adm

/-- A test, carried to the image. -/
def Rd.psh (H : Rd s E σ U O) (ψ : Test O) : Test H.W := confPushTest H.bij ψ

theorem Rd.int_psh (H : Rd s E σ U O) (ψ : Test O) (f : ℂ → ℝ) : ∫ y, f y * H.psh ψ y = ∫ x, f (E x) * ψ x :=
  integral_mul_confPushTest H.bij ψ f

theorem Rd.supp (H : Rd s E σ U O) (ψ : Test O) : tsupport (H.psh ψ : ℂ → ℝ) ⊆ E '' tsupport (ψ : ℂ → ℝ) := by
  have hc : IsCompact (E '' tsupport (ψ : ℂ → ℝ)) :=
    ψ.hasCompactSupport.isCompact.image_of_continuousOn ((H.cov.diff.mono H.sub).continuousOn.mono ψ.tsupport_subset)
  refine closure_minimal (fun y hy => ?_) hc.isClosed
  have hy1 : y ∈ (H.W : Set ℂ) := (H.psh ψ).tsupport_subset (subset_tsupport _ hy)
  obtain ⟨x, hx, rfl⟩ := hy1
  have h1 := confPush_apply_image (H.cov.diff.mono H.sub) H.inj (fun z hz => H.cov.deriv_ne_zero (H.sub hz)) ψ hx
  refine ⟨x, subset_tsupport _ fun h0 => hy ?_, rfl⟩
  rw [h0] at h1
  have h2 : ‖deriv E x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (H.cov.deriv_ne_zero (H.sub hx)))
  exact (mul_eq_zero.1 h1).resolve_right h2

theorem edge_half (s : ℝ) (z : ℂ) : edge s z ≤ s / 2 := by
  unfold edge
  rcases le_total z.re (s / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- The points with a full bump. -/
def full (s k : ℝ) (O : Window) : Set ℂ := {z | 0 < k * edge s z ∧ closedBall z (k * edge s z) ⊆ (O : Set ℂ)}

open Classical in
/-- The bump at `z` of radius `k * edge s z` and mass 1. -/
def tst (s k : ℝ) (O : Window) (z : ℂ) : Test O :=
  if h : 0 < k * edge s z ∧ closedBall z (k * edge s z) ⊆ (O : Set ℂ) then
    ((k * edge s z) ^ 2 * bumpMass)⁻¹ • bumpTest z h.1 h.2 else 0

/-- The variance bound. -/
def var1 (k : ℝ) : ℝ := var0 / (k * bumpMass ^ 2)

theorem var1_nonneg (hk : 0 < k) : 0 ≤ var1 k := div_nonneg var0_nonneg (by have := bumpMass_pos; positivity)

theorem Rd.cov_tst (H : Rd s E σ U O) (hk : 0 < k) (hk2 : k ≤ 1 / 2) (hks : k * s ≤ 6) (z : ℂ) :
    zeroGFFTestCov U (testIncl H.W U (H.psh (tst s k O z))) (testIncl H.W U (H.psh (tst s k O z))) ≤ var1 k := by
  by_cases h : 0 < k * edge s z ∧ closedBall z (k * edge s z) ⊆ (O : Set ℂ)
  · set δ := k * edge s z with hδ
    set b := (δ ^ 2 * bumpMass)⁻¹ with hb
    set χ := testIncl H.W U (H.psh (bumpTest z h.1 h.2)) with hχ
    have he : 0 < edge s z := by
      have := h.1; by_contra h0; exact absurd this (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.1 h0)))
    have e1 : testIncl H.W U (H.psh (tst s k O z)) = b • χ := by
      unfold tst
      rw [dite_eq_left h, hχ, ← map_smul]
      congr 1
      exact map_smul (confPushTest H.bij) _ _
    have hcov := cov_bump H.adm H.cov H.img (z := z) h.1 (by nlinarith [edge_half s z]) (by nlinarith) (χ := χ) (fun f => by
      rw [hχ, coe_testIncl H.le, H.int_psh, coe_bumpTest])
    have h2 : zeroGFFTestCov U (b • χ : Test U) (b • χ : Test U) = b ^ 2 * zeroGFFTestCov U χ χ := by
      rw [zeroGFFTestCov_eq_inner H.adm, zeroGFFTestCov_eq_inner H.adm, N21_3.zbRiesz_smulV H.adm, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [e1, h2]
    have hm := bumpMass_pos
    have hδ0 := h.1
    calc b ^ 2 * zeroGFFTestCov U χ χ ≤ b ^ 2 * (var0 * δ ^ 3 * edge s z) := by gcongr
      _ = var1 k := by
        rw [hb, var1, hδ]; field_simp
  · have e1 : testIncl H.W U (H.psh (tst s k O z)) = 0 := by
      unfold tst
      rw [dite_eq_right h]
      show testIncl H.W U (confPushTest H.bij 0) = 0
      rw [map_zero, map_zero]
    rw [e1]
    have : zeroGFFTestCov U ((0 : Test U) : ℂ → ℝ) ((0 : Test U) : ℂ → ℝ) = 0 :=
      zeroGFFTestCov_zero_zero _
    rw [this]; exact var1_nonneg hk

theorem supp_tst {z : ℂ} : tsupport (tst s k O z : ℂ → ℝ) ⊆ {w | w ∈ closedBall z (k * edge s z) ∧ w ∈ points O} := by
  refine fun w hw => ⟨?_, (tst s k O z).tsupport_subset hw⟩
  by_cases h : 0 < k * edge s z ∧ closedBall z (k * edge s z) ⊆ (O : Set ℂ)
  · refine tsupport_bumpFun_subset h.1 (closure_mono (fun v hv => ?_) hw)
    intro h0
    refine hv ?_
    show tst s k O z v = 0
    unfold tst
    rw [dite_eq_left h]
    show _ * bumpFun z _ v = 0
    rw [h0, mul_zero]
  · exfalso
    have h0 : (tst s k O z : ℂ → ℝ) = 0 := by unfold tst; rw [dite_eq_right h]; rfl
    rw [h0, tsupport_zero] at hw
    exact hw

/-- Near an edge the carried tests leave a compact set. -/
theorem Rd.leave (H : Rd s E σ U O) (hk : 0 < k) (hk2 : k ≤ 1 / 2) {l : Filter ℂ} (hl : Tendsto (edge s) l (𝓝 0)) {C : Set ℂ} (hC : IsCompact C)
    (hCU : C ⊆ (U : Set ℂ)) : ∀ᶠ z in l, Disjoint C (E '' tsupport (tst s k O z : ℂ → ℝ)) := by
  obtain ⟨ε, hε, hK⟩ := compact_edge H.cov hC (hCU.trans H.img.le)
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε))] with z hz
  refine disjoint_right.2 ?_
  rintro _ ⟨w, hw, rfl⟩ hwC
  obtain ⟨h1, h2⟩ := supp_tst hw
  have h3 := hK w (H.sub h2) hwC
  have h4 : |(w - z).re| ≤ k * edge s z := (Complex.abs_re_le_norm (w - z)).trans (by rwa [mem_closedBall, dist_eq_norm] at h1)
  rw [Complex.sub_re, abs_le] at h4
  have h6 : 0 ≤ k * edge s z := dist_nonneg.trans (mem_closedBall.1 h1)
  have h7 : k * edge s z ≤ ε / 4 := by
    rcases le_total 0 (edge s z) with h | h
    · nlinarith
    · nlinarith
  rcases min_choice z.re (s - z.re) with a | a
  · have a' : edge s z = z.re := a
    linarith [h3.1]
  · have a' : edge s z = s - z.re := a
    linarith [h3.2]

end IGBlueprint.Lib.N79_1Pos.Frm
