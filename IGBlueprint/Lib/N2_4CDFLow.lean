import IGBlueprint.Lib.N2_4DistanceBound
import InteractingSLE.Spec.Zhan.StripNoncollisionGen

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N2_4
open InteractingSLE InteractingSLE.Aux25 InteractingSLE.Zhan

def scaleMass (α β : ℝ) := scaleFromZero α β (1/2) + scaleTop α β

theorem upper_scale {α β r : ℝ} (hβ : -1 < β) (hr : r ∈ Ioo 0 1) :
    scaleFn α β r ≤ scaleTop α β := by
  rcases le_total (1/2) r with h|h
  · exact scaleFn_le_scaleTop hβ ⟨h,hr.2.le⟩
  · exact (scaleFn_le_scaleFn hr ⟨by norm_num, by norm_num⟩ h).trans
      (scaleFn_le_scaleTop hβ ⟨le_rfl,by norm_num⟩)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {q ρ sk c x y a d R : ℝ} {N : ℝ≥0}

theorem measure_low_exit_le {b : ℝ} (hb : b ∈ Ioo 0 1) (hb₀ : -1 < 2 * (4 + ρ - q) / q) (hB : IsFilteredBrownianReal 𝓖 B Q)
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hq : 0 < q) (hsk : sk ^ 2 = q) (hc : 0 < c) (ha : a ∈ Ioo 0 1)
    (hα : 2 * (2 + ρ) / q < 1)
    (h0 : ((0, fun _ : Fin 1 => x, fun _ : Fin 0 => 0, y), 0) ∉ landingExit sk c a d R) :
    let α := 2 * (2 + ρ) / q
    let β := 2 * (4 + ρ - q) / q
    let Λ := pairState sk ρ c y x B
    (scaleMass α β - scaleFromZero α β b) *
        Q.real {ω | gapRatio sk 0 (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω) ≤ b}
      ≤ scaleMass α β - scaleFromZero α β (x / y) := by
  haveI := hB.isProbabilityMeasure'
  dsimp only
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  let Λ := pairState sk ρ c y x B
  let F := fun p => scaleTop α β - scaleObs α β sk (0 : Fin 1) (nL := 0) p
  let p₀ : OneMarkState := ((0, fun _ => x, fun _ => 0, y), 0)
  have hstart (ω : Ω) : statePath Λ B 0 ω = p₀ := by
    simp only [statePath, Λ, tamed_state_zero, hB0, p₀]
  have h0' (ω : Ω) : statePath Λ B 0 ω ∉ landingExit sk c a d R := by simpa only [hstart] using h0
  have hp₀ : p₀ ∈ scaleRegion sk 0 :=
    landingRegion_subset hc ha (closure_compl_landingExit_subset (subset_closure h0))
  have hg₀ : gapRatio sk 0 p₀ = x / y := by simp [p₀, gapRatio, gapU, gapX, stW]
  have hdiff : ContDiffOn ℝ 3 F (scaleRegion sk 0) := contDiffOn_const.sub (contDiffOn_scaleObs α β sk 0)
  have hgen p (hp : p ∈ landingRegion sk c a d R) : Ito.itoGen F p (pairDrift sk ρ c p) = 0 := by
    have hreg := landingRegion_subset hc ha hp
    obtain ⟨hU, hX⟩ := pairDrift_eq_on_landingRegion hc ha hp
    have hscale : ContDiffAt ℝ 2 (scaleObs α β sk (0 : Fin 1)) p :=
      ((contDiffOn_scaleObs α β sk (0 : Fin 1)).contDiffAt
        ((isOpen_scaleRegion sk (0 : Fin 1)).mem_nhds hreg)).of_le (by norm_num)
    change Ito.itoGen (fun z => scaleTop α β - scaleObs α β sk 0 z) p _ = 0
    rw [itoGen_sub contDiffAt_const hscale, itoGen_scaleObs_eq_zero hq hsk rfl rfl hreg hU hX,
      itoGen_const', sub_zero]
  have hlow p (hp : p ∈ landingRegion sk c a d R) : 0 ≤ F p := by
    have hreg := landingRegion_subset hc ha hp
    exact sub_nonneg.2 (upper_scale hb₀ (ratio_mem hreg))
  have hF (p : OneMarkState) (hp : p ∈ scaleRegion sk 0) :
      F p = scaleMass α β - scaleFromZero α β (gapRatio sk 0 p) := by
    rw [scaleFromZero_eq (α := α) (β := β) (r := gapRatio sk 0 p) hα (ratio_mem hp),scaleMass]
    change scaleTop α β - scaleFn α β (gapRatio sk 0 p) = _
    ring
  have hvalue (ω : Ω) : F (Λ 0 ω, 0) = scaleMass α β - scaleFromZero α β (x / y) := by
    have he : (Λ 0 ω, 0) = p₀ := by simp only [Λ, tamed_state_zero, p₀]
    rw [he, hF p₀ hp₀, hg₀]
  let V := scaleMass α β - scaleFromZero α β b
  have hbound := tamed_measure_exit_le (H := V) (N := N) hB hBc hB0 hc ha
    hdiff hgen hlow h0' hvalue
  rw [sub_zero, sub_zero] at hbound
  have hsub :
      {ω | gapRatio sk 0 (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω) ≤ b} ⊆
        {ω | V ≤ F (statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω)} := by
    intro ω hω
    have hmem := mem_K_of_le_hitStop (N := N) (fun ω => continuous_pairState hc (hBc ω))
      hBc closure_compl_landingExit_subset (h0' ω) le_rfl
    have hreg := landingRegion_subset hc ha hmem
    exact (sub_le_sub_left (scaleFromZero_le_scaleFromZero hα (ratio_mem hreg) hb hω) _).trans_eq
      (hF _ hreg).symm
  have hV : 0 ≤ V := by
    unfold V scaleMass
    rw [scaleFromZero_eq hα hb]
    linarith [upper_scale (α := α) hb₀ hb]
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top Q _)) hV) hbound

end IGBlueprint.Lib.N2_4
