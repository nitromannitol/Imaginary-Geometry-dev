import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_1LiftChart
import InteractingSLE.Foundations.Loewner.YuanShift
import InteractingSLE.Foundations.Loewner.YuanTrace
import QuantumZipper.Proofs.Zipper.B5LocDet
import QuantumZipper.Proofs.Zipper.AreaCoordBasic

/-!
# Node 6.3: the unzipping map extends to the sphere

For a Loewner trace with continuous driver `W`, `W 0 = 0`, and `0 < t`, the centred inverse map
`fwdMapInv W t` has boundary limits on the closed upper half (Leo's `hasBdryLimits`). It moves
points of `ℍ` by at most a constant (`QuantumZipper.B5.norm_fwdMapInv_sub_le`, after Lawler,
Lemma 4.12), and so does its extension on the closed upper half. Composed with the fold
`x + iy ↦ x + i|y|`, it gives a map of the plane that is continuous and proper. Its
one-point extension is therefore a continuous map of the sphere that agrees with the unzipping
map on `ℍ` (`ext_inv`, `ext_inv_stage`).

This file imports neither `IGBlueprint.Restart` nor `IGBlueprint.S02Path`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Inv

open IGBlueprint
open QuantumZipper (Hbar fwdMapInv)

local notation "HH" => QuantumZipper.H

/-- The fold `x + iy ↦ x + i|y|`. -/
def foldI (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem continuous_foldI : Continuous foldI := by
  have h : foldI = fun z : ℂ => (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [foldI]
  rw [h]
  fun_prop

theorem norm_foldI (z : ℂ) : ‖foldI z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, foldI]
  rw [abs_mul_abs_self]

theorem foldI_mem (z : ℂ) : foldI z ∈ Hbar := abs_nonneg z.im

theorem foldI_of_pos {z : ℂ} (hz : 0 < z.im) : foldI z = z :=
  Complex.ext rfl (abs_of_pos hz)

/-- The extension of the unzipping map moves points of the closed upper half by at most a
constant. -/
theorem norm_ext_sub_le {W : ℝ → ℝ} {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ z ∈ Hbar, ‖extendFrom HH (fwdMapInv W t) z - z‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hW.continuousOn
  refine ⟨6 * M + 6 * Real.sqrt t, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := hη.hasBdryLimits hW hW0 ht.le z hz
  have hzc : z ∈ closure HH := by rw [InteractingSLE.closure_H]; exact hz
  haveI : (𝓝[HH] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
  rw [extendFrom_eq hzc hy]
  have hlim : Tendsto (fun u => ‖fwdMapInv W t u - u‖) (𝓝[HH] z) (𝓝 ‖y - z‖) :=
    (hy.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu => ?_)
  exact QuantumZipper.B5.norm_fwdMapInv_sub_le hW hW0 ht
    (fun r hr => by rw [← Real.norm_eq_abs]; exact hM r hr) hu

/-- **The unzipping map extends to a continuous map of the sphere.** -/
theorem ext_inv {W : ℝ → ℝ} {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 < t) :
    ∃ f : SphereMap, Continuous f ∧ ∀ z ∈ IGBlueprint.H, f (pt z) = pt (fwdMapInv W t z) := by
  set F := extendFrom HH (fwdMapInv W t) with hFdef
  have hFc : ContinuousOn F Hbar :=
    continuousOn_extendFrom (by rw [InteractingSLE.closure_H])
      (hη.hasBdryLimits hW hW0 ht.le)
  obtain ⟨C, hC⟩ := norm_ext_sub_le hη hW hW0 ht
  have hGc : Continuous (F ∘ foldI) := hFc.comp_continuous continuous_foldI foldI_mem
  have hGp : Tendsto (F ∘ foldI) (coclosedCompact ℂ) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    refine tendsto_comap_iff.2 ?_
    have hlow : Tendsto (fun z : ℂ => ‖z‖ - C) (comap norm atTop) atTop :=
      tendsto_atTop_add_const_right _ (-C) tendsto_comap
    refine tendsto_atTop_mono (fun z => ?_) hlow
    show ‖z‖ - C ≤ ‖F (foldI z)‖
    have h1 := hC (foldI z) (foldI_mem z)
    have h2 := norm_sub_norm_le (foldI z) (F (foldI z))
    rw [norm_sub_rev] at h2
    rw [norm_foldI] at h2
    linarith
  refine ⟨OnePoint.map (F ∘ foldI), OnePoint.continuous_map hGc hGp, fun z hz => ?_⟩
  show ((F (foldI z) : ℂ) : Sph) = pt (fwdMapInv W t z)
  have hz' : 0 < z.im := hz
  rw [foldI_of_pos hz']
  have hcz : ContinuousWithinAt (fwdMapInv W t) HH z :=
    QuantumZipper.E6.continuousOn_fwdMapInv_H hW hW0 ht.le z hz
  have hzc : z ∈ closure HH := subset_closure hz
  rw [hFdef, extendFrom_eq hzc hcz.tendsto]
  rfl

/-- **The unzipping map of a generated stage extends to a continuous map of the sphere.** -/
theorem ext_inv_stage {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0) (hg : a.generated)
    (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    ∃ f : SphereMap, Continuous f ∧
      ∀ z ∈ IGBlueprint.H, f (pt z) = pt (fwdMapInv a.toDrive.realDriver t z) := by
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  exact ext_inv (InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ) hcW hW0 ht

/-! ### The explicit unzipping chart -/

/-- The unzipping chart, explicit in the driver: the boundary extension of `fwdMapInv W t`
after the fold, extended by the pole. -/
def uzChart (W : ℝ → ℝ) (t : ℝ) : SphereMap :=
  OnePoint.map (extendFrom HH (fwdMapInv W t) ∘ foldI)

theorem uzChart_pt {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ IGBlueprint.H) : uzChart W t (pt z) = pt (fwdMapInv W t z) := by
  show ((extendFrom HH (fwdMapInv W t) (foldI z) : ℂ) : Sph) = pt (fwdMapInv W t z)
  have hz' : 0 < z.im := hz
  rw [foldI_of_pos hz']
  have hcz : ContinuousWithinAt (fwdMapInv W t) HH z :=
    QuantumZipper.E6.continuousOn_fwdMapInv_H hW hW0 ht z hz
  have hzc : z ∈ closure HH := subset_closure hz
  rw [extendFrom_eq hzc hcz.tendsto]
  rfl

theorem continuous_uzChart {W : ℝ → ℝ} {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 < t) : Continuous (uzChart W t) := by
  have hFc : ContinuousOn (extendFrom HH (fwdMapInv W t)) Hbar :=
    continuousOn_extendFrom (by rw [InteractingSLE.closure_H])
      (hη.hasBdryLimits hW hW0 ht.le)
  obtain ⟨C, hC⟩ := norm_ext_sub_le hη hW hW0 ht
  refine OnePoint.continuous_map (hFc.comp_continuous continuous_foldI foldI_mem) ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  refine tendsto_comap_iff.2 ?_
  have hlow : Tendsto (fun z : ℂ => ‖z‖ - C) (comap norm atTop) atTop :=
    tendsto_atTop_add_const_right _ (-C) tendsto_comap
  refine tendsto_atTop_mono (fun z => ?_) hlow
  show ‖z‖ - C ≤ ‖extendFrom HH (fwdMapInv W t) (foldI z)‖
  have h1 := hC (foldI z) (foldI_mem z)
  have h2 := norm_sub_norm_le (foldI z) (extendFrom HH (fwdMapInv W t) (foldI z))
  rw [norm_sub_rev, norm_foldI] at h2
  linarith

/-- The fold of the sphere onto the closed upper half. -/
def foldS : Sph → Sph := OnePoint.map foldI

theorem foldI_foldI (z : ℂ) : foldI (foldI z) = foldI z :=
  Complex.ext rfl (abs_abs z.im)

theorem uzChart_foldS (W : ℝ → ℝ) (t : ℝ) (p : Sph) : uzChart W t (foldS p) = uzChart W t p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((extendFrom HH (fwdMapInv W t) (foldI (foldI z)) : ℂ) : Sph) =
      ((extendFrom HH (fwdMapInv W t) (foldI z) : ℂ) : Sph)
    rw [foldI_foldI]

theorem foldS_mem (p : Sph) : foldS p ∈ closure half := by
  induction p using OnePoint.rec with
  | infty => exact Lib.N1_1.pole_mem_closure_half
  | coe z =>
    have hz : foldI z ∈ closure QuantumZipper.H := by
      rw [InteractingSLE.closure_H]
      exact foldI_mem z
    exact image_closure_subset_closure_image (OnePoint.continuous_coe (X := ℂ)) ⟨_, hz, rfl⟩

/-- **Every extension of the unzipping map is the explicit chart on the closed upper half.** -/
theorem eqOn_uzChart {W : ℝ → ℝ} {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 < t) {f : SphereMap}
    (hf : ContinuousOn f (closure half))
    (hfz : ∀ z ∈ IGBlueprint.H, f (pt z) = pt (fwdMapInv W t z)) :
    EqOn f (uzChart W t) (closure half) := by
  refine EqOn.of_subset_closure (s := half) ?_ hf
    (continuous_uzChart hη hW hW0 ht).continuousOn subset_closure le_rfl
  rintro _ ⟨z, hz, rfl⟩
  rw [hfz z hz, uzChart_pt hW hW0 ht.le hz]

/-- **The folded extension is the explicit chart.** -/
theorem comp_foldS_eq {W : ℝ → ℝ} {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 < t) {f : SphereMap}
    (hf : ContinuousOn f (closure half))
    (hfz : ∀ z ∈ IGBlueprint.H, f (pt z) = pt (fwdMapInv W t z)) :
    f ∘ foldS = uzChart W t := by
  funext p
  show f (foldS p) = uzChart W t p
  rw [eqOn_uzChart hη hW hW0 ht hf hfz (foldS_mem p), uzChart_foldS]

/-- **The extension along a run**: almost surely, on an infinite lifetime. -/
theorem ext_inv_runs {K : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs K w e.law X) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ → ∃ f : SphereMap, Continuous f ∧
      ∀ z ∈ IGBlueprint.H, f (pt z) = pt (fwdMapInv (X ω).toDrive.realDriver t z) := by
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg hl
  exact ext_inv_stage hfg.1.1 hp.1 hfg.2 hl ht

end IGBlueprint.Lib.N6_3Inv
