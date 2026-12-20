import InteractingSLE.Spec.ZhanGT4.MTildeFrozen
import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow

/-!
# Node 61.1, item (1b): the restart chart on the untouched real line

At a cut `t`, the restart chart is `g_t − W_t`. On the real points still alive at time `t`
(those with a forward Loewner solution up to `t`), its boundary value
`bmap W t x = Re g_t(x)`:
* is differentiable with positive derivative (`hasDerivAt_bmap`, `deriv_bmap_pos`);
* has an open domain (`isOpen_alive`);
* is strictly increasing on every interval of alive points (`strictMonoOn_bmap`);
* maps Lebesgue-null sets of alive points to null sets (`volume_bmap_image`).
This is the step "the untouched outer ray changes analytically with positive derivative,
preserving the skip and nullity" (IG.tex 25943-25944).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap)

namespace IGBlueprint.Lib.N61_1

variable {W : ℝ → ℝ} {t : ℝ}

/-- Real points alive at time `t`. -/
def alive (W : ℝ → ℝ) (t : ℝ) : Set ℝ := {x | ∃ u, IsForwardSol W (x : ℂ) t u}

/-- The boundary value of `g_t` on the real line. -/
def bmap (W : ℝ → ℝ) (t : ℝ) (x : ℝ) : ℝ := (fwdMap W t x).re

theorem hasDerivAt_fwdMap_alive (hW : Continuous W) (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ alive W t) :
    HasDerivAt (fwdMap W t) (deriv (fwdMap W t) x) (x : ℂ) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨δ, hδ, hlow, hxx⟩ := InteractingSLE.ZhanGT4.exists_aliveDisc_self hu ht
  exact (InteractingSLE.ZhanGT4.hasDerivAt_fwdMap_aliveDisc hW hu hδ hlow hxx
    ⟨ht, le_rfl⟩).differentiableAt.hasDerivAt

theorem hasDerivAt_bmap (hW : Continuous W) (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ alive W t) :
    HasDerivAt (bmap W t) (deriv (fwdMap W t) x).re x :=
  (hasDerivAt_fwdMap_alive hW ht hx).real_of_complex

theorem deriv_bmap_pos (hW : Continuous W) (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ alive W t) :
    0 < deriv (bmap W t) x := by
  rw [(hasDerivAt_bmap hW ht hx).deriv]
  obtain ⟨u, hu⟩ := hx
  exact (InteractingSLE.ZhanGT4.deriv_fwdMap_real hW hu ⟨ht, le_rfl⟩).2

/-- **The alive real points form an open set.** -/
theorem isOpen_alive (hW : Continuous W) (ht : 0 ≤ t) : IsOpen (alive W t) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨δ, hδ, hlow, -⟩ := InteractingSLE.ZhanGT4.exists_aliveDisc_self hu ht
  refine ⟨InteractingSLE.ZhanGT4.aliveRad t δ, InteractingSLE.ZhanGT4.aliveRad_pos hδ,
    fun y hy => ?_⟩
  have hy' : (y : ℂ) ∈ ball (x : ℂ) (InteractingSLE.ZhanGT4.aliveRad t δ) := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
    exact hy
  obtain ⟨v, hv, -⟩ := InteractingSLE.ZhanGT4.exists_sol_aliveDisc hW hu hδ hlow hy'
  exact ⟨v, hv⟩

theorem continuousOn_bmap (hW : Continuous W) (ht : 0 ≤ t) :
    ContinuousOn (bmap W t) (alive W t) := fun _ hx =>
  (hasDerivAt_bmap hW ht hx).continuousAt.continuousWithinAt

/-- **Strictly increasing on intervals of alive points.** -/
theorem strictMonoOn_bmap (hW : Continuous W) (ht : 0 ≤ t) {D : Set ℝ} (hD : Convex ℝ D)
    (hDa : D ⊆ alive W t) : StrictMonoOn (bmap W t) D :=
  strictMonoOn_of_deriv_pos hD ((continuousOn_bmap hW ht).mono hDa)
    fun x hx => deriv_bmap_pos hW ht (hDa (interior_subset hx))

/-- **Null sets of alive points go to null sets.** -/
theorem volume_bmap_image (hW : Continuous W) (ht : 0 ≤ t) {N : Set ℝ} (hN : volume N = 0) :
    volume (bmap W t '' (N ∩ alive W t)) = 0 := by
  have hd : DifferentiableOn ℝ (bmap W t) (N ∩ alive W t) := fun x hx =>
    (hasDerivAt_bmap hW ht hx.2).differentiableAt.differentiableWithinAt
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
    (measure_mono_null inter_subset_left hN)

/-- **The transfer of a null test.** If a landing `x` alive at the cut lies in a null set `N`, its
restart-chart image lies in the null set `bmap W t '' (N ∩ alive W t)`. -/
theorem mem_bmap_image {N : Set ℝ} {x : ℝ} (hx : x ∈ alive W t) (hxN : x ∈ N) :
    bmap W t x ∈ bmap W t '' (N ∩ alive W t) :=
  mem_image_of_mem _ ⟨hxN, hx⟩

end IGBlueprint.Lib.N61_1
