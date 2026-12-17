import IGBlueprint.Lib.N6_3Match
import InteractingSLE.Spec.Supplement.GB8EnergyKoebe
import QuantumZipper.Proofs.Loewner.CaraRZ
import QuantumZipper.Proofs.Loewner.ForwardHolo
import InteractingSLE.Foundations.Loewner.Capacity
import InteractingSLE.Spec.Sec7.R5LfCur
import InteractingSLE.Spec.ZhanGT4.CrosscutInterior
import QuantumZipper.Proofs.Zipper.F1Side
import InteractingSLE.Spec.Supplement.SB2WeOrig
import InteractingSLE.Foundations.Complex.DerivLog
import InteractingSLE.Spec.Supplement.BHMeanReal

/-!
# Node 6.3: the Loewner launch near the target

The launch of the opening comparison is the forward Loewner map `f_T = fwdMap W T`, read near
`∞` in the exchanged coordinate: `hc W T y = -(f_T (-y⁻¹))⁻¹` (and `hc W T 0 = 0`).

* Far from the hull every point is alive (`alive_far`): above it by the hull radius
  (`CaraR.fwdHull_subset_closedBall`), below it by conjugation, on the line by
  `ZhanGT4.exists_isForwardSol_of_disjoint_ball`. So `f_T` is holomorphic and injective there,
  and it moves points of the closed upper half by at most `24 M + 8 √T` (`norm_sub_le_far`).
* On the closed half disk of radius `r` (for `r` small, `exists_r`), `hc` is continuous,
  injective, bounded by `2‖y‖`, holomorphic in the open half disk, maps it into `ℍ`, and is real
  on the line with the sign of `y`, strictly increasing there.
* The launch `chartLaunch` (embedding `OnePoint.map (hc W T)`, argument branch `argL`) is valid
  on every half-disk nest of outer radius at most `r` (`chartLaunch_valid`), and keeps signs.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ComplexConjugate

namespace IGBlueprint.Lib.N6_3Launch

open IGBlueprint
open QuantumZipper (fwdMap fwdHull IsForwardSol logDerivFwd)

variable {W : ℝ → ℝ} {T : ℝ}

/-! ### Alive far from the hull -/

theorem exists_drive_bound (hW : Continuous W) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ r ∈ Icc (0 : ℝ) T, |W r| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hW.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun r hr =>
    (show |W r| ≤ M by rw [← Real.norm_eq_abs]; exact hM r hr).trans (le_max_left _ _)⟩

theorem not_mem_hull_far (hW : Continuous W) (hT : 0 < T) {M : ℝ}
    (hM : ∀ r ∈ Icc (0 : ℝ) T, |W r| ≤ M) {z : ℂ} (hz : M + 3 * √T < ‖z‖) :
    z ∉ fwdHull W T := fun hzK => by
  have := QuantumZipper.CaraR.fwdHull_subset_closedBall hW hT hM hzK
  rw [mem_closedBall, dist_zero_right] at this
  linarith

theorem not_mem_closure_hull_far (hW : Continuous W) (hT : 0 < T) {M : ℝ}
    (hM : ∀ r ∈ Icc (0 : ℝ) T, |W r| ≤ M) {z : ℂ} (hz : M + 3 * √T < ‖z‖) :
    z ∉ closure (fwdHull W T) := fun hzK => by
  have := closure_minimal (QuantumZipper.CaraR.fwdHull_subset_closedBall hW hT hM)
    isClosed_closedBall hzK
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- **Every point beyond the hull radius is alive at `T`.** -/
theorem alive_far (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) {M : ℝ}
    (hM : ∀ r ∈ Icc (0 : ℝ) T, |W r| ≤ M) {u : ℂ} (hu : M + 3 * √T < ‖u‖) :
    ∃ v, IsForwardSol W u T v := by
  rcases lt_trichotomy u.im 0 with hneg | hzero | hpos
  · have hc : conj u ∈ QuantumZipper.H \ fwdHull W T :=
      ⟨show 0 < (conj u).im by rw [Complex.conj_im]; linarith,
        not_mem_hull_far hW hT hM (by rwa [Complex.norm_conj])⟩
    obtain ⟨-, T', hT', v, hv⟩ := (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff hT.le).1 hc
    have h := QuantumZipper.F1.isForwardSol_conj
      (QuantumZipper.isForwardSol_restrict hv hT.le hT'.le)
    rw [Complex.conj_conj] at h
    exact ⟨_, h⟩
  · set x := u.re with hx
    have hu' : u = (x : ℂ) := Complex.ext rfl (by simp [hzero])
    have hnx : ‖u‖ = |x| := by rw [hu', Complex.norm_real, Real.norm_eq_abs]
    have hR0 : 0 ≤ M + 3 * √T := by
      have := (abs_nonneg (W 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
      positivity
    have hx0 : x ≠ 0 := fun h => by rw [hnx, h, abs_zero] at hu; linarith
    rw [hu']
    refine InteractingSLE.ZhanGT4.exists_isForwardSol_of_disjoint_ball hW hW0 hx0 hT.le
      (r := |x| - (M + 3 * √T)) (by rw [← hnx]; linarith) (Set.disjoint_left.2 fun z hz => ?_)
    refine not_mem_hull_far hW hT hM ?_
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := norm_sub_norm_le (x : ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h1
    linarith
  · obtain ⟨-, T', hT', v, hv⟩ := (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff hT.le).1
      ⟨hpos, not_mem_hull_far hW hT hM hu⟩
    exact ⟨v, QuantumZipper.isForwardSol_restrict hv hT.le hT'.le⟩

theorem diffAt_far (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) {M : ℝ}
    (hM : ∀ r ∈ Icc (0 : ℝ) T, |W r| ≤ M) {u : ℂ} (hu : M + 3 * √T < ‖u‖) :
    DifferentiableAt ℂ (fwdMap W T) u := by
  have hopen : IsOpen {z : ℂ | M + 3 * √T < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hd := InteractingSLE.Supp8.GB8.differentiableOn_fwdMap_of_alive hW hT.le
    (U := {z : ℂ | M + 3 * √T < ‖z‖}) fun z hz => alive_far hW hW0 hT hM hz
  exact hd.differentiableAt (hopen.mem_nhds hu)

theorem injOn_far (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) {M : ℝ}
    (hM : ∀ r ∈ Icc (0 : ℝ) T, |W r| ≤ M) :
    InjOn (fwdMap W T) {z : ℂ | M + 3 * √T < ‖z‖} :=
  InteractingSLE.Supp8.GB8.injOn_fwdMap_of_alive hW hT.le fun z hz => alive_far hW hW0 hT hM hz

/-- **Displacement on the closed upper half far from the hull.** -/
theorem norm_sub_le_far (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) {M : ℝ}
    (hM : ∀ r ∈ Icc (0 : ℝ) T, |W r| ≤ M) {u : ℂ} (him : 0 ≤ u.im)
    (hu : M + 3 * √T < ‖u‖) : ‖fwdMap W T u - u‖ ≤ 24 * M + 8 * √T := by
  rcases him.lt_or_eq with hpos | hzero
  · exact InteractingSLE.norm_fwdMap_sub_self_le hW hW0 hT.le hM
      ⟨hpos, not_mem_hull_far hW hT hM hu⟩ ⟨hT.le, le_rfl⟩
  · set v : ℕ → ℂ := fun n => u + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I with hv
    have hlim : Tendsto v atTop (𝓝 u) := by
      have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Complex.ofReal_zero] at h2
        exact h2
      have h3 := (tendsto_const_nhds (x := u)).add (h0.mul_const Complex.I)
      rw [zero_mul, add_zero] at h3
      exact h3
    have hc : ContinuousAt (fun z => fwdMap W T z - z) u :=
      (diffAt_far hW hW0 hT hM hu).continuousAt.sub continuousAt_id
    refine le_of_tendsto (hc.tendsto.comp hlim).norm (Eventually.of_forall fun n => ?_)
    have hvim : 0 < (v n).im := by
      have : (v n).im = u.im + 1 / ((n : ℝ) + 1) := by
        show (u + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im = _
        rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
      rw [this, ← hzero, zero_add]
      positivity
    have hvn : ‖u‖ ≤ ‖v n‖ := by
      rw [← Complex.abs_re_eq_norm.2 hzero.symm]
      have : (v n).re = u.re := by simp [hv]
      rw [← this]
      exact Complex.abs_re_le_norm _
    exact InteractingSLE.norm_fwdMap_sub_self_le hW hW0 hT.le hM
      ⟨hvim, not_mem_hull_far hW hT hM (lt_of_lt_of_le hu hvn)⟩ ⟨hT.le, le_rfl⟩

/-! ### The chart in the exchanged coordinate -/

/-- The forward Loewner map near `∞`, read at `0` through `y ↦ -y⁻¹`. -/
def hc (W : ℝ → ℝ) (T : ℝ) (y : ℂ) : ℂ := if y = 0 then 0 else -(fwdMap W T (-y⁻¹))⁻¹

theorem hc_zero : hc W T 0 = 0 := by simp [hc]

theorem hc_of_ne {y : ℂ} (hy : y ≠ 0) : hc W T y = -(fwdMap W T (-y⁻¹))⁻¹ := by simp [hc, hy]

theorem im_neg_inv (z : ℂ) : (-z⁻¹).im = z.im / Complex.normSq z := by
  simp [Complex.inv_im, neg_div]

theorem norm_neg_inv (z : ℂ) : ‖-z⁻¹‖ = ‖z‖⁻¹ := by rw [norm_neg, norm_inv]

/-- The good radius property of `r`, for the driver bound `M`. -/
def Good (W : ℝ → ℝ) (T M r : ℝ) : Prop :=
  0 < r ∧ (∀ s ∈ Icc (0 : ℝ) T, |W s| ≤ M) ∧ ∀ y : ℂ, y ≠ 0 → ‖y‖ ≤ r →
    M + 3 * √T < ‖-y⁻¹‖ ∧ (0 ≤ y.im → ‖-y⁻¹‖ / 2 ≤ ‖fwdMap W T (-y⁻¹)‖) ∧
      2 * (24 * M + 8 * √T) ≤ ‖-y⁻¹‖

/-- **The constants.** For `r` small, the closed half disk of radius `r` is sent by `-y⁻¹`
beyond the hull radius, where `f_T` moves points by at most half their modulus. -/
theorem exists_good (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) :
    ∃ M r, Good W T M r := by
  obtain ⟨M, hM0, hM⟩ := exists_drive_bound hW T
  set R := 2 * (M + 3 * √T) + 2 * (24 * M + 8 * √T) + 1 with hR
  have hRpos : 0 < R := by positivity
  refine ⟨M, 1 / R, by positivity, hM, fun y hy hyR => ?_⟩
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hu : R ≤ ‖-y⁻¹‖ := by
    rw [norm_neg_inv, ← one_div, le_div_iff₀ hny]
    rw [le_div_iff₀ hRpos] at hyR
    linarith
  have hfar : M + 3 * √T < ‖-y⁻¹‖ := by
    have : M + 3 * √T < R := by rw [hR]; have := Real.sqrt_nonneg T; nlinarith
    linarith
  have hC : 2 * (24 * M + 8 * √T) ≤ ‖-y⁻¹‖ := by
    have : 2 * (24 * M + 8 * √T) ≤ R := by rw [hR]; have := Real.sqrt_nonneg T; nlinarith
    linarith
  refine ⟨hfar, fun him => ?_, hC⟩
  have himu : 0 ≤ (-y⁻¹).im := by
    rw [im_neg_inv]; exact div_nonneg him (Complex.normSq_nonneg _)
  have hd := norm_sub_le_far hW hW0 hT hM himu hfar
  have h2 := norm_sub_norm_le (-y⁻¹) (fwdMap W T (-y⁻¹))
  rw [norm_sub_rev] at h2
  linarith

theorem Good.mono {M r r' : ℝ} (h : Good W T M r) (hr' : 0 < r') (hle : r' ≤ r) :
    Good W T M r' :=
  ⟨hr', h.2.1, fun y hy hyr => h.2.2 y hy (hyr.trans hle)⟩

/-- The closed half disk of radius `r`. -/
abbrev K (r : ℝ) : Set ℂ := N6_3Nest.cdisk r

section Chart

variable (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) {M r : ℝ} (hg : Good W T M r)

include hg in
theorem fwdMap_ne {y : ℂ} (hy : y ≠ 0) (hyK : y ∈ K r) : fwdMap W T (-y⁻¹) ≠ 0 := by
  intro h
  have h1 := (hg.2.2 y hy hyK.2).2.1 hyK.1
  rw [h, norm_zero, norm_neg_inv] at h1
  have : 0 < ‖y‖⁻¹ / 2 := by have := norm_pos_iff.2 hy; positivity
  linarith

include hg in
theorem norm_hc_le {y : ℂ} (hyK : y ∈ K r) : ‖hc W T y‖ ≤ 2 * ‖y‖ := by
  by_cases hy : y = 0
  · rw [hy, hc_zero, norm_zero, mul_zero]
  · rw [hc_of_ne hy, norm_neg, norm_inv]
    have h1 := (hg.2.2 y hy hyK.2).2.1 hyK.1
    rw [norm_neg_inv] at h1
    have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hpos : 0 < ‖y‖⁻¹ / 2 := by positivity
    calc ‖fwdMap W T (-y⁻¹)‖⁻¹ ≤ (‖y‖⁻¹ / 2)⁻¹ := inv_anti₀ hpos h1
      _ = 2 * ‖y‖ := by field_simp

include hW hW0 hT hg in
theorem continuousAt_hc {y : ℂ} (hy : y ≠ 0) (hyK : y ∈ K r) :
    ContinuousAt (hc W T) y := by
  have hfar := (hg.2.2 y hy hyK.2).1
  have h1 : ContinuousAt (fun z : ℂ => -(fwdMap W T (-z⁻¹))⁻¹) y :=
    ((ContinuousAt.comp (g := fwdMap W T) (f := fun z : ℂ => -z⁻¹) (x := y)
      (diffAt_far hW hW0 hT hg.2.1 hfar).continuousAt (continuousAt_inv₀ hy).neg).inv₀
      (fwdMap_ne hg hy hyK)).neg
  refine h1.congr ?_
  filter_upwards [eventually_ne_nhds hy] with z hz
  exact (hc_of_ne hz).symm

include hW hW0 hT hg in
theorem continuousOn_hc : ContinuousOn (hc W T) (K r) := by
  intro y hy
  by_cases h0 : y = 0
  · subst h0
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ⟨ε / 2, by positivity, fun x hx hxd => ?_⟩
    rw [dist_zero_right] at hxd
    rw [hc_zero, dist_zero_right]
    calc ‖hc W T x‖ ≤ 2 * ‖x‖ := norm_hc_le hg hx
      _ < ε := by linarith
  · exact (continuousAt_hc hW hW0 hT hg h0 hy).continuousWithinAt

include hW hW0 hT hg in
theorem injOn_hc : InjOn (hc W T) (K r) := by
  have key : ∀ y₁ ∈ K r, ∀ y₂ ∈ K r, y₁ ≠ 0 → hc W T y₁ = hc W T y₂ → y₂ ≠ 0 := by
    intro y₁ hy₁ y₂ _ h1 h h2
    rw [h2, hc_zero, hc_of_ne h1, neg_eq_zero, inv_eq_zero] at h
    exact fwdMap_ne hg h1 hy₁ h
  intro y₁ hy₁ y₂ hy₂ h
  by_cases h1 : y₁ = 0
  · by_cases h2 : y₂ = 0
    · rw [h1, h2]
    · exact absurd h1 (key y₂ hy₂ y₁ hy₁ h2 h.symm)
  · have h2 := key y₁ hy₁ y₂ hy₂ h1 h
    rw [hc_of_ne h1, hc_of_ne h2, neg_inj, inv_inj] at h
    have := injOn_far hW hW0 hT hg.2.1 (hg.2.2 y₁ h1 hy₁.2).1 (hg.2.2 y₂ h2 hy₂.2).1 h
    rw [neg_inj, inv_inj] at this
    exact this

theorem mem_K_of_halfDisk {y : ℂ} (hy : y ∈ halfDisk r) : y ∈ K r :=
  N6_3Nest.halfDisk_sub_cdisk r hy

theorem ne_zero_of_halfDisk {y : ℂ} (hy : y ∈ halfDisk r) : y ≠ 0 := fun h => by
  have := (N26_2.mem_halfDisk.1 hy).1
  rw [h, Complex.zero_im] at this
  exact lt_irrefl 0 this

include hW hT hg in
theorem neg_inv_mem {y : ℂ} (hy : y ∈ halfDisk r) : -y⁻¹ ∈ QuantumZipper.H \ fwdHull W T := by
  have hy0 := ne_zero_of_halfDisk hy
  refine ⟨?_, not_mem_hull_far hW hT hg.2.1 (hg.2.2 y hy0 (mem_K_of_halfDisk hy).2).1⟩
  show 0 < (-y⁻¹).im
  rw [im_neg_inv]
  exact div_pos (N26_2.mem_halfDisk.1 hy).1 (Complex.normSq_pos.2 hy0)

include hW hT hg in
theorem fwdMap_mem_H {y : ℂ} (hy : y ∈ halfDisk r) : 0 < (fwdMap W T (-y⁻¹)).im :=
  QuantumZipper.FwdHolo.mapsTo_fwdMap hW hT.le (neg_inv_mem hW hT hg hy)

include hW hT hg in
theorem mapsTo_hc : MapsTo (hc W T) (halfDisk r) IGBlueprint.H := by
  intro y hy
  have hy0 := ne_zero_of_halfDisk hy
  have hf := fwdMap_mem_H hW hT hg hy
  have hf0 : fwdMap W T (-y⁻¹) ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hf; exact lt_irrefl 0 hf
  show 0 < (hc W T y).im
  rw [hc_of_ne hy0, im_neg_inv]
  exact div_pos hf (Complex.normSq_pos.2 hf0)

include hW hT hg in
/-- **The derivative of `hc`.** -/
theorem hasDerivAt_hc {y : ℂ} (hy : y ∈ halfDisk r) :
    HasDerivAt (hc W T) (Complex.exp (logDerivFwd W T (-y⁻¹)) * (-y⁻¹) ^ 2 /
      (fwdMap W T (-y⁻¹)) ^ 2) y := by
  have hy0 := ne_zero_of_halfDisk hy
  have hf0 := fwdMap_ne hg hy0 (mem_K_of_halfDisk hy)
  have h1 : HasDerivAt (fun z : ℂ => -z⁻¹) (-(-(y ^ 2)⁻¹)) y := (hasDerivAt_inv hy0).neg
  have h2 := (QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW hT.le (neg_inv_mem hW hT hg hy)).comp y h1
  have h3 := (h2.inv hf0).neg
  have h4 : HasDerivAt (fun z : ℂ => -(fwdMap W T (-z⁻¹))⁻¹)
      (Complex.exp (logDerivFwd W T (-y⁻¹)) * (-y⁻¹) ^ 2 / (fwdMap W T (-y⁻¹)) ^ 2) y := by
    refine h3.congr_deriv ?_
    simp only [Function.comp]
    field_simp
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hy0] with z hz
  exact hc_of_ne hz

include hW hT hg in
theorem differentiableOn_hc : DifferentiableOn ℂ (hc W T) (halfDisk r) := fun _ hy =>
  (hasDerivAt_hc hW hT hg hy).differentiableAt.differentiableWithinAt

include hW hW0 hT hg in
/-- **On the line `hc` is real, with the sign of its argument.** -/
theorem hc_real {x : ℝ} (hx : |x| ≤ r) :
    hc W T x = ((hc W T x).re : ℂ) ∧ (x < 0 ↔ (hc W T x).re < 0) ∧ (x = 0 ↔ (hc W T x).re = 0) := by
  by_cases h0 : x = 0
  · subst h0
    simp [hc_zero]
  · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
    have hxK : (x : ℂ) ∈ K r := ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx⟩
    have hfar := (hg.2.2 x hxc hxK.2).1
    have hu : -(x : ℂ)⁻¹ = ((-x⁻¹ : ℝ) : ℂ) := by push_cast; ring
    obtain ⟨v, hv⟩ := alive_far hW hW0 hT hg.2.1 hfar
    rw [hu] at hv
    have hx1 : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero h0)
    obtain ⟨him, hsgn⟩ := InteractingSLE.Sec7.R5Lift.fwdMap_real_side hW hW0 hT.le hx1 hv
    have hne := fwdMap_ne hg hxc hxK
    rw [hu] at hne
    set a := (fwdMap W T ((-x⁻¹ : ℝ) : ℂ)).re with ha
    have hfa : fwdMap W T ((-x⁻¹ : ℝ) : ℂ) = (a : ℂ) :=
      Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)
    have ha0 : a ≠ 0 := fun h => hne (by rw [hfa, h, Complex.ofReal_zero])
    have hval : hc W T x = ((-a⁻¹ : ℝ) : ℂ) := by
      rw [hc_of_ne hxc, hu, hfa]; push_cast; ring
    rw [hval, Complex.ofReal_re]
    refine ⟨rfl, ?_, by simp [h0, ha0]⟩
    have e1 : -a⁻¹ < 0 ↔ 0 < a := by rw [neg_lt_zero, inv_pos]
    have e2 : x < 0 ↔ 0 < -x⁻¹ := by rw [neg_pos, inv_lt_zero]
    rw [e1, e2]
    constructor
    · intro h
      exact lt_of_le_of_ne (not_lt.1 fun ha' => absurd (hsgn.1 ha') (not_lt.2 h.le)) (Ne.symm ha0)
    · intro h
      exact lt_of_le_of_ne (not_lt.1 fun hx' => absurd (hsgn.2 hx') (not_lt.2 h.le)) (Ne.symm hx1)

include hW hW0 hT hg in
/-- **On the line `hc` is strictly increasing.** -/
theorem strictMonoOn_hc : StrictMonoOn (fun x : ℝ => (hc W T x).re) (Icc (-r) r) := by
  have hab : ∀ x ∈ Icc (-r) r, |x| ≤ r := fun x hx => abs_le.2 hx
  have hval : ∀ x ∈ Icc (-r) r, x ≠ 0 → (∃ v, IsForwardSol W ((-x⁻¹ : ℝ) : ℂ) T v) ∧
      hc W T x = ((-((fwdMap W T ((-x⁻¹ : ℝ) : ℂ)).re)⁻¹ : ℝ) : ℂ) ∧
      fwdMap W T ((-x⁻¹ : ℝ) : ℂ) = (((fwdMap W T ((-x⁻¹ : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    intro x hx h0
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
    have hxK : (x : ℂ) ∈ K r := ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact hab x hx⟩
    have hu : -(x : ℂ)⁻¹ = ((-x⁻¹ : ℝ) : ℂ) := by push_cast; ring
    obtain ⟨v, hv⟩ := alive_far hW hW0 hT hg.2.1 (hg.2.2 x hxc hxK.2).1
    rw [hu] at hv
    have hx1 : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero h0)
    have him := (InteractingSLE.Sec7.R5Lift.fwdMap_real_side hW hW0 hT.le hx1 hv).1
    have hfa : fwdMap W T ((-x⁻¹ : ℝ) : ℂ) = (((fwdMap W T ((-x⁻¹ : ℝ) : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)
    refine ⟨⟨v, hv⟩, ?_, hfa⟩
    rw [hc_of_ne hxc, hu]
    conv_lhs => rw [hfa]
    push_cast; ring
  intro x hx y hy hxy
  have sx := hc_real hW hW0 hT hg (hab x hx)
  have sy := hc_real hW hW0 hT hg (hab y hy)
  rcases lt_trichotomy x 0 with hx0 | hx0 | hx0 <;> rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
  · -- both negative
    obtain ⟨ax, hcx, -⟩ := hval x hx hx0.ne
    obtain ⟨ay, hcy, -⟩ := hval y hy hy0.ne
    simp only
    rw [hcx, hcy, Complex.ofReal_re, Complex.ofReal_re]
    have hlt : -x⁻¹ < -y⁻¹ := neg_lt_neg ((inv_lt_inv_of_neg hy0 hx0).2 hxy)
    have hm := InteractingSLE.Theorem14.GW1W.strictMonoOn_re_fwdMap_alive hW hW0 hT.le ax ay hlt
    have hpx : 0 < (fwdMap W T ((-x⁻¹ : ℝ) : ℂ)).re := by
      have := (sx.2.1).1 hx0
      rw [hcx, Complex.ofReal_re] at this
      have := neg_neg_iff_pos.1 this
      exact inv_pos.1 this
    have : ((fwdMap W T ((-y⁻¹ : ℝ) : ℂ)).re)⁻¹ < ((fwdMap W T ((-x⁻¹ : ℝ) : ℂ)).re)⁻¹ :=
      inv_strictAnti₀ hpx hm
    linarith
  · subst hy0; linarith [sx.2.1.1 hx0, sy.2.2.1 rfl]
  · have h2 : 0 < (hc W T y).re := lt_of_le_of_ne
      (not_lt.1 fun h => absurd (sy.2.1.2 h) (not_lt.2 hy0.le)) (fun h => hy0.ne' (sy.2.2.2 h.symm))
    exact (sx.2.1.1 hx0).trans h2
  · subst hx0; linarith
  · subst hx0; subst hy0; exact absurd hxy (lt_irrefl 0)
  · subst hx0
    have h1 := sx.2.2.1 rfl
    have h2 : 0 < (hc W T y).re := lt_of_le_of_ne
      (not_lt.1 fun h => absurd (sy.2.1.2 h) (not_lt.2 hy0.le)) (fun h => hy0.ne' (sy.2.2.2 h.symm))
    show (hc W T ((0 : ℝ) : ℂ)).re < (hc W T y).re
    linarith
  · linarith
  · linarith
  · -- both positive
    obtain ⟨ax, hcx, -⟩ := hval x hx hx0.ne'
    obtain ⟨ay, hcy, -⟩ := hval y hy hy0.ne'
    simp only
    rw [hcx, hcy, Complex.ofReal_re, Complex.ofReal_re]
    have hlt : -x⁻¹ < -y⁻¹ := neg_lt_neg ((inv_lt_inv₀ hy0 hx0).2 hxy)
    have hm := InteractingSLE.Theorem14.GW1W.strictMonoOn_re_fwdMap_alive hW hW0 hT.le ax ay hlt
    have hny : (fwdMap W T ((-y⁻¹ : ℝ) : ℂ)).re < 0 := by
      have h2 : 0 < (hc W T y).re := lt_of_le_of_ne
        (not_lt.1 fun h => absurd (sy.2.1.2 h) (not_lt.2 hy0.le))
        (fun h => hy0.ne' (sy.2.2.2 h.symm))
      rw [hcy, Complex.ofReal_re] at h2
      have := neg_pos.1 h2
      exact inv_lt_zero.1 this
    have : ((fwdMap W T ((-y⁻¹ : ℝ) : ℂ)).re)⁻¹ < ((fwdMap W T ((-x⁻¹ : ℝ) : ℂ)).re)⁻¹ :=
      (inv_lt_inv_of_neg hny (hm.trans hny)).2 hm
    linarith

end Chart

end IGBlueprint.Lib.N6_3Launch
