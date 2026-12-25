import IGBlueprint.Lib.PrintedR4ADrift
import InteractingSLE.Spec.Coupling.MartMeans2Local

/-!
# The mean of a singular line at a point is a local martingale

A coupling gives the conditional characteristic function of the field at stopping times before the
lifetime. Testing against a radial bump around `w₀` shows that `singularMean` at `w₀` is a local
martingale and that its square minus `∫ (Im (2 / f w₀))²` is one too.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric QuantumZipper Complex
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling InteractingSLE.Coupling.MartMeans

variable {nL nR : ℕ}

/-! ### The terms of the singularity -/

/-- The terms which the singularity adds to the coupling mean. -/
def singExtra (α β : ℝ) (W : ℝ → ℝ) (t : ℝ) (z w : ℂ) : ℝ :=
  - α * (quotLog W t z w).im - β * (quotLog W t z w).re
    - α * (fwdMap W t w - conj (fwdMap W t z)).arg
    + β * Real.log ‖fwdMap W t w - conj (fwdMap W t z)‖

theorem singularMean_eq_add (κ α β : ℝ) (W : ℝ → ℝ) (t : ℝ) (u : ℂ → ℝ) (z w : ℂ) :
    singularMean κ α β W t u z w = couplingMean κ W t u w + singExtra α β W t z w := by
  unfold singularMean singExtra
  ring

/-- The time derivative of `singExtra` off the hull. -/
def singRate (α β : ℝ) (W : ℝ → ℝ) (z w : ℂ) (s : ℝ) : ℝ :=
  4 * ((fwdMap W s w)⁻¹).im * (α * ((fwdMap W s z)⁻¹).re - β * ((fwdMap W s z)⁻¹).im)

theorem harmonicOnNhd_singExtra (α β : ℝ) {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ QuantumZipper.H \ fwdHull W t) :
    InnerProductSpace.HarmonicOnNhd (singExtra α β W t z) (QuantumZipper.H \ fwdHull W t) := by
  intro w hw
  have hDo : IsOpen (QuantumZipper.H \ fwdHull W t) := FwdHolo.isOpen_compl_fwdHull hW ht
  have hq : DifferentiableOn ℂ (quotLog W t z) (QuantumZipper.H \ fwdHull W t) := (quotLog_prop hW hW0 ht hz).1.1
  have hf : DifferentiableOn ℂ (fwdMap W t) (QuantumZipper.H \ fwdHull W t) :=
    FwdHolo.differentiableOn_fwdMap hW ht
  have him : ∀ v ∈ QuantumZipper.H \ fwdHull W t, 0 < (fwdMap W t v).im := fun v hv => by
    obtain ⟨m, hm, h⟩ := exists_im_fwdMap_lower hW ht hv
    exact lt_of_lt_of_le hm (h t ⟨ht, le_rfl⟩)
  set F : ℂ → ℂ := fun v => (-(β : ℂ) + α * I) * quotLog W t z v
    + ((β : ℂ) + α * I) * Complex.log (fwdMap W t v - conj (fwdMap W t z)) with hF
  have hFd : DifferentiableOn ℂ F (QuantumZipper.H \ fwdHull W t) := by
    refine (hq.const_mul _).add (((hf.sub_const _).clog fun v hv => ?_).const_mul _)
    refine Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
    have h1 := him v hv
    have h2 := him z hz
    simp only [Complex.sub_im, Complex.conj_im]
    linarith
  have e : singExtra α β W t z = fun v => (F v).re := by
    funext v
    simp only [hF, singExtra, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.log_re, Complex.log_im]
    ring
  rw [e]
  exact AnalyticAt.harmonicAt_re (hFd.analyticOnNhd hDo w hw)

theorem harmonicOnNhd_kCoef {W : ℝ → ℝ} (hW : Continuous W) {t : ℝ} (ht : 0 ≤ t) :
    InnerProductSpace.HarmonicOnNhd (fun y => (2 / fwdMap W t y).im) (QuantumZipper.H \ fwdHull W t) := by
  intro w hw
  have hDo : IsOpen (QuantumZipper.H \ fwdHull W t) := FwdHolo.isOpen_compl_fwdHull hW ht
  have hf : DifferentiableOn ℂ (fwdMap W t) (QuantumZipper.H \ fwdHull W t) :=
    FwdHolo.differentiableOn_fwdMap hW ht
  have h0 : ∀ v ∈ QuantumZipper.H \ fwdHull W t, fwdMap W t v ≠ 0 := fun v hv =>
    (fwdMap_integral_eq hW ht hv ⟨ht, le_rfl⟩).1
  have hd : DifferentiableOn ℂ (fun y => 2 / fwdMap W t y) (QuantumZipper.H \ fwdHull W t) :=
    (differentiableOn_const _).div hf h0
  exact AnalyticAt.harmonicAt_im (hd.analyticOnNhd hDo w hw)

theorem singExtra_eq_integral (α β : ℝ) {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) {z w : ℂ} (hz : z ∈ QuantumZipper.H \ fwdHull W t) (hw : w ∈ QuantumZipper.H \ fwdHull W t) :
    singExtra α β W t z w = mirrorPart α β z w + (∫ s in (0 : ℝ)..t, singRate α β W z w s) ∧
      ContinuousOn (singRate α β W z w) (Icc 0 t) := by
  have hfw := FwdHolo.continuousOn_fwdMap_time hW ht hw
  have hfz := FwdHolo.continuousOn_fwdMap_time hW ht hz
  have hiw : ContinuousOn (fun s => (fwdMap W s w)⁻¹) (Icc 0 t) :=
    hfw.inv₀ fun s hs => (fwdMap_integral_eq hW ht hw hs).1
  have hiz : ContinuousOn (fun s => (fwdMap W s z)⁻¹) (Icc 0 t) :=
    hfz.inv₀ fun s hs => (fwdMap_integral_eq hW ht hz hs).1
  have hc : ContinuousOn (singRate α β W z w) (Icc 0 t) := by
    unfold singRate
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hiw)).mul
      ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hiz)).sub
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hiz)))
  refine ⟨?_, hc⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r => singExtra α β W r z w) (singRate α β W z w s) (Icc 0 t) s := by
    intro s hs
    have h := hasDerivWithinAt_singular 0 α β hW hW0 ht 0 hz hw hs
    have e : (fun r => singularMean 0 α β W r (0 : ℂ → ℝ) z w - couplingMean 0 W r (0 : ℂ → ℝ) w)
        = fun r => singExtra α β W r z w := by
      funext r
      rw [singularMean_eq_add]
      ring
    rw [e] at h
    exact h
  have h0 : singExtra α β W 0 z w = mirrorPart α β z w := by
    have h := singularMean_zero 0 α β hW hW0 (0 : ℂ → ℝ) hz.1 hw.1
    have hc0 : couplingMean 0 W 0 (0 : ℂ → ℝ) w = 0 := by
      simp [couplingMean, chiC]
    rw [singularMean_eq_add, hc0] at h
    simpa using h
  have hint : IntervalIntegrable (singRate α β W z w) volume 0 t :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (f := fun r => singExtra α β W r z w) (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint
  rw [h, h0]
  ring

/-! ### Only the driver up to time `t` counts -/

theorem clampDrv_rpath (w : ℝ≥0 → ℝ) (r : ℝ≥0) :
    clampDrv (rpath w) r = rpath (fun x => w (min x r)) := by
  funext x
  show w (min (max x 0) (r : ℝ)).toNNReal = w (min x.toNNReal r)
  congr 1
  rw [Monotone.map_min (fun _ _ h => Real.toNNReal_mono h : Monotone Real.toNNReal), Real.toNNReal_coe]
  congr 1
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, Real.toNNReal_of_nonpos h, Real.toNNReal_zero]
  · rw [max_eq_left h]

theorem continuous_clamp_of_lt {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {r : ℝ≥0} (hr : (r : ℝ≥0∞) < ζ) :
    Continuous (clampDrv (rpath w) r) := by
  refine continuous_clampDrv r.coe_nonneg ?_
  refine hw.comp continuous_real_toNNReal.continuousOn fun x hx => ?_
  refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hr
  exact Real.toNNReal_le_iff_le_coe.2 hx.2

theorem compl_fwdHull_clamp {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {s r : ℝ≥0} (hsr : s ≤ r) (hr : (r : ℝ≥0∞) < ζ) :
    QuantumZipper.H \ fwdHull (rpath w) s =
      QuantumZipper.H \ fwdHull (clampDrv (rpath w) r) s := by
  have heq : EqOn (clampDrv (rpath w) r) (rpath w) (Icc 0 (s : ℝ)) :=
    clampDrv_eqOn.mono (Icc_subset_Icc_right (by exact_mod_cast hsr))
  have hsζ : (s : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsr) hr
  have hsol : ∀ (V : ℝ → ℝ) (y : ℂ), y ∈ QuantumZipper.H \ fwdHull V s → ∃ u, IsForwardSol V y s u := by
    intro V y hy
    obtain ⟨-, T', hT', u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff s.coe_nonneg).mp hy
    exact ⟨u, hu.1.mono (Icc_subset_Icc le_rfl hT'.le),
          fun t ht => hu.2 t ⟨ht.1, ht.2.trans hT'.le⟩⟩
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu⟩ := hsol _ y hy
    have hu' : IsForwardSol (rpath (fun x => w (min x r))) y s u := by
      rw [← clampDrv_rpath]
      exact (isForwardSol_iff_of_eqOn heq u).2 hu
    refine ⟨hy.1, ?_⟩
    rw [clampDrv_rpath]
    have hc : Continuous fun x => w (min x r) :=
      hw.comp_continuous (continuous_id.min continuous_const) fun x =>
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) hr
    exact notMem_fwdHull_of_alive (ζ := ⊤) hc.continuousOn ENNReal.coe_lt_top hy.1 ⟨u, hu'⟩
  · intro hy
    obtain ⟨u, hu⟩ := hsol _ y hy
    exact ⟨hy.1, notMem_fwdHull_of_alive hw hsζ hy.1 ⟨u, (isForwardSol_iff_of_eqOn heq u).1 hu⟩⟩

theorem singExtra_clamp (α β : ℝ) {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {s r : ℝ≥0} (hsr : s ≤ r) (hr : (r : ℝ≥0∞) < ζ)
    (z y : ℂ) : singExtra α β (rpath w) s z y = singExtra α β (clampDrv (rpath w) r) s z y := by
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have hm : fwdMap (rpath w) s = fwdMap (clampDrv (rpath w) r) s := by
    funext v
    exact (fwdMap_clampDrv_of_le hsr').symm
  have hD := compl_fwdHull_clamp hw hsr hr
  have hq : quotLog (rpath w) s z = quotLog (clampDrv (rpath w) r) s z := by
    unfold quotLog
    rw [hD, hm]
  unfold singExtra
  rw [hq, hm]

theorem loewnerGreenEnergy_clamp {w : ℝ≥0 → ℝ} {s r : ℝ≥0} (hsr : s ≤ r)
    (φ : ℂ → ℝ) :
    loewnerGreenEnergy (rpath w) s φ = loewnerGreenEnergy (clampDrv (rpath w) r) s φ := by
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have hm : fwdMap (rpath w) s = fwdMap (clampDrv (rpath w) r) s := by
    funext v
    exact (fwdMap_clampDrv_of_le hsr').symm
  unfold loewnerGreenEnergy
  rw [hm]

/-! ### Measurability at a safe stop -/

section Meas

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {G : Set Ω} {φ : ℂ → ℝ} {δ N : ℝ}

theorem measurable_stoppedExtra (α β : ℝ) (hWa : AdaptedBefore 𝓖 ζ W)
    (hGc : ∀ ω ∈ G, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω})
    (hG : MeasurableSet[𝓖 0] G) (hW0 : ∀ ω ∈ G, W 0 ω = 0) {zs w₀ : ℂ} (hzs : 0 < zs.im)
    (hw₀ : 0 < w₀.im)
    (halive : ∀ ω ∈ G, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → zs ∉ fwdHull (rpath (W · ω)) t)
    (hφH : tsupport φ ⊆ H) (hδ : 0 < δ) (hmem₀ : w₀ ∈ tsupport φ) {ρ : Ω → ℝ≥0}
    (hρ : IsStoppingTime 𝓖 fun ω => (ρ ω : WithTop ℝ≥0)) {σ₀ : Ω → ℝ≥0}
    (hsafe : ∀ ω ∈ G, IsSafeAt (tsupport φ) δ N (σ₀ ω) (ζ ω) (W · ω) (ρ ω)) :
    Measurable[hρ.measurableSpace] fun ω =>
      if ω ∈ G then singExtra α β (rpath (W · ω)) (ρ ω) zs w₀ else 0 := by
  set X : ℝ≥0 → Ω → ℝ := fun s ω => singExtra α β (rpath (W · ω)) s zs w₀ with hX
  -- alive points and the flow up to `r ≤ s` along the clamped driver
  have hbase : ∀ ω ∈ G, ∀ r : ℝ≥0, (r : ℝ≥0∞) < ζ ω → w₀ ∈ QuantumZipper.H \ fwdHull (rpath (W · ω)) r →
      Continuous (clampDrv (rpath (W · ω)) r) ∧ clampDrv (rpath (W · ω)) r 0 = 0 ∧
        w₀ ∈ QuantumZipper.H \ fwdHull (clampDrv (rpath (W · ω)) r) r ∧
        zs ∈ QuantumZipper.H \ fwdHull (clampDrv (rpath (W · ω)) r) r := by
    intro ω hω r hr hwa
    refine ⟨continuous_clamp_of_lt (hGc ω hω) hr, ?_, ?_, ?_⟩
    · rw [clampDrv_eqOn ⟨le_rfl, r.coe_nonneg⟩]
      show W (0 : ℝ).toNNReal ω = 0
      rw [Real.toNNReal_zero]
      exact hW0 ω hω
    · rwa [← compl_fwdHull_clamp (hGc ω hω) le_rfl hr]
    · rw [← compl_fwdHull_clamp (hGc ω hω) le_rfl hr]
      exact ⟨hzs, halive ω hω r hr⟩
  have hform : ∀ ω ∈ G, ∀ r : ℝ≥0, (r : ℝ≥0∞) < ζ ω → w₀ ∈ QuantumZipper.H \ fwdHull (rpath (W · ω)) r →
      ∀ s ≤ r, X s ω = mirrorPart α β zs w₀ +
        ∫ q in (0 : ℝ)..s, singRate α β (clampDrv (rpath (W · ω)) r) zs w₀ q := by
    intro ω hω r hr hwa s hsr
    obtain ⟨hc, h0, hw', hz'⟩ := hbase ω hω r hr hwa
    have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
    simp only [hX]
    rw [singExtra_clamp α β (hGc ω hω) hsr hr]
    exact (singExtra_eq_integral α β hc h0 s.coe_nonneg (mem_compl_fwdHull_mono hsr' hz')
      (mem_compl_fwdHull_mono hsr' hw')).1
  set K : ℝ≥0 → Ω → ℝ := fun s ω => if ω ∈ safeSet W ζ G φ δ s then
    mirrorPart α β zs w₀ + ∫ q in (0 : ℝ)..s, singRate α β (clampDrv (rpath (W · ω)) s) zs w₀ q
    else 0 with hKdef
  have halw : ∀ s, ∀ ω ∈ safeSet W ζ G φ δ s, ω ∈ G ∧ (s : ℝ≥0∞) < ζ ω ∧
      w₀ ∈ QuantumZipper.H \ fwdHull (rpath (W · ω)) s := by
    intro s ω hω
    obtain ⟨hωG, hsf⟩ := hω
    refine ⟨hωG, hsf.1, hφH hmem₀, ?_⟩
    exact notMem_fwdHull_of_alive (hGc ω hωG) hsf.1 (hφH hmem₀) (hsf.2.2.2 w₀ hmem₀).1
  have hK : ∀ s, Measurable[𝓖 s] (K s) := by
    intro s
    set A : ℝ → ℂ → Ω → ℂ := fun q y ω =>
      if ω ∈ aliveSet W ζ G y (max 0 (min q s)).toNNReal then
        fwdMap (rpath (W · ω)) ((max 0 (min q s)).toNNReal : ℝ) y else 0 with hA
    set g : ℝ → Ω → ℝ := fun q ω => if ω ∈ safeSet W ζ G φ δ s then
      4 * ((A q w₀ ω)⁻¹).im * (α * ((A q zs ω)⁻¹).re - β * ((A q zs ω)⁻¹).im) else 0 with hg
    have hclamp : ∀ q : ℝ, ((max 0 (min q s)).toNNReal : ℝ) = max 0 (min q s) := fun q =>
      Real.coe_toNNReal _ (le_max_left _ _)
    have hle : ∀ q : ℝ, (max 0 (min q s)).toNNReal ≤ s := fun q =>
      Real.toNNReal_le_iff_le_coe.2 (max_le s.coe_nonneg (min_le_right _ _))
    have hgeq : ∀ ω ∈ safeSet W ζ G φ δ s, ∀ q : ℝ,
        g q ω = singRate α β (clampDrv (rpath (W · ω)) s) zs w₀ (max 0 (min q s)) := by
      intro ω hω q
      obtain ⟨hωG, hsζ, hwa⟩ := halw s ω hω
      set r := (max 0 (min q s)).toNNReal with hr
      have hrs : r ≤ s := hle q
      have hrζ : (r : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hrs) hsζ
      have hal : ∀ y : ℂ, y ∈ QuantumZipper.H \ fwdHull (rpath (W · ω)) s → A q y ω =
          fwdMap (clampDrv (rpath (W · ω)) s) (max 0 (min q s)) y := by
        intro y hy
        have hmem : ω ∈ aliveSet W ζ G y r := by
          refine ⟨hωG, hrζ, ?_⟩
          have h1 := mem_compl_fwdHull_mono (s := (r : ℝ)) (by exact_mod_cast hrs) hy
          obtain ⟨-, T', hT', u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff r.coe_nonneg).mp h1
          exact ⟨u, hu.1.mono (Icc_subset_Icc le_rfl hT'.le),
          fun t ht => hu.2 t ⟨ht.1, ht.2.trans hT'.le⟩⟩
        simp only [hA, ← hr, hmem, ↓reduceIte]
        rw [show max 0 (min q s) = (r : ℝ) from (hclamp q).symm]
        exact (fwdMap_clampDrv_of_le (by exact_mod_cast hrs)).symm
      have hzal : zs ∈ QuantumZipper.H \ fwdHull (rpath (W · ω)) s := ⟨hzs, halive ω hωG s hsζ⟩
      simp only [hg, hω, ↓reduceIte, singRate, hal w₀ hwa, hal zs hzal]
    have hcont : ∀ ω, Continuous fun q => g q ω := by
      intro ω
      by_cases hω : ω ∈ safeSet W ζ G φ δ s
      · obtain ⟨hωG, hsζ, hwa⟩ := halw s ω hω
        obtain ⟨hc, h0, hw', hz'⟩ := hbase ω hωG s hsζ hwa
        have h1 := (singExtra_eq_integral α β hc h0 s.coe_nonneg hz' hw').2
        refine (h1.comp_continuous (f := fun q : ℝ => max 0 (min q s))
          (continuous_const.max (continuous_id.min continuous_const))
          fun q => ⟨le_max_left _ _, max_le s.coe_nonneg (min_le_right _ _)⟩).congr fun q => ?_
        exact (hgeq ω hω q).symm
      · simp only [hg, hω, ↓reduceIte]
        exact continuous_const
    have hgm : ∀ q, Measurable[𝓖 s] (g q) := by
      intro q
      have hA' : ∀ y : ℂ, 0 < y.im → Measurable[𝓖 s] (A q y) := fun y hy =>
        (measurable_fwdMap_alive hWa hGc hG hy _).mono (𝓖.mono (hle q)) le_rfl
      have hS := measurableSet_safeSet hWa hGc hG hφH hδ s
      have h1 := (hA' w₀ hw₀).inv
      have h2 := (hA' zs hzs).inv
      refine Measurable.ite hS ?_ measurable_const
      exact (measurable_const.mul (Complex.measurable_im.comp h1)).mul
        ((measurable_const.mul (Complex.measurable_re.comp h2)).sub
          (measurable_const.mul (Complex.measurable_im.comp h2)))
    have hint : Measurable[𝓖 s] fun ω => ∫ q in Ioc (0 : ℝ) s, g q ω := by
      have h1 : StronglyMeasurable[(borel ℝ).prod (𝓖 s)] (Function.uncurry g) :=
        @stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable Ω ℝ ℝ _ _ _ _ _ _ _ (𝓖 s) g
          hcont (fun q => (hgm q).stronglyMeasurable)
      exact (@StronglyMeasurable.integral_prod_left' ℝ Ω ℝ _ (𝓖 s) (volume.restrict (Ioc (0 : ℝ) s))
        _ _ _ _ h1).measurable
    have e : K s = fun ω => if ω ∈ safeSet W ζ G φ δ s then
        mirrorPart α β zs w₀ + ∫ q in Ioc (0 : ℝ) s, g q ω else 0 := by
      funext ω
      by_cases hω : ω ∈ safeSet W ζ G φ δ s
      · simp only [hKdef, hω, ↓reduceIte]
        congr 1
        rw [intervalIntegral.integral_of_le s.coe_nonneg]
        refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
        rw [hgeq ω hω q, min_eq_left hq.2, max_eq_right hq.1.le]
      · simp only [hKdef, hω, ↓reduceIte]
    rw [e]
    exact Measurable.ite (measurableSet_safeSet hWa hGc hG hφH hδ s)
      (measurable_const.add hint) measurable_const
  have hmem : ∀ ω ∈ G, ∀ s ≤ ρ ω, ω ∈ safeSet W ζ G φ δ s := fun ω hω s hs => by
    have h := (hsafe ω hω).anti (hGc ω hω) hφH hs
    exact ⟨hω, h.1, le_rfl, le_rfl, h.2.2.2⟩
  have hagree : ∀ ω ∈ G, ∀ s ≤ ρ ω, K s ω = X s ω := fun ω hω s hs => by
    have h := hmem ω hω s hs
    obtain ⟨-, hsζ, hwa⟩ := halw s ω h
    simp only [hKdef, h, ↓reduceIte]
    exact (hform ω hω s hsζ hwa s le_rfl).symm
  have hcontX : ∀ ω ∈ G, ContinuousOn (X · ω) (Iic (ρ ω)) := by
    intro ω hω
    obtain ⟨-, hρζ, hwa⟩ := halw _ ω (hmem ω hω _ le_rfl)
    obtain ⟨hc, h0, hw', hz'⟩ := hbase ω hω _ hρζ hwa
    have h1 := (singExtra_eq_integral α β hc h0 (ρ ω).coe_nonneg hz' hw').2
    have hii : IntegrableOn (singRate α β (clampDrv (rpath (W · ω)) (ρ ω)) zs w₀)
        (uIcc (0 : ℝ) (ρ ω)) := by
      rw [uIcc_of_le (ρ ω).coe_nonneg]
      exact h1.integrableOn_Icc
    have h2 := intervalIntegral.continuousOn_primitive_interval hii
    rw [uIcc_of_le (ρ ω).coe_nonneg] at h2
    have h3 : ContinuousOn (fun s : ℝ≥0 => mirrorPart α β zs w₀ +
        ∫ q in (0 : ℝ)..s, singRate α β (clampDrv (rpath (W · ω)) (ρ ω)) zs w₀ q) (Iic (ρ ω)) :=
      continuousOn_const.add (h2.comp NNReal.continuous_coe.continuousOn fun s hs =>
        ⟨s.coe_nonneg, by exact_mod_cast (mem_Iic.1 hs)⟩)
    exact h3.congr fun s hs => hform ω hω _ hρζ hwa s hs
  have hst := measurable_stopped_of_agree hρ hK hG (0 : ℝ) hagree hcontX
  refine measurable_stoppingTime_of_forall hρ hst fun t ω hρt => ?_
  simp only [min_eq_right hρt, hX]

end Meas

/-! ### Second conditional moments -/

theorem condExp_sq_ae_eq_of_condCharFun {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X m v : Ω → ℝ}
    (hm : 𝒢 ≤ mΩ) (hX : MemLp X 2 P)
    (hc : ∀ c : ℝ, P[fun ω => cexp (I * ((c * X ω : ℝ) : ℂ)) | 𝒢] =ᵐ[P]
      fun ω => cexp (I * ((c * m ω : ℝ) : ℂ) - (((1 / 2) * (c ^ 2 * v ω) : ℝ) : ℂ))) :
    P[fun ω => X ω ^ 2 | 𝒢] =ᵐ[P] fun ω => m ω ^ 2 + v ω := by
  have hX2 : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  have hcos : ∀ c : ℝ, P[fun ω => Real.cos (c * X ω) | 𝒢] =ᵐ[P]
      fun ω => Real.exp (-((1 / 2) * (c ^ 2 * v ω))) * Real.cos (c * m ω) := by
    intro c
    have hmeas : AEStronglyMeasurable (fun ω => cexp (I * ((c * X ω : ℝ) : ℂ))) P :=
      (by fun_prop : Continuous fun x : ℝ => cexp (I * ((c * x : ℝ) : ℂ))).comp_aestronglyMeasurable
        hX.aestronglyMeasurable
    have hint : Integrable (fun ω => cexp (I * ((c * X ω : ℝ) : ℂ))) P := by
      refine Integrable.of_bound hmeas 1 (Eventually.of_forall fun ω => ?_)
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h1 := Complex.reCLM.comp_condExp_comm (m := 𝒢) hint
    have e : (Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ (fun ω => cexp (I * ((c * X ω : ℝ) : ℂ))) =
        fun ω => Real.cos (c * X ω) := by
      funext ω
      simp only [Function.comp, Complex.reCLM_apply]
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    rw [e] at h1
    filter_upwards [h1, hc c] with ω h1ω hcω
    rw [← h1ω]
    simp only [Function.comp, Complex.reCLM_apply, hcω, Complex.exp_re, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring_nf
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hcdef
  have hcpos : ∀ n, 0 < c n := fun n => by rw [hcdef]; positivity
  set f : ℕ → Ω → ℝ := fun n ω => 2 * (1 - Real.cos (c n * X ω)) / c n ^ 2 with hfdef
  have hfm : ∀ n, AEStronglyMeasurable (f n) P := fun n =>
    (by fun_prop : Continuous fun x : ℝ => 2 * (1 - Real.cos (c n * x)) / c n ^ 2
      ).comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hfb : ∀ n ω, ‖f n ω‖ ≤ X ω ^ 2 := fun n ω => by
    have h1 : 0 ≤ 1 - Real.cos (c n * X ω) := sub_nonneg.2 (Real.cos_le_one _)
    have h2 := Real.one_sub_sq_div_two_le_cos (x := c n * X ω)
    have h3 : 0 < c n ^ 2 := pow_pos (hcpos n) 2
    rw [hfdef, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg two_pos.le h1) h3.le),
      div_le_iff₀ h3]
    nlinarith
  have hfi : ∀ n, Integrable (f n) P := fun n =>
    Integrable.mono' hX2 (hfm n) (Eventually.of_forall (hfb n))
  have hfcond : ∀ n, P[f n | 𝒢] =ᵐ[P] fun ω =>
      2 * (1 - Real.exp (-((1 / 2) * (c n ^ 2 * v ω))) * Real.cos (c n * m ω)) / c n ^ 2 := by
    intro n
    have hci : Integrable (fun ω => Real.cos (c n * X ω)) P :=
      Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ => Real.cos (c n * x)
        ).comp_aestronglyMeasurable hX.aestronglyMeasurable) 1
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have e : f n = (2 / c n ^ 2) • ((fun _ => (1 : ℝ)) - fun ω => Real.cos (c n * X ω)) := by
      funext ω
      simp only [hfdef, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have h1 := condExp_smul (μ := P) (2 / c n ^ 2)
      ((fun _ => (1 : ℝ)) - fun ω => Real.cos (c n * X ω)) 𝒢
    have h2 := condExp_sub (integrable_const (μ := P) (1 : ℝ)) hci 𝒢
    have h3 : P[fun _ => (1 : ℝ) | 𝒢] = fun _ => 1 := condExp_const hm 1
    filter_upwards [h1, h2, hcos (c n)] with ω a1 a2 a3
    rw [e, a1, Pi.smul_apply, a2, Pi.sub_apply, a3, h3, smul_eq_mul]
    ring
  have hlimf : ∀ x : ℝ, Tendsto (fun n => 2 * (1 - Real.cos (c n * x)) / c n ^ 2) atTop
      (𝓝 (x ^ 2)) := by
    intro x
    have h := (tendsto_inv_mul_sin (x / 2)).pow 2
    have h' : Tendsto (fun n => 4 * ((c n)⁻¹ * Real.sin (c n * (x / 2))) ^ 2) atTop
        (𝓝 (4 * (x / 2) ^ 2)) := h.const_mul 4
    rw [show x ^ 2 = 4 * (x / 2) ^ 2 by ring]
    refine h'.congr fun n => ?_
    have e1 : Real.cos (c n * x) = 1 - 2 * Real.sin (c n * (x / 2)) ^ 2 := by
      have h1 := Real.cos_two_mul' (c n * (x / 2))
      have h2 := Real.sin_sq_add_cos_sq (c n * (x / 2))
      rw [show c n * x = 2 * (c n * (x / 2)) by ring, h1]
      linarith
    have hcn := (hcpos n).ne'
    rw [e1]
    field_simp
    ring
  have hL1 : Tendsto (fun n => eLpNorm (f n - fun ω => X ω ^ 2) 1 P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_norm_of_dominated_convergence (μ := P) (F := f)
      (f := fun ω => X ω ^ 2) (bound := fun ω => X ω ^ 2) hfm hX2.2 (fun n =>
        Eventually.of_forall (hfb n)) (Eventually.of_forall fun ω => hlimf (X ω))
    refine h.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr fun ω => ?_
    rw [ofReal_norm, Pi.sub_apply]
  have hL1c : Tendsto (fun n => eLpNorm (P[f n | 𝒢] - P[fun ω => X ω ^ 2 | 𝒢]) 1 P) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ => bot_le)
      fun n => ?_
    calc eLpNorm (P[f n | 𝒢] - P[fun ω => X ω ^ 2 | 𝒢]) 1 P
          = eLpNorm (P[f n - fun ω => X ω ^ 2 | 𝒢]) 1 P :=
          eLpNorm_congr_ae (condExp_sub (hfi n) hX2 𝒢).symm
      _ ≤ eLpNorm (f n - fun ω => X ω ^ 2) 1 P := eLpNorm_condExp_le_eLpNorm _ le_rfl
  have hmeas : TendstoInMeasure P (fun n => P[f n | 𝒢]) atTop (P[fun ω => X ω ^ 2 | 𝒢]) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun _ => integrable_condExp.aestronglyMeasurable) integrable_condExp.aestronglyMeasurable hL1c
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 hfcond] with ω h1 h2
  have hc0 : Tendsto c atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => mem_compl_singleton_iff.2 (hcpos n).ne'⟩
  -- `(1 - exp (-c² v / 2)) / c² → v / 2`
  have hexp : Tendsto (fun n => (1 - Real.exp (-((1 / 2) * (c n ^ 2 * v ω)))) / c n ^ 2) atTop
      (𝓝 (v ω / 2)) := by
    have hd : HasDerivAt (fun y : ℝ => Real.exp (-((1 / 2) * (y * v ω)))) (-(v ω / 2)) 0 := by
      have := (((((hasDerivAt_id (0 : ℝ)).mul_const (v ω)).const_mul (1 / 2)).neg).exp)
      refine this.congr_deriv ?_
      simp only [id_eq, Pi.neg_apply, zero_mul, mul_zero, neg_zero, Real.exp_zero, one_mul]
      ring
    have hc2 : Tendsto (fun n => c n ^ 2) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
          simpa using (tendsto_nhds_of_tendsto_nhdsWithin hc0).pow 2,
        Eventually.of_forall fun n => mem_compl_singleton_iff.2 (pow_ne_zero 2 (hcpos n).ne')⟩
    have h := (hd.tendsto_slope_zero.comp hc2).neg
    rw [neg_neg] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, zero_add, zero_mul, mul_zero, neg_zero, Real.exp_zero,
      smul_eq_mul]
    rw [div_eq_inv_mul]
    ring
  have hlim : Tendsto (fun n => 2 * (1 - Real.exp (-((1 / 2) * (c n ^ 2 * v ω))) *
      Real.cos (c n * m ω)) / c n ^ 2) atTop (𝓝 (m ω ^ 2 + v ω)) := by
    have hcos1 : Tendsto (fun n => Real.cos (c n * m ω)) atTop (𝓝 1) := by
      have h := ((by fun_prop : Continuous fun x : ℝ => Real.cos (x * m ω)).tendsto 0).comp
        (tendsto_nhds_of_tendsto_nhdsWithin hc0)
      rw [zero_mul, Real.cos_zero] at h
      exact h
    have h := ((hexp.const_mul 2).mul hcos1).add (hlimf (m ω))
    rw [show 2 * (v ω / 2) * 1 + m ω ^ 2 = m ω ^ 2 + v ω by ring] at h
    refine h.congr fun n => ?_
    have hcn := (hcpos n).ne'
    field_simp
    ring
  exact tendsto_nhds_unique (h1.congr fun i => h2 (ns i)) (hlim.comp hns.tendsto_atTop)

/-! ### The pairings at time zero are square integrable -/

theorem memLp_two_of_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (m v : ℝ)
    (h : ∀ c : ℝ, ∫ ω, cexp (I * ((c * X ω : ℝ) : ℂ)) ∂P =
      cexp (I * ((c * m : ℝ) : ℂ) - (((1 / 2) * (c ^ 2 * v) : ℝ) : ℂ))) :
    MemLp X 2 P := by
  have hv : 0 ≤ v := by
    have h1 : ‖∫ ω, cexp (I * ((1 * X ω : ℝ) : ℂ)) ∂P‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun ω => ?_)).trans
        (by simp)
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [h 1, Complex.norm_exp] at h1
    have h2 : (I * ((1 * m : ℝ) : ℂ) - (((1 / 2) * (1 ^ 2 * v) : ℝ) : ℂ)).re = -(v / 2) := by
      rw [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h2, Real.exp_le_one_iff] at h1
    linarith
  have hmap : P.map X = gaussianReal m v.toNNReal := by
    have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
    refine Measure.ext_of_charFun (funext fun c => ?_)
    rw [charFun_gaussianReal, charFun_apply_real, integral_map hX
      (by fun_prop : Continuous fun x : ℝ => cexp (c * x * I)).aestronglyMeasurable]
    have e : (fun ω => cexp (c * (X ω) * I)) = fun ω => cexp (I * ((c * X ω : ℝ) : ℂ)) := by
      funext ω
      push_cast
      ring_nf
    rw [e, h c, Real.coe_toNNReal v hv]
    push_cast
    ring_nf
  have h2 : MemLp (id : ℝ → ℝ) 2 (P.map X) := by
    rw [hmap]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff h2.aestronglyMeasurable hX).1 h2

/-! ### The local martingales -/

section Main

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {κ α β : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}

/-- The mean at the point `w₀`, set to `0` off `G`. -/
def singMeanOn (κ α β : ℝ) (W : ℝ≥0 → Ω → ℝ) (u : Ω → ℝ≥0 → ℂ → ℝ) (zs w₀ : ℂ) (G : Set Ω) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => if ω ∈ G then singularMean κ α β (rpath (W · ω)) t (u ω t) zs w₀ else 0

/-- Its bracket, divided by `κ`-free constants: `∫ (Im (2 / f w₀))²`. -/
def clockOn (W : ℝ≥0 → Ω → ℝ) (w₀ : ℂ) (G : Set Ω) : ℝ≥0 → Ω → ℝ :=
  fun t ω => if ω ∈ G then
    ∫ s in (0 : ℝ)..t, (2 / fwdMap (rpath (W · ω)) s w₀).im ^ 2 else 0

/-- **The mean at a point and its square minus the clock are local martingales before
`ζ ∧ s(w₀)`.** -/
theorem exists_localMartingale_singMean [IsProbabilityMeasure P] [𝓖.IsRightContinuous]
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[𝓖 0] s) (hWa : AdaptedBefore 𝓖 ζ W)
    (hVLa : ∀ i, AdaptedBefore 𝓖 ζ (VL i)) (hVRa : ∀ i, AdaptedBefore 𝓖 ζ (VR i))
    {zs : ℂ} (hzs : 0 < zs.im)
    (hpath : ∀ᵐ ω ∂P, W 0 ω = 0 ∧ ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} ∧
      ((∀ i, ContinuousOn (fun t => VL i t ω) {t | (t : ℝ≥0∞) < ζ ω}) ∧
        ∀ i, ContinuousOn (fun t => VR i t ω) {t | (t : ℝ≥0∞) < ζ ω}) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → (∀ i, VL i t ω ≤ W t ω) ∧ ∀ i, W t ω ≤ VR i t ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → zs ∉ fwdHull (rpath (W · ω)) t)
    {T : ℕ → Ω → ℝ≥0} (hT : IsAnnouncingSeq 𝓖 P ζ T)
    (hint : ∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, MemLp (fun ω => h ω φ) 2 P)
    (u : Ω → ℝ≥0 → ℂ → ℝ)
    (hu : ∀ ω t, IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR (fun i => VL i t ω - W t ω) (fun i => VR i t ω - W t ω))
      (forceJumpSet (fun i => VL i t ω - W t ω) (fun i => VR i t ω - W t ω)) (u ω t))
    (hcf : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓖 τ),
      (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) → ∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P,
        Disjoint (tsupport φ) (fwdHull (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0)) →
          condExp hτ.measurableSpace P (fun ω' => cexp (I * (h ω' φ : ℂ))) ω =
            cexp (I * ((∫ w, singularMean κ α β (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0)
                (u ω ((τ ω).untopD 0)) zs w * φ w : ℝ) : ℂ) -
              (((1 / 2 : ℝ) * loewnerGreenEnergy (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0) φ : ℝ)
                : ℂ)))
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ∃ G : Set Ω, MeasurableSet[𝓖 0] G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      ∃ σ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓖 (σ n)) ∧
        (∀ n ω, σ n ω ≤ min (ζ ω) (swallowTime (rpath (W · ω)) w₀)) ∧
        (∀ n ω, σ n ω = 0 ∨ σ n ω < min (ζ ω) (swallowTime (rpath (W · ω)) w₀)) ∧
        (∀ᵐ ω ∂P, ∀ r : ℝ≥0, (r : ℝ≥0∞) < min (ζ ω) (swallowTime (rpath (W · ω)) w₀) →
          ∀ᶠ n in atTop, (r : WithTop ℝ≥0) < σ n ω) ∧
        ∀ n, Martingale (stoppedProcess (singMeanOn κ α β W u zs w₀ G) (σ n)) 𝓖 P ∧
          Martingale (stoppedProcess
            (fun t ω => singMeanOn κ α β W u zs w₀ G t ω ^ 2 - clockOn W w₀ G t ω) (σ n)) 𝓖 P := by
  set good : Ω → Prop := fun ω => (W 0 ω = 0 ∧ ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} ∧
      ((∀ i, ContinuousOn (fun t => VL i t ω) {t | (t : ℝ≥0∞) < ζ ω}) ∧
        ∀ i, ContinuousOn (fun t => VR i t ω) {t | (t : ℝ≥0∞) < ζ ω}) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → (∀ i, VL i t ω ≤ W t ω) ∧ ∀ i, W t ω ≤ VR i t ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → zs ∉ fwdHull (rpath (W · ω)) t) ∧
    (∀ n, (T n ω : ℝ≥0∞) < ζ ω) ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∃ n, t ≤ T n ω with hgood
  have hae : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [hpath, ae_all_iff.2 hT.2.2.1, hT.2.2.2] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨G, hGm, hGc, hGgood⟩ : ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ = 0 ∧ ∀ ω ∈ G, good ω := by
    refine ⟨(toMeasurable P {ω | ¬ good ω})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_,
      fun ω hω => ?_⟩
    · rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hae
    · by_contra hc; exact hω (subset_toMeasurable _ _ hc)
  have hG0 : MeasurableSet[𝓖 0] G := by
    have := (hnull _ hGm.compl hGc).compl
    rwa [compl_compl] at this
  have hG : ∀ t, MeasurableSet[𝓖 t] G := fun t => 𝓖.mono bot_le _ hG0
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hGc
  have hwc : ∀ ω ∈ G, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := fun ω hω =>
    (hGgood ω hω).1.2.1
  have hσ : ∀ n, IsStoppingTime 𝓖 (MartMeans.locStopL w₀ n T ζ G W) := fun n =>
    isStoppingTime_locStopL hWa hwc hG (hT.1 n) hw₀
  have hsafe : ∀ n, ∀ ω ∈ G, IsSafeAt (closedBall w₀ (locRad w₀ n)) (locLevel w₀ n) n (T n ω) (ζ ω)
      (W · ω) (locTimeL w₀ n (T n ω) (ζ ω) (W · ω)) := fun n ω hω =>
    isSafeAt_locTimeL (hGgood ω hω).1.2.1 (hGgood ω hω).1.1 hw₀ n ((hGgood ω hω).2.1 n)
  have hstrict : ∀ n ω, MartMeans.locStopL w₀ n T ζ G W ω = 0 ∨
      MartMeans.locStopL w₀ n T ζ G W ω < min (ζ ω) (swallowTime (rpath (W · ω)) w₀) := by
    intro n ω
    by_cases hω : ω ∈ G
    · refine Or.inr ?_
      rw [locStopL_of_mem hω]
      have hs := hsafe n ω hω
      have halive := hs.2.2.2 w₀ (mem_closedBall_self (locRad_pos hw₀ n).le)
      have hnot := notMem_fwdHull_of_alive (hGgood ω hω).1.2.1 hs.1 hw₀ halive.1
      have hsw : ¬ swallowTime (rpath (W · ω)) w₀ ≤
          ENNReal.ofReal (locTimeL w₀ n (T n ω) (ζ ω) (W · ω) : ℝ) := fun h => hnot ⟨hw₀, h⟩
      rw [ENNReal.ofReal_coe_nnreal, not_le] at hsw
      exact lt_min hs.1 hsw
    · exact Or.inl (by simp only [MartMeans.locStopL, hω, ↓reduceIte, WithTop.coe_zero])
  refine ⟨G, hG0, hGae, fun n => MartMeans.locStopL w₀ n T ζ G W, hσ, fun n ω => ?_, hstrict, ?_,
    fun n => ?_⟩
  · show MartMeans.locStopL w₀ n T ζ G W ω ≤ min (ζ ω) (swallowTime (rpath (W · ω)) w₀)
    by_cases hω : ω ∈ G
    · rw [locStopL_of_mem hω]
      exact le_min (hsafe n ω hω).1.le
        (locTimeL_le_swallowTime (hGgood ω hω).1.2.1 (hGgood ω hω).1.1 hw₀ n ((hGgood ω hω).2.1 n))
    · simp only [MartMeans.locStopL, hω, ↓reduceIte, WithTop.coe_zero]
      exact bot_le
  · filter_upwards [hGae] with ω hω r hr
    obtain ⟨⟨-, hwc', -⟩, -, hTex⟩ := hGgood ω hω
    have hrζ : (r : ℝ≥0∞) < ζ ω := lt_of_lt_of_le hr (min_le_left _ _)
    have hrs : (r : ℝ≥0∞) < swallowTime (rpath (W · ω)) w₀ := lt_of_lt_of_le hr (min_le_right _ _)
    refine (eventually_lt_locTimeL hwc' hw₀ (hT.2.1 ω) hTex hrs hrζ).mono fun m hm => ?_
    show (r : WithTop ℝ≥0) < MartMeans.locStopL w₀ m T ζ G W ω
    rw [locStopL_of_mem hω]
    exact WithTop.coe_lt_coe.2 hm
  -- the normalized bump
  set φ := bumpTestAt w₀ hw₀ n with hφ
  set N := bumpNorm w₀ n with hN
  have hNpos : 0 < N := bumpNorm_pos hw₀ n
  set ψ := GFF.bumpFun w₀ (bumpRadius w₀ n) with hψ
  have hψc : Continuous ψ := (GFF.contDiff_bumpFun w₀ _).continuous
  have hψs : HasCompactSupport ψ := GFF.hasCompactSupport_bumpFun (bumpRadius_pos hw₀ n)
  have hψb : tsupport ψ ⊆ closedBall w₀ (locRad w₀ n) := tsupport_bumpFun_subset_locBall hw₀ n
  have hψH : tsupport ψ ⊆ H := hψb.trans (closedBall_locRad_subset hw₀ n)
  have hmem₀ : w₀ ∈ tsupport ψ := by
    refine subset_tsupport _ ?_
    rw [Function.mem_support]
    have h1 : 0 < ψ w₀ := by
      show 0 < expNegInvGlue ((1 : ℝ) ^ 2 - ‖(w₀ - w₀) / (bumpRadius w₀ n : ℂ)‖ ^ 2)
      refine expNegInvGlue.pos_of_pos ?_
      simp
    exact h1.ne'
  set E₀ : ℝ := loewnerGreenEnergy (fun _ : ℝ => (0 : ℝ)) 0 ψ with hE₀
  have hE0 : ∀ ω ∈ G, loewnerGreenEnergy (rpath (W · ω)) 0 ψ = E₀ := by
    intro ω hω
    have h0 : rpath (W · ω) 0 = 0 := by
      show W (0 : ℝ).toNNReal ω = 0
      rw [Real.toNNReal_zero]
      exact (hGgood ω hω).1.1
    have e1 := MartMeans2.loewnerGreenEnergy_zero_eq (w := rpath (W · ω)) h0 φ
    have e2 := MartMeans2.loewnerGreenEnergy_zero_eq (w := fun _ : ℝ => (0 : ℝ)) rfl φ
    have hcoe : (⇑φ : ℂ → ℝ) = ψ := by rw [hφ, coe_bumpTestAt]
    rw [hcoe] at e1 e2
    rw [hE₀, e1, e2]
  -- the stopped times
  have hτ : ∀ t : ℝ≥0, IsStoppingTime 𝓖
      fun ω => min (MartMeans.locStopL w₀ n T ζ G W ω) (t : WithTop ℝ≥0) := fun t =>
    (hσ n).min_const t
  set r : Ω → ℝ≥0 := fun ω => locTimeL w₀ n (T n ω) (ζ ω) (W · ω) with hr
  have hstop : ∀ (Y : ℝ≥0 → Ω → ℝ) t ω, ω ∈ G →
      stoppedProcess Y (MartMeans.locStopL w₀ n T ζ G W) t ω = Y (min t (r ω)) ω :=
    fun Y t ω hω => by rw [stoppedProcess_apply_of_eq (locStopL_of_mem hω) t]
  have hstop0 : ∀ (Y : ℝ≥0 → Ω → ℝ) t ω, ω ∉ G →
      stoppedProcess Y (MartMeans.locStopL w₀ n T ζ G W) t ω = Y 0 ω := fun Y t ω hω => by
    have h0 : MartMeans.locStopL w₀ n T ζ G W ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      simp only [MartMeans.locStopL, hω, ↓reduceIte]
    rw [stoppedProcess_apply_of_eq h0 t]
    simp
  -- at a safe time the mean is harmonic near `w₀`
  have hmean : ∀ ω ∈ G, ∀ s ≤ r ω,
      (∫ y, singularMean κ α β (rpath (W · ω)) s (u ω s) zs y * ψ y) =
          singularMean κ α β (rpath (W · ω)) s (u ω s) zs w₀ * N ∧
      singularMean κ α β (rpath (W · ω)) s (u ω s) zs w₀ =
        (∫ y, meanCan κ ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) s y * ψ y) / N
          + singExtra α β (rpath (W · ω)) s zs w₀ := by
    intro ω hω s hs
    obtain ⟨⟨h0W, hwc', -, hord, hzsal⟩, -, -⟩ := hGgood ω hω
    have hsf := hsafe n ω hω
    have hrζ : (r ω : ℝ≥0∞) < ζ ω := hsf.1
    have hsζ : (s : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hrζ
    have hc : Continuous (clampDrv (rpath (W · ω)) (r ω)) := continuous_clamp_of_lt hwc' hrζ
    have hc0 : clampDrv (rpath (W · ω)) (r ω) 0 = 0 := by
      rw [clampDrv_eqOn ⟨le_rfl, (r ω).coe_nonneg⟩]
      show W (0 : ℝ).toNNReal ω = 0
      rw [Real.toNNReal_zero]
      exact h0W
    have hsr' : (s : ℝ) ≤ r ω := by exact_mod_cast hs
    have hD := compl_fwdHull_clamp hwc' hs hrζ
    have hzD : zs ∈ QuantumZipper.H \ fwdHull (clampDrv (rpath (W · ω)) (r ω)) s := by
      rw [← hD]
      exact ⟨hzs, hzsal s hsζ⟩
    have hBD : closedBall w₀ (bumpRadius w₀ n) ⊆ QuantumZipper.H \ fwdHull (clampDrv (rpath (W · ω)) (r ω)) s := by
      intro y hy
      have hy' := closedBall_subset_closedBall (bumpRadius_le hw₀ n) hy
      rw [← hD]
      exact ⟨closedBall_locRad_subset hw₀ n hy',
        Set.disjoint_left.1 (disjoint_locBall_fwdHull_of_safe hwc' hw₀ n hsf hs) hy'⟩
    set g : ℂ → ℝ := fun y =>
      meanCan κ ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) s y
        + singExtra α β (clampDrv (rpath (W · ω)) (r ω)) s zs y with hg
    have hgh : InnerProductSpace.HarmonicOnNhd g
        (QuantumZipper.H \ fwdHull (clampDrv (rpath (W · ω)) (r ω)) s) := by
      have e : (fun y => meanCan κ ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) s y)
          = fun y => meanHarmonic κ ρL ρR (fun i => VL i s ω - W s ω) (fun i => VR i s ω - W s ω)
              (fwdMap (clampDrv (rpath (W · ω)) (r ω)) s y)
            - chiC κ * (logDerivFwd (clampDrv (rpath (W · ω)) (r ω)) s y).im := by
        funext y
        rw [meanCan, fwdMap_clampDrv_of_le hsr', logDerivFwd_clampDrv_of_le s.coe_nonneg hsr']
      have h1 : InnerProductSpace.HarmonicOnNhd
          (fun y => meanCan κ ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) s y)
          (QuantumZipper.H \ fwdHull (clampDrv (rpath (W · ω)) (r ω)) s) := by
        rw [e]
        exact harmonicOnNhd_meanHarmonic_fwdMap κ ρL ρR _ _ hc s.coe_nonneg
      exact h1.add (harmonicOnNhd_singExtra α β hc hc0 s.coe_nonneg hzD)
    have hgy : ∀ y ∈ closedBall w₀ (locRad w₀ n),
        singularMean κ α β (rpath (W · ω)) s (u ω s) zs y = g y := by
      intro y hy
      rw [singularMean_eq_add, couplingMean_eq_meanCan_of_safe (ρL := ρL) (ρR := ρR)
          (vL := fun i t => VL i t ω) (vR := fun i t => VR i t ω) hwc' hw₀ n hsf hs
          (hord _ hsζ).1 (hord _ hsζ).2 (hu ω s) hy,
        singExtra_clamp α β hwc' hs hrζ]
    have hmv : ∀ f : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd f
        (QuantumZipper.H \ fwdHull (clampDrv (rpath (W · ω)) (r ω)) s) → ∫ y, f y * ψ y = f w₀ * N :=
      fun f hf => GFF.integral_mul_bumpFun_of_harmonic
        (FwdHolo.isOpen_compl_fwdHull hc s.coe_nonneg) hf (bumpRadius_pos hw₀ n) hBD
    have hw₀B : w₀ ∈ closedBall w₀ (locRad w₀ n) := mem_closedBall_self (locRad_pos hw₀ n).le
    constructor
    · rw [hgy w₀ hw₀B, ← hmv g hgh]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ tsupport ψ
      · simp only [hgy y (hψb hy)]
      · simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    · rw [hgy w₀ hw₀B, hg]
      dsimp only
      rw [← singExtra_clamp α β hwc' hs hrζ]
      congr 1
      rw [meanCan_eq_integral_div_of_safe hwc' hw₀ n hsf hs]
  -- the energy decreases by the clock
  have henergy : ∀ ω ∈ G, ∀ s ≤ r ω,
      loewnerGreenEnergy (rpath (W · ω)) s ψ =
        E₀ - N ^ 2 * ∫ q in (0 : ℝ)..s, (2 / fwdMap (rpath (W · ω)) q w₀).im ^ 2 := by
    intro ω hω s hs
    obtain ⟨⟨h0W, hwc', -, -, -⟩, -, -⟩ := hGgood ω hω
    have hsf := hsafe n ω hω
    have hrζ : (r ω : ℝ≥0∞) < ζ ω := hsf.1
    have hc : Continuous (clampDrv (rpath (W · ω)) (r ω)) := continuous_clamp_of_lt hwc' hrζ
    have hsr' : (s : ℝ) ≤ r ω := by exact_mod_cast hs
    have hK := hsf.isProtected hwc' (closedBall_locRad_subset hw₀ n)
    have hKψ : IsProtected (clampDrv (rpath (W · ω)) (r ω)) (r ω) (locLevel w₀ n) (tsupport ψ) :=
      fun y hy => hK y (hψb hy)
    have he := loewnerGreenEnergy_sub_eq_integral (p := 0) (q := (s : ℝ)) hψc hψs hKψ hc
      (r ω).coe_nonneg (locLevel_pos hw₀ n) le_rfl s.coe_nonneg hsr'
    have h1 : ∀ q ∈ Icc (0 : ℝ) s,
        (∫ y, ψ y * kCoef (clampDrv (rpath (W · ω)) (r ω)) q y) =
          N * (2 / fwdMap (rpath (W · ω)) q w₀).im := by
      intro q hq
      have hqr : q ≤ r ω := hq.2.trans hsr'
      have hBD : closedBall w₀ (bumpRadius w₀ n) ⊆
          QuantumZipper.H \ fwdHull (clampDrv (rpath (W · ω)) (r ω)) q := fun y hy =>
        hK.mem_of_le ⟨hq.1, hqr⟩ (closedBall_subset_closedBall (bumpRadius_le hw₀ n) hy)
      have h2 : (∫ y, (2 / fwdMap (clampDrv (rpath (W · ω)) (r ω)) q y).im * ψ y) =
          (2 / fwdMap (clampDrv (rpath (W · ω)) (r ω)) q w₀).im * N :=
        GFF.integral_mul_bumpFun_of_harmonic (FwdHolo.isOpen_compl_fwdHull hc hq.1)
          (harmonicOnNhd_kCoef hc hq.1) (bumpRadius_pos hw₀ n) hBD
      rw [mul_comm N, ← fwdMap_clampDrv_of_le (W := rpath (W · ω)) hqr, ← h2]
      exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    have h3 : (∫ q in (0 : ℝ)..s, (∫ y, ψ y * kCoef (clampDrv (rpath (W · ω)) (r ω)) q y) ^ 2) =
        N ^ 2 * ∫ q in (0 : ℝ)..s, (2 / fwdMap (rpath (W · ω)) q w₀).im ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun q hq => ?_
      rw [uIcc_of_le s.coe_nonneg] at hq
      simp only [h1 q hq]
      ring
    have h4 : loewnerGreenEnergy (clampDrv (rpath (W · ω)) (r ω)) 0 ψ = E₀ := by
      rw [← hE0 ω hω]
      exact (loewnerGreenEnergy_clamp (w := (W · ω)) (s := 0) (r := r ω) zero_le ψ).symm
    rw [h3, h4, ← loewnerGreenEnergy_clamp hs] at he
    linarith
  -- conditional mean and second moment at `σ ∧ t`
  have hcond : ∀ t : ℝ≥0,
      P[fun ω => h ω φ | (hτ t).measurableSpace] =ᵐ[P] (fun ω => ∫ y,
        singularMean κ α β (rpath (W · ω)) ((min (r ω) t : ℝ≥0) : ℝ)
          (u ω (min (r ω) t)) zs y * ψ y) ∧
      P[fun ω => h ω φ ^ 2 | (hτ t).measurableSpace] =ᵐ[P] (fun ω => (∫ y,
        singularMean κ α β (rpath (W · ω)) ((min (r ω) t : ℝ≥0) : ℝ)
          (u ω (min (r ω) t)) zs y * ψ y) ^ 2 +
        loewnerGreenEnergy (rpath (W · ω)) (min (r ω) t : ℝ≥0) ψ) := by
    intro t
    set τ : Ω → WithTop ℝ≥0 := fun ω => min (MartMeans.locStopL w₀ n T ζ G W ω) (t : WithTop ℝ≥0)
      with hτdef
    have hτu : ∀ ω ∈ G, (τ ω).untopD 0 = min (r ω) t := fun ω hω => by
      rw [hτdef]
      dsimp only
      rw [locStopL_of_mem hω, ← WithTop.coe_min, WithTop.untopD_coe]
    have hlt : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω := by
      filter_upwards [hGae] with ω hω
      have h1 : (τ ω : ℝ≥0∞) ≤ (r ω : ℝ≥0∞) := by
        have : τ ω ≤ MartMeans.locStopL w₀ n T ζ G W ω := min_le_left _ _
        rw [locStopL_of_mem hω] at this
        exact this
      exact lt_of_le_of_lt h1 (hsafe n ω hω).1
    have key : ∀ c : ℝ, P[fun ω => cexp (I * ((c * h ω φ : ℝ) : ℂ)) | (hτ t).measurableSpace]
        =ᵐ[P] fun ω => cexp (I * ((c * (∫ y,
          singularMean κ α β (rpath (W · ω)) ((min (r ω) t : ℝ≥0) : ℝ)
            (u ω (min (r ω) t)) zs y * ψ y) : ℝ) : ℂ) -
          (((1 / 2) * (c ^ 2 * loewnerGreenEnergy (rpath (W · ω)) (min (r ω) t : ℝ≥0) ψ) : ℝ)
            : ℂ)) := by
      intro c
      have hcl := hcf τ (hτ t) hlt (c • φ)
      have e1 : (fun ω' => cexp (I * ((h ω' (c • φ) : ℝ) : ℂ))) =
          fun ω' => cexp (I * ((c * h ω' φ : ℝ) : ℂ)) := by
        funext ω'; simp
      rw [e1] at hcl
      filter_upwards [hcl, hGae] with ω hω hωG
      have hcoe : (⇑(c • φ) : ℂ → ℝ) = c • ψ := by
        funext y; simp [hφ, hψ, coe_bumpTestAt]
      have hdisj : Disjoint (tsupport ⇑(c • φ))
          (fwdHull (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0)) := by
        rw [hτu ω hωG]
        refine Disjoint.mono_left ?_ (disjoint_locBall_fwdHull_of_safe (hGgood ω hωG).1.2.1 hw₀ n
          (hsafe n ω hωG) (min_le_left _ _))
        rw [hcoe]
        exact (tsupport_smul_subset_right (fun _ : ℂ => c) ψ).trans hψb
      rw [hω hdisj, hcoe, integral_mul_smul, loewnerGreenEnergy_smul, hτu ω hωG]
    exact ⟨condExp_ae_eq_of_condCharFun ((hint φ).integrable one_le_two) key,
      condExp_sq_ae_eq_of_condCharFun
        ((hτ t).measurableSpace_le_of_le fun ω => min_le_right _ _) (hint φ) key⟩
  -- adaptedness
  have had : ∀ t : ℝ≥0,
      StronglyMeasurable[𝓖 t] (stoppedProcess (singMeanOn κ α β W u zs w₀ G)
        (MartMeans.locStopL w₀ n T ζ G W) t) ∧
      StronglyMeasurable[𝓖 t] (stoppedProcess (clockOn W w₀ G)
        (MartMeans.locStopL w₀ n T ζ G W) t) := by
    intro t
    set ρ : Ω → ℝ≥0 := fun ω => min (if ω ∈ G then r ω else 0) t with hρdef
    have hρ : IsStoppingTime 𝓖 fun ω => (ρ ω : WithTop ℝ≥0) := by
      have h1 := hτ t
      have e : (fun ω => min (MartMeans.locStopL w₀ n T ζ G W ω) (t : WithTop ℝ≥0)) =
          fun ω => ((ρ ω : ℝ≥0) : WithTop ℝ≥0) := by
        funext ω
        rw [hρdef]
        dsimp only
        rw [WithTop.coe_min]
        rfl
      rw [e] at h1
      exact h1
    have hρG : ∀ ω ∈ G, ρ ω = min t (r ω) := fun ω hω => by
      rw [hρdef]; dsimp only; simp only [hω, ↓reduceIte]; rw [min_comm]
    have hρsafe : ∀ ω ∈ G, IsSafeAt (tsupport ψ) (locLevel w₀ n) n (T n ω) (ζ ω) (W · ω) (ρ ω) := by
      intro ω hω
      rw [hρG ω hω]
      exact ((hsafe n ω hω).anti (hwc ω hω) (closedBall_locRad_subset hw₀ n)
        (min_le_right _ _)).subset hψb
    have hρle : hρ.measurableSpace ≤ 𝓖 t :=
      hρ.measurableSpace_le_of_le_const fun ω => WithTop.coe_le_coe.2 (min_le_right _ _)
    have hm := measurable_stoppedPair (κ := κ) (ρL := ρL) (ρR := ρR) (W := W) (VL := VL) (VR := VR)
      (ζ := ζ) (G := G) (φ := ψ) (δ := locLevel w₀ n) hWa hVLa hVRa hwc
      (fun ω hω => (hGgood ω hω).1.2.2.1) hG0 hψc hψs hψH (locLevel_pos hw₀ n) hρ (N := n)
      (σ₀ := T n) hρsafe
    have hx := measurable_stoppedExtra α β hWa hwc hG0 (fun ω hω => (hGgood ω hω).1.1) hzs hw₀
      (fun ω hω => (hGgood ω hω).1.2.2.2.2) hψH (locLevel_pos hw₀ n) hmem₀ hρ hρsafe
    constructor
    · have heq : stoppedProcess (singMeanOn κ α β W u zs w₀ G) (MartMeans.locStopL w₀ n T ζ G W) t
          = fun ω => (if ω ∈ G then
              ((∫ y, meanCan κ ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (ρ ω) y
                  * ψ y),
                loewnerGreenEnergy (rpath (W · ω)) (ρ ω) ψ) else ((0 : ℝ), (0 : ℝ))).1 / N
            + (if ω ∈ G then singExtra α β (rpath (W · ω)) (ρ ω) zs w₀ else 0) := by
        funext ω
        by_cases hω : ω ∈ G
        · rw [hstop _ t ω hω]
          have h1 := (hmean ω hω (min t (r ω)) (min_le_right _ _)).2
          simp only [singMeanOn, hω, ↓reduceIte, hρG ω hω]
          exact h1
        · rw [hstop0 _ t ω hω]
          simp only [singMeanOn, hω, ↓reduceIte, zero_div, add_zero]
      rw [heq]
      exact ((((measurable_fst.comp hm).div_const N).add hx).mono hρle le_rfl).stronglyMeasurable
    · have heq : stoppedProcess (clockOn W w₀ G) (MartMeans.locStopL w₀ n T ζ G W) t
          = fun ω => if ω ∈ G then (E₀ - (if ω ∈ G then
              ((∫ y, meanCan κ ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (ρ ω) y
                  * ψ y),
                loewnerGreenEnergy (rpath (W · ω)) (ρ ω) ψ) else ((0 : ℝ), (0 : ℝ))).2) / N ^ 2
            else 0 := by
        funext ω
        by_cases hω : ω ∈ G
        · rw [hstop _ t ω hω]
          have h1 := henergy ω hω (min t (r ω)) (min_le_right _ _)
          simp only [clockOn, hω, ↓reduceIte, hρG ω hω]
          rw [h1]
          have hN0 := hNpos.ne'
          field_simp
          ring
        · rw [hstop0 _ t ω hω]
          simp only [clockOn, hω, ↓reduceIte]
      rw [heq]
      exact (Measurable.ite (hG t)
        ((measurable_const.sub ((measurable_snd.comp hm).mono hρle le_rfl)).div_const _)
        measurable_const).stronglyMeasurable
  have hτle : ∀ t : ℝ≥0, (hτ t).measurableSpace ≤ mΩ := fun t =>
    (hτ t).measurableSpace_le_of_le fun ω => min_le_right _ _
  have hfirst : ∀ t : ℝ≥0, stoppedProcess (singMeanOn κ α β W u zs w₀ G)
      (MartMeans.locStopL w₀ n T ζ G W) t =ᵐ[P]
        P[fun ω => h ω φ / N | (hτ t).measurableSpace] := by
    intro t
    have hs := condExp_smul (μ := P) N⁻¹ (fun ω => h ω φ) (hτ t).measurableSpace
    have e2 : (fun ω => h ω φ / N) = N⁻¹ • fun ω => h ω φ := by
      funext ω; simp [div_eq_inv_mul]
    rw [e2]
    filter_upwards [(hcond t).1, hs, hGae] with ω h1 h2 hωG
    rw [h2, Pi.smul_apply, h1, smul_eq_mul, hstop _ t ω hωG, min_comm t]
    simp only [singMeanOn, hωG, ↓reduceIte]
    rw [(hmean ω hωG _ (min_le_left _ _)).1, mul_comm (singularMean κ α β _ _ _ _ _),
      inv_mul_cancel_left₀ hNpos.ne']
  refine ⟨martingale_of_ae_eq_condExp_min_const (hσ n)
    (((hint φ).integrable one_le_two).div_const N) (fun t => (had t).1) hfirst, ?_⟩
  have hXi : Integrable (fun ω => h ω φ ^ 2 / N ^ 2 - E₀ / N ^ 2) P :=
    ((hint φ).integrable_sq.div_const _).sub (integrable_const _)
  refine martingale_of_ae_eq_condExp_min_const (hσ n) hXi (fun t => ?_) (fun t => ?_)
  · have e : stoppedProcess (fun t ω => singMeanOn κ α β W u zs w₀ G t ω ^ 2 - clockOn W w₀ G t ω)
        (MartMeans.locStopL w₀ n T ζ G W) t = fun ω =>
          stoppedProcess (singMeanOn κ α β W u zs w₀ G) (MartMeans.locStopL w₀ n T ζ G W) t ω ^ 2
            - stoppedProcess (clockOn W w₀ G) (MartMeans.locStopL w₀ n T ζ G W) t ω := rfl
    rw [e]
    exact ((had t).1.pow 2).sub (had t).2
  · have hs := condExp_smul (μ := P) (N ^ 2)⁻¹ (fun ω => h ω φ ^ 2) (hτ t).measurableSpace
    have hsub := condExp_sub ((hint φ).integrable_sq.div_const (N ^ 2))
      (integrable_const (μ := P) (E₀ / N ^ 2)) (hτ t).measurableSpace
    have hcst : P[fun _ => E₀ / N ^ 2 | (hτ t).measurableSpace] = fun _ => E₀ / N ^ 2 :=
      condExp_const (hτle t) _
    have e2 : (fun ω => h ω φ ^ 2 / N ^ 2) = (N ^ 2)⁻¹ • fun ω => h ω φ ^ 2 := by
      funext ω; simp [div_eq_inv_mul]
    rw [show (fun ω => h ω φ ^ 2 / N ^ 2 - E₀ / N ^ 2) =
        (fun ω => h ω φ ^ 2 / N ^ 2) - fun _ => E₀ / N ^ 2 from rfl]
    rw [e2] at hsub ⊢
    filter_upwards [(hcond t).2, hs, hsub, hGae] with ω h1 h2 h3 hωG
    rw [h3, Pi.sub_apply, h2, Pi.smul_apply, h1, hcst, smul_eq_mul, hstop _ t ω hωG, min_comm t]
    simp only [singMeanOn, clockOn, hωG, ↓reduceIte]
    rw [(hmean ω hωG _ (min_le_left _ _)).1, henergy ω hωG _ (min_le_left _ _)]
    have hN0 := hNpos.ne'
    field_simp
    ring

end Main

end IGBlueprint.PrintedIV
