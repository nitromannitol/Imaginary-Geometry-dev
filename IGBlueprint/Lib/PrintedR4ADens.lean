import IGBlueprint.Lib.PrintedR4ASing
import IGBlueprint.Lib.PrintedR4AHeight
import IGBlueprint.Lib.PrintedR4AWindow
import IGBlueprint.Lib.PrintedR4AOpt

/-!
# One density process for all windows

The density of a window at a time `r`, divided by a constant of the window, is
`exp (∫ h_r ψ)` with `h_r = m_r - u₀ + flowShift_r / 2`, and this does not depend on the window.
So the windows give one process `dens`, which has the optional sampling property up to the exit
time of every window, and hence up to the maximum of finitely many exit times.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Topology Metric Complex InnerProductSpace
open QuantumZipper InteractingSLE InteractingSLE.GB7a InteractingSLE.Coupling InteractingSLE.Ito LQGMetric GFF
open scoped NNReal ENNReal ComplexConjugate Real ContDiff Laplacian

namespace IGBlueprint.PrintedIV.R4A

/-! ### Drivers which agree up to a time -/

theorem isForwardSol_congr_drive {v w : ℝ → ℝ} {t : ℝ} (h : EqOn v w (Icc 0 t)) {z : ℂ}
    {f : ℝ → ℂ} : IsForwardSol v z t f ↔ IsForwardSol w z t f := by
  refine and_congr_right fun _ => forall₂_congr fun s hs => ?_
  rw [h hs]

theorem clear_congr_eqOn {v w : ℝ → ℝ} {S : Set ℂ} {c r : ℝ} (h : EqOn v w (Icc 0 r))
    (hr : 0 ≤ r) (hC : Clear v S c r) : Clear w S c r := by
  intro y hy
  obtain ⟨⟨u, hu⟩, hle⟩ := hC y hy
  refine ⟨⟨u, (isForwardSol_congr_drive h).1 hu⟩, ?_⟩
  have e : fwdMap v r y = fwdMap w r y := fwdMap_congr_of_eqOn_of_le h le_rfl
  rwa [← e]

/-- A path which is continuous before `ζ` agrees up to a time `r < ζ` with a continuous one. -/
theorem exists_drive_eqOn {x : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hx : ContinuousOn x {t : ℝ≥0 | (t : ℝ≥0∞) < ζ}) (hx0 : x 0 = 0) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < ζ) :
    ∃ v : ℝ → ℝ, Continuous v ∧ v 0 = 0 ∧ EqOn v (fun s : ℝ => x s.toNNReal) (Icc 0 (r : ℝ)) ∧
      fwdHull v r = fwdHull (fun s : ℝ => x s.toNNReal) r ∧
      fwdMap v r = fwdMap (fun s : ℝ => x s.toNNReal) r ∧
      logDerivFwd v r = logDerivFwd (fun s : ℝ => x s.toNNReal) r := by
  obtain ⟨c, hrc, hcz⟩ := exists_between hr
  lift c to ℝ≥0 using hcz.ne_top
  have hrc' : (r : ℝ) < c := by exact_mod_cast ENNReal.coe_lt_coe.1 hrc
  have hc : ContinuousOn (fun s : ℝ => x s.toNNReal) (Icc 0 (c : ℝ)) :=
    continuousOn_rpath (u := x) hx hcz
  refine ⟨clampDrv (fun s : ℝ => x s.toNNReal) c, continuous_clampDrv c.coe_nonneg hc,
    by simp [clampDrv, hx0], fun s hs => ?_, ?_, ?_, ?_⟩
  · exact clampDrv_eqOn (W := fun s : ℝ => x s.toNNReal) ⟨hs.1, hs.2.trans hrc'.le⟩
  · exact InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt r.coe_nonneg hrc' clampDrv_eqOn
  · exact funext fun z => fwdMap_clampDrv_of_le hrc'.le
  · exact funext fun z => logDerivFwd_clampDrv_of_le r.coe_nonneg hrc'.le

/-! ### The window identity without a test function of its own -/

section Identity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {U : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ} {κ : ℝ}

theorem windowExp_zero (ψ : ℂ → ℝ) (r : Ω → ℝ≥0) (o : Ω) :
    windowExp κ X U ψ (0 : TestOn upperHalfPlaneOpens) r o = (densN κ X U ψ r o : ℂ) := by
  have h0 : ⇑(0 : TestOn upperHalfPlaneOpens) = fun _ => (0 : ℝ) := rfl
  simp only [windowExp, densN, h0, flowMean, flowPair, flowPot, mul_zero, integral_zero,
    Complex.ofReal_zero, zero_div, add_zero, sub_zero]
  push_cast
  rfl

theorem safeAt_zero {ψ : ℂ → ℝ} {N : ℝ} {o : Ω} {r : ℝ≥0} (life : (r : ℝ≥0∞) < ζ o)
    (disj : Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => X s.toNNReal o) r))
    (arg : ∀ y ∈ H \ fwdHull (fun s : ℝ => X s.toNNReal o) r, ψ y ≠ 0 →
      |(logDerivFwd (fun s : ℝ => X s.toNNReal o) r y).im| ≤ N) :
    SafeAt X ζ ψ (0 : TestOn upperHalfPlaneOpens) N o r := by
  have h0 : ⇑(0 : TestOn upperHalfPlaneOpens) = fun _ => (0 : ℝ) := rfl
  refine ⟨life, disj, ?_, fun y hy hne => arg y hy (hne.resolve_right fun h => h (by rw [h0]))⟩
  rw [h0]
  simp [tsupport, Function.support]

theorem densN_identity (hF : CfFacts κ P 𝓕 X ζ U u₀) {B : ℝ}
    (hU : ∀ o s, ∀ y ∈ H, |U o s y| ≤ B) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {N : ℝ} {σ τ : Ω → ℝ≥0}
    (hσ : IsST (usualAugmentation 𝓕 P) σ) (hτ : IsST (usualAugmentation 𝓕 P) τ)
    (hστ : ∀ o, σ o ≤ τ o)
    (hsσ : ∀ᵐ o ∂P, SafeAt X ζ ψ (0 : TestOn upperHalfPlaneOpens) N o (σ o))
    (hsτ : ∀ᵐ o ∂P, SafeAt X ζ ψ (0 : TestOn upperHalfPlaneOpens) N o (τ o))
    {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S) :
    ∫ o in S, densN κ X U ψ τ o ∂P = ∫ o in S, densN κ X U ψ σ o ∂P := by
  have h := setIntegral_windowExp_eq hF hU hψ hψc (0 : TestOn upperHalfPlaneOpens) hσ hτ hστ
    hsσ hsτ hS
  simp only [windowExp_zero, integral_complex_ofReal] at h
  exact_mod_cast h

theorem integrable_densN (hF : CfFacts κ P 𝓕 X ζ U u₀) {B : ℝ}
    (hU : ∀ o s, ∀ y ∈ H, |U o s y| ≤ B) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {N : ℝ} {σ : Ω → ℝ≥0}
    (hσ : IsST (usualAugmentation 𝓕 P) σ)
    (hsσ : ∀ᵐ o ∂P, SafeAt X ζ ψ (0 : TestOn upperHalfPlaneOpens) N o (σ o)) :
    Integrable (densN κ X U ψ σ) P := by
  have h := (windowExp_facts hF hU hψ hψc (0 : TestOn upperHalfPlaneOpens) hσ hσ
    (fun _ => le_rfl) hsσ hsσ MeasurableSet.univ).1.1
  rw [Measure.restrict_univ] at h
  refine h.re.congr (Eventually.of_forall fun o => ?_)
  show (windowExp κ X U ψ (0 : TestOn upperHalfPlaneOpens) σ o).re = densN κ X U ψ σ o
  rw [windowExp_zero]
  exact Complex.ofReal_re _

end Identity

/-! ### The windows -/

/-- A window: a rational polyline from `z` and a level, above the start `a` of the gauge. -/
abbrev Win (z : ℂ) (a : ℝ≥0) : Type :=
  {q : List (ℚ × ℚ) × ℕ // WinOK z q.1 q.2 ∧ (a : ℝ) ≤ q.2}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {U : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ} {κ α β : ℝ} {z : ℂ} {a : ℝ≥0}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {B : ℝ}

/-- The cutoff of a window. -/
def winK (α β : ℝ) (q : Win z a) : ℂ → ℝ := Classical.choose (exists_winK α β q.2.1)

theorem cutWindow_winK (α β : ℝ) (q : Win z a) :
    CutWindow α β z (polyV z q.1.1) q.1.1.length (winK α β q) (winC z q.1.1 q.1.2) :=
  Classical.choose_spec (exists_winK α β q.2.1)

/-- What holds in a window at the time `r`. -/
structure AtWin (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (q : Win z a) (o : Ω) (r : ℝ≥0) : Prop where
  life : (r : ℝ≥0∞) < ζ o
  level : (r : ℝ) ≤ q.1.2
  clear : Clear (fun s : ℝ => X s.toNNReal o) (winS z q.1.1 q.1.2) (winc q.1.2) r
  drive : ∀ s ≤ r, |X s o| ≤ q.1.2
  left : ∀ s ≤ r, ∀ i, |VL i s o| ≤ q.1.2
  right : ∀ s ≤ r, ∀ i, |VR i s o| ≤ q.1.2

/-- The logarithm of the density, computed with the cutoff of a window. -/
def drvL (κ α β : ℝ) (z : ℂ) (u₀ : ℂ → ℝ) (X : ℝ≥0 → Ω → ℝ) (U : Ω → ℝ≥0 → ℂ → ℝ)
    (q : Win z a) (o : Ω) (r : ℝ≥0) : ℝ :=
  ∫ v in H, driveH κ α β (fun s : ℝ => X s.toNNReal o) r z (U o r) u₀ v * testOf (winK α β q) v

/-- The constant of a window. -/
def winConst (α β : ℝ) (u₀ : ℂ → ℝ) (q : Win z a) : ℝ :=
  (∫ y in H, u₀ y * testOf (winK α β q) y) +
    (∫ y in H, testOf (winK α β q) y * winK α β q y) / 2

open Classical in
/-- **The density process**: the same in all windows. -/
def dens (κ α β : ℝ) (z : ℂ) (a : ℝ≥0) (u₀ : ℂ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (U : Ω → ℝ≥0 → ℂ → ℝ) (r : ℝ≥0) (o : Ω) : ℝ :=
  if h : ∃ q : Win z a, AtWin X VL VR ζ q o r then
    Real.exp (drvL κ α β z u₀ X U h.choose o r)
  else 1

/-- The facts on the harmonic functions of the ordinary line. -/
structure ExtData (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (U : Ω → ℝ≥0 → ℂ → ℝ) (u₀ : ℂ → ℝ) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ) (B : ℝ) :
    Prop where
  bdd : ∀ o s, ∀ y ∈ H, |U o s y| ≤ B
  ext₀ : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR vL₀ vR₀)
    (forceJumpSet vL₀ vR₀) u₀
  start : ∀ᵐ o ∂P, ∀ y ∈ H, U o 0 y = u₀ y
  ext : ∀ᵐ o ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ o →
    IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR (fun i => VL i t o - X t o) (fun i => VR i t o - X t o))
      (forceJumpSet (fun i => VL i t o - X t o) (fun i => VR i t o - X t o)) (U o t)

/-- What a window gives for a continuous driver which agrees with the path up to `r`. -/
theorem AtWin.drive_facts {q : Win z a} {o : Ω} {r : ℝ≥0} (h : AtWin X VL VR ζ q o r)
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0) :
    ∃ v : ℝ → ℝ, Continuous v ∧ v 0 = 0 ∧ (∀ s ∈ Icc (0 : ℝ) r, |v s| ≤ q.1.2) ∧
      EqOn v (fun s : ℝ => X s.toNNReal o) (Icc 0 (r : ℝ)) ∧
      Clear v (winS z q.1.1 q.1.2) (winc q.1.2) r ∧
      fwdHull v r = fwdHull (fun s : ℝ => X s.toNNReal o) r ∧
      fwdMap v r = fwdMap (fun s : ℝ => X s.toNNReal o) r ∧
      logDerivFwd v r = logDerivFwd (fun s : ℝ => X s.toNNReal o) r ∧
      fwdHull v r ⊆ winC z q.1.1 q.1.2 := by
  obtain ⟨v, hv, hv0, heq, hK1, hK2, hK3⟩ := exists_drive_eqOn hpath.1 hpath.2 h.life
  have hb : ∀ s ∈ Icc (0 : ℝ) r, |v s| ≤ q.1.2 := fun s hs => by
    rw [heq hs]
    exact h.drive _ (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hC : Clear v (winS z q.1.1 q.1.2) (winc q.1.2) r :=
    clear_congr_eqOn heq.symm r.coe_nonneg h.clear
  exact ⟨v, hv, hv0, hb, heq, hC, hK1, hK2, hK3,
    hull_subset_winC hv hv0 r.coe_nonneg h.level q.2.1.one hb winc_pos hC⟩

/-- The density of a window is the constant of the window times `exp (drvL)`. -/
theorem densN_eq_exp {q : Win z a} {o : Ω} {r : Ω → ℝ≥0} (h : AtWin X VL VR ζ q o (r o))
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0)
    (hharm : HarmonicOnNhd (U o (r o)) H) (hU : ∀ y ∈ H, |U o (r o) y| ≤ B)
    (hu₀ : HarmonicOnNhd u₀ H) {B₀ : ℝ} (hu₀b : ∀ y ∈ H, |u₀ y| ≤ B₀) (hz : 0 < z.im) :
    densN κ X U (testOf (winK α β q)) r o =
      Real.exp (winConst α β u₀ q) * Real.exp (drvL κ α β z u₀ X U q o (r o)) := by
  obtain ⟨v, hv, hv0, hb, -, hC, hK1, hK2, hK3, hsub⟩ := h.drive_facts hpath
  set w : ℝ → ℝ := fun s => X s.toNNReal o with hwdef
  set t : ℝ := (r o : ℝ) with htdef
  have ht : 0 ≤ t := (r o).coe_nonneg
  set K := winK α β q with hKdef
  have hw := cutWindow_winK α β q
  rw [← hKdef] at hw
  set ψ := testOf K with hψdef
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  have hUm : MeasurableSet (H \ fwdHull v t) := (FwdHolo.isOpen_compl_fwdHull hv ht).measurableSet
  have hψc : Continuous ψ := continuous_testOf hw.smooth
  have hψs : HasCompactSupport ψ := hasCompactSupport_testOf hw.supp
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψs
  have hull : ∀ y ∈ H, y ∉ H \ fwdHull v t → y ∈ winC z q.1.1 q.1.2 := fun y hyH hy =>
    hsub (by_contra fun hc => hy ⟨hyH, hc⟩)
  have h0 : ∀ y ∈ H, y ∉ H \ fwdHull v t → ψ y = 0 := fun y hyH hy =>
    (hw.testOf_eventuallyEq_zero (hull y hyH hy)).self_of_nhds
  obtain ⟨M, R, hFψ⟩ := exists_flowTest_testOf α β hw.pos hw.disj hull hw.smooth hw.supp hw.eq
  -- the energy
  have hpot : ∀ y ∈ H, ψ y * flowPot v t ψ y = ψ y * K y + ψ y * flowShift α β v t z y := by
    intro y hy
    by_cases hyU : y ∈ H \ fwdHull v t
    · rw [hψdef, flowPot_testOf α β hv hv0 ht hw.pos hw.disj hull hw.smooth hw.supp hw.odd hw.eq
        hyU, hw.start]
      ring
    · rw [h0 y hy hyU, zero_mul, zero_mul, zero_mul, add_zero]
  have hi1 : IntegrableOn (fun y => ψ y * flowPot v t ψ y) H := integrableOn_pair hFψ hFψ hv ht
  have hi2 : IntegrableOn (fun y => ψ y * K y) H :=
    ((hψc.mul hw.smooth.continuous).integrable_of_hasCompactSupport hψs.mul_right).integrableOn
  have hi3 : IntegrableOn (fun y => ψ y * flowShift α β v t z y) H := by
    refine (hi1.sub hi2).congr ?_
    filter_upwards [ae_restrict_mem hHm] with y hy
    rw [Pi.sub_apply, hpot y hy]
    ring
  have hE : flowPair v t ψ ψ = (∫ y in H, ψ y * K y) + ∫ y in H, ψ y * flowShift α β v t z y := by
    rw [flowPair, ← integral_add hi2 hi3]
    exact setIntegral_congr_fun hHm hpot
  -- the mean
  set m := couplingMean κ v t (U o (r o)) with hm
  have hmc : ContinuousOn m (H \ fwdHull v t) := continuousOn_couplingMean hv ht hharm
  have hmb : ∀ y ∈ H \ fwdHull v t, ψ y ≠ 0 → |m y| ≤ |B| + |chiC κ| * |winN q.1.2| := by
    intro y hy hne
    have h1 : |U o (r o) (fwdMap v t y)| ≤ |B| :=
      (hU _ (FwdHolo.mapsTo_fwdMap hv ht hy)).trans (le_abs_self _)
    have h2 : |(logDerivFwd v t y).im| ≤ |winN q.1.2| :=
      (abs_im_logDerivFwd_window hw q.2.1 hv hv0 ht h.level hb hC hy hne).trans (le_abs_self _)
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hi4 : IntegrableOn (fun y => m y * ψ y) H :=
    (integrableOn_mean hFψ hv ht hmc hmb hψi.abs.integrableOn (fun _ => le_rfl)
      (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))).1
  have hi5 : IntegrableOn (fun y => u₀ y * ψ y) H := by
    refine Integrable.bdd_mul (c := B₀) hψi.integrableOn
      (ContinuousOn.aestronglyMeasurable (fun y hy => (hu₀ y hy).1.continuousAt.continuousWithinAt)
        hHm) ?_
    filter_upwards [ae_restrict_mem hHm] with y hy
    rw [Real.norm_eq_abs]
    exact hu₀b y hy
  -- the logarithm of the density, for the driver `v`
  have hD : drvL κ α β z u₀ X U q o (r o) =
      ∫ y in H, driveH κ α β v t z (U o (r o)) u₀ y * ψ y := by
    have e : driveH κ α β w t z (U o (r o)) u₀ = driveH κ α β v t z (U o (r o)) u₀ := by
      funext y
      simp only [driveH, couplingMean, flowShift, quotLog, hK1, hK2, hK3]
    show (∫ y in H, driveH κ α β w t z (U o (r o)) u₀ y * ψ y) = _
    rw [e]
  have hD' : drvL κ α β z u₀ X U q o (r o) =
      (∫ y in H, m y * ψ y) - (∫ y in H, u₀ y * ψ y) +
        (∫ y in H, ψ y * flowShift α β v t z y) / 2 := by
    rw [hD, ← integral_sub hi4 hi5, ← integral_div]
    rw [← integral_add (f := fun y => m y * ψ y - u₀ y * ψ y)
      (g := fun y => ψ y * flowShift α β v t z y / 2) (hi4.sub hi5) (hi3.div_const 2)]
    refine setIntegral_congr_fun hHm fun y _ => ?_
    simp only [driveH, ← hm]
    ring
  have hmean : flowMean (couplingMean κ w t (U o (r o))) ψ = ∫ y in H, m y * ψ y := by
    have e : couplingMean κ w t (U o (r o)) = m := by
      funext y; simp only [hm, couplingMean, hK2, hK3]
    rw [e, flowMean]
  have hpair : flowPair w t ψ ψ = flowPair v t ψ ψ := (flowPair_congr hK1 hK2 ψ ψ).symm
  show Real.exp (flowMean (couplingMean κ w t (U o (r o))) ψ + flowPair w t ψ ψ / 2) = _
  rw [← Real.exp_add, hmean, hpair, hE, hD', winConst, ← hψdef]
  congr 1
  ring

/-- **The density does not depend on the window.** -/
theorem drvL_eq {q q' : Win z a} {o : Ω} {r : ℝ≥0} (h : AtWin X VL VR ζ q o r)
    (h' : AtWin X VL VR ζ q' o r)
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0)
    (ha₀L : ∀ i, |vL₀ i| ≤ a) (ha₀R : ∀ i, |vR₀ i| ≤ a)
    (hext₀ : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR vL₀ vR₀)
      (forceJumpSet vL₀ vR₀) u₀)
    (hext : IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR (fun i => VL i r o - X r o) (fun i => VR i r o - X r o))
      (forceJumpSet (fun i => VL i r o - X r o) (fun i => VR i r o - X r o)) (U o r))
    (hz : 0 < z.im) :
    drvL κ α β z u₀ X U q o r = drvL κ α β z u₀ X U q' o r := by
  obtain ⟨v, hv, hv0, hb, heq, hC, hK1, hK2, hK3, hsub⟩ := h.drive_facts hpath
  have ht : (0 : ℝ) ≤ r := r.coe_nonneg
  set m : ℝ := min (q.1.2 : ℝ) q'.1.2 with hm
  have ham : (a : ℝ) ≤ m := le_min q.2.2 q'.2.2
  have hb' : ∀ s ∈ Icc (0 : ℝ) r, |v s| ≤ m := fun s hs => by
    refine le_min (hb s hs) ?_
    rw [heq hs]
    exact h'.drive _ (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hC' : Clear v (winS z q'.1.1 q'.1.2) (winc q'.1.2) r :=
    clear_congr_eqOn heq.symm r.coe_nonneg h'.clear
  have hb'' : ∀ s ∈ Icc (0 : ℝ) r, |v s| ≤ q'.1.2 := fun s hs =>
    (hb' s hs).trans (min_le_right _ _)
  have hsub' : fwdHull v r ⊆ winC z q'.1.1 q'.1.2 :=
    hull_subset_winC hv hv0 ht h'.level q'.2.1.one hb'' winc_pos hC'
  have hvr : v r = X r o :=
    (heq (right_mem_Icc.2 ht)).trans (congrArg (fun t => X t o) Real.toNNReal_coe)
  have hfar : FarData κ ρL ρR v r m (fun i => VL i r o) vL₀ (fun i => VR i r o) vR₀ (U o r)
      u₀ :=
    { drive := hb'
      left₀ := fun i => (ha₀L i).trans ham
      right₀ := fun i => (ha₀R i).trans ham
      left := fun i => le_min (h.left r le_rfl i) (h'.left r le_rfl i)
      right := fun i => le_min (h.right r le_rfl i) (h'.right r le_rfl i)
      ext₀ := hext₀
      ext := by rw [hvr]; exact hext }
  have hw := cutWindow_winK α β q
  have hw' := cutWindow_winK α β q'
  have hzU : z ∈ H \ fwdHull v r := hw.mem_compl_hull hsub
  have r1 : ∀ x : ℝ, |x| ≤ m → (x : ℂ) ∈ winC z q.1.1 q.1.2 := fun x hx =>
    ofReal_mem_winC q.2.1 (hx.trans (min_le_left _ _))
  have r2 : ∀ x : ℝ, |x| ≤ m → (x : ℂ) ∈ winC z q'.1.1 q'.1.2 := fun x hx =>
    ofReal_mem_winC q'.2.1 (hx.trans (min_le_right _ _))
  have e : driveH κ α β (fun s : ℝ => X s.toNNReal o) r z (U o r) u₀ =
      driveH κ α β v r z (U o r) u₀ := by
    funext y
    simp only [driveH, couplingMean, flowShift, quotLog, hK1, hK2, hK3]
  unfold drvL
  rw [e]
  exact (integral_driveH_window_eq hv hv0 ht hfar hzU hw hw' hsub hsub' r1 r2).2.2

/-- Almost surely, `dens` is `exp (drvL)` in every window which is open. -/
theorem dens_eq_ae (hF : CfFacts κ P 𝓕 X ζ U u₀)
    (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (ha₀L : ∀ i, |vL₀ i| ≤ a) (ha₀R : ∀ i, |vR₀ i| ≤ a) (hz : 0 < z.im) :
    ∀ᵐ o ∂P, ∀ (q : Win z a) (r : ℝ≥0), AtWin X VL VR ζ q o r →
      dens κ α β z a u₀ X VL VR ζ U r o = Real.exp (drvL κ α β z u₀ X U q o r) := by
  filter_upwards [hF.path, hE.ext] with o hpath hext q r hq
  have h : ∃ q : Win z a, AtWin X VL VR ζ q o r := ⟨q, hq⟩
  rw [dens, dif_pos h]
  congr 1
  exact drvL_eq h.choose_spec hq hpath ha₀L ha₀R hE.ext₀ (hext r hq.life) hz

end IGBlueprint.PrintedIV.R4A
