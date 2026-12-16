import IGBlueprint.Lib.N2_2Act2
import IGBlueprint.Lib.N2_2Act3
import IGBlueprint.Lib.N2_2Ref4
import InteractingSLE.Spec.Ito.Filtration
import InteractingSLE.Spec.Sec4.Special3Thin

/-!
# Node 2.2, item 4: the coupling at a protected stop

A protected stop of a test `ψ` (`IsProt`) is a stopping time `σ` of the coupling filtration with a good event `G`
(known at time `0`, of full measure) on which Leo's `IsGoodTest` holds. Along it:

* the Poisson factor `θ_z` at a point of the support, cut at `σ`, is bounded by `2/δ` and equals `Im(2/f_u(z))` before
  `σ` (`abs_thetaZ_le`, `thetaZ_eq`);
* the stopped noise is the Brownian motion stopped at `σ` (`stoppedNoise_eq`), and the drift of `θ_z` is the time
  integral of Leo's bracket (`driftT_thetaZ_eq`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The left force points. -/
def drvL (w : Word) (X : Ω → Stage) : Fin w.left.length → ℝ≥0 → Ω → ℝ :=
  fun i t ω => (X ω).toDrive.left w i t

/-- The right force points. -/
def drvR (w : Word) (X : Ω → Stage) : Fin w.right.length → ℝ≥0 → Ω → ℝ :=
  fun i t ω => (X ω).toDrive.right w i t

theorem evol (hC : SignedCoupling q w P F X B h) :
    IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F (drvW X) (drvL w X) (drvR w X) B (drvζ X) :=
  hC.2.1.1

/-- A chosen bounded harmonic extension of the boundary data at every time. -/
def uExt (q : ℝ) (w : Word) (X : Ω → Stage) (ω : Ω) (s : ℝ≥0) : ℂ → ℝ :=
  Classical.choose (Sec4.exists_isBoundedHarmonicExtension_forceBoundaryData q w.ρL w.ρR
    (fun i => drvL w X i s ω - drvW X s ω) (fun i => drvR w X i s ω - drvW X s ω))

theorem uExt_spec (q : ℝ) (w : Word) (X : Ω → Stage) (ω : Ω) (s : ℝ≥0) :
    IsBoundedHarmonicExtension
      (forceBoundaryData q w.ρL w.ρR (fun i => drvL w X i s ω - drvW X s ω)
        (fun i => drvR w X i s ω - drvW X s ω))
      (forceJumpSet (fun i => drvL w X i s ω - drvW X s ω) (fun i => drvR w X i s ω - drvW X s ω))
      (uExt q w X ω s) :=
  Classical.choose_spec (Sec4.exists_isBoundedHarmonicExtension_forceBoundaryData q w.ρL w.ρR
    (fun i => drvL w X i s ω - drvW X s ω) (fun i => drvR w X i s ω - drvW X s ω))

/-- **A protected stop of the test `ψ`** with its good event `G`. -/
structure IsProt (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (q : ℝ) (w : Word) (X : Ω → Stage)
    (B : ℝ≥0 → Ω → ℝ) (ψ : HTest) (σ : Ω → ℝ≥0) (G : Set Ω) (δ R N : ℝ) : Prop where
  stop : IsStoppingTime (filt F P) fun ω => (σ ω : WithTop ℝ≥0)
  meas : MeasurableSet[filt F P 0] G
  null : P Gᶜ = 0
  good : ∀ ω ∈ G, IsGoodTest q w.xL w.xR w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B (drvζ X) ψ σ δ R N ω
  sub : G ⊆ goodSet P X ∩ contSet P B
  pos : 0 < δ

/-- The stop as a time with values in `[0, ∞]`. -/
def stopE (σ : Ω → ℝ≥0) : Ω → ℝ≥0∞ := fun ω => (σ ω : ℝ≥0∞)

theorem max_lt_of_ofReal_lt {u : ℝ} {s : ℝ≥0} (h : ENNReal.ofReal u < (s : ℝ≥0∞)) : max u 0 < s := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]
    have : (0 : ℝ≥0∞) < s := lt_of_le_of_lt bot_le h
    exact_mod_cast ENNReal.coe_pos.1 this
  · rw [max_eq_left hu]
    have := (ENNReal.ofReal_lt_iff_lt_toReal hu ENNReal.coe_ne_top).1 h
    simpa using this

theorem ofReal_lt_coe {u : ℝ} (hu0 : 0 ≤ u) {s : ℝ≥0} (h : u < s) : ENNReal.ofReal u < (s : ℝ≥0∞) :=
  (ENNReal.ofReal_lt_iff_lt_toReal hu0 ENNReal.coe_ne_top).2 (by simpa using h)

/-- The Poisson factor at `z`, cut at the protected stop and at the good event. -/
def thetaZ (P : Measure Ω) (X : Ω → Stage) (σ : Ω → ℝ≥0) (G : Set Ω) (z : ℂ) (ω : Ω) (u : ℝ) : ℝ :=
  if ω ∈ G ∧ ENNReal.ofReal u < (σ ω : ℝ≥0∞) then pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω) else 0

section Prot

variable {ψ : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

theorem IsProt.pk_eq (hp : IsProt P F q w X B ψ σ G δ R N) {z : ℂ} (hz : z ∈ tsupport ψ) {ω : Ω}
    (hω : ω ∈ G) {u : ℝ} (hcut : ENNReal.ofReal u < (σ ω : ℝ≥0∞)) :
    pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω) = kCoef (rpath (drvW X · ω)) (max u 0) z := by
  have hg := hp.good ω hω
  have hlife : ENNReal.ofReal u < drvζ X ω := hcut.trans hg.2.2.1
  have hzH : z ∈ H := ψ.tsupport_subset hz
  simp only [pkW, (hp.sub hω).1, hlife, hzH, and_self, ite_true]
  exact N2_2Act.pk_eq_kCoef ψ.tsupport_subset hg hz (le_max_right u 0) (max_lt_of_ofReal_lt hcut)

theorem IsProt.abs_thetaZ_le (hp : IsProt P F q w X B ψ σ G δ R N) {z : ℂ} (hz : z ∈ tsupport ψ)
    (ω : Ω) (u : ℝ) : |thetaZ P X σ G z ω u| ≤ 2 / δ := by
  by_cases hc : ω ∈ G ∧ ENNReal.ofReal u < (σ ω : ℝ≥0∞)
  · simp only [thetaZ, hc, and_self, ite_true]
    rw [hp.pk_eq hz hc.1 hc.2]
    exact N2_2Act.abs_kCoef_le ψ.tsupport_subset (hp.good ω hc.1) hp.pos hz (le_max_right u 0)
      (max_lt_of_ofReal_lt hc.2).le
  · simp only [thetaZ, hc, ite_false, abs_zero]
    exact div_nonneg zero_le_two hp.pos.le

theorem IsProt.thetaZ_eq (hp : IsProt P F q w X B ψ σ G δ R N) {z : ℂ} (hz : z ∈ tsupport ψ) {ω : Ω}
    (hω : ω ∈ G) {u : ℝ} (hu0 : 0 ≤ u) (hu : u < σ ω) :
    thetaZ P X σ G z ω u = (2 / fwdMap (fun s : ℝ => drvW X s.toNNReal ω) u z).im := by
  have hcut := ofReal_lt_coe hu0 hu
  simp only [thetaZ, hω, hcut, and_self, ite_true]
  rw [hp.pk_eq hz hω hcut, max_eq_left hu0]
  rfl

theorem stoppedNoise_eq {σ : Ω → ℝ≥0} {ω : Ω} (hω : ω ∈ contSet P B) (r : ℝ≥0) :
    stoppedProcess (noiseC P B) (stopE σ) r ω = B (min r (σ ω)) ω := by
  simp only [stoppedProcess, noiseC, WholeField.noiseOn, if_pos hω, stopE]
  congr 1

/-- The drift of the cut factor is the time integral of the bracket density up to `r ∧ σ`. -/
theorem IsProt.driftT_thetaZ_eq (hp : IsProt P F q w X B ψ σ G δ R N) {z : ℂ} (hz : z ∈ tsupport ψ)
    {ω : Ω} (hω : ω ∈ G) (r : ℝ≥0) :
    driftT (thetaZ P X σ G z) (stopE σ) r ω =
      ∫ s in (0 : ℝ)..(min r (σ ω) : ℝ≥0), (2 / fwdMap (fun s : ℝ => drvW X s.toNNReal ω) s z).im := by
  rw [intervalIntegral.integral_of_le (min r (σ ω)).coe_nonneg, driftT]
  have hset : ∀ u, u ∈ Ioc 0 (r : ℝ) ∩ below (stopE σ) ω ↔ 0 < u ∧ u ≤ r ∧ u < σ ω := by
    intro u
    simp only [mem_inter_iff, mem_Ioc, below, mem_setOf_eq, stopE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, by simpa [max_eq_left h1.le] using max_lt_of_ofReal_lt h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, ofReal_lt_coe h1.le h3⟩
  have hae : (Ioc 0 (r : ℝ) ∩ below (stopE σ) ω : Set ℝ) =ᵐ[volume]
      (Ioo 0 ((min r (σ ω) : ℝ≥0) : ℝ) : Set ℝ) := by
    rcases lt_or_ge r (σ ω) with hrs | hsr
    · have e : Ioc 0 (r : ℝ) ∩ below (stopE σ) ω = Ioc 0 ((min r (σ ω) : ℝ≥0) : ℝ) := by
        ext u
        rw [hset, min_eq_left hrs.le, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, lt_of_le_of_lt h2 (by exact_mod_cast hrs)⟩
      rw [e]
      exact Ioo_ae_eq_Ioc.symm
    · have e : Ioc 0 (r : ℝ) ∩ below (stopE σ) ω = Ioo 0 ((min r (σ ω) : ℝ≥0) : ℝ) := by
        ext u
        rw [hset, min_eq_right hsr, mem_Ioo]
        constructor
        · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, h3.le.trans (by exact_mod_cast hsr), h3⟩
      rw [e]
  rw [setIntegral_congr_set hae, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  exact hp.thetaZ_eq hz hω hu.1.le (lt_of_lt_of_le hu.2 (by exact_mod_cast min_le_right r (σ ω)))

end Prot

end IGBlueprint.Lib.N2_2Integrand
