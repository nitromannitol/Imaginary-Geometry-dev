import IGBlueprint.Lib.ExtYuFormula
import IGBlueprint.Lib.ExtYuTower
import IGBlueprint.Lib.ExtYuDrive

/-!
# The two arms of one field

`Arms`: a field `h`, its right flow line `R` with the coupling of its driver, and the left flow line `L`, a
determined marked local set with its conditional mean. `Arms.facts`: the almost sure facts under the
conditional law given the left line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint
open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Coupling InteractingSLE.Sec7
open InteractingSLE.Sec7.PocketStopWallsFin
open InteractingSLE.Restart.DomainMarkov (dyT)

/-- Two flow lines of one field. -/
structure Arms {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (κ ρ : ℝ) (w : Word) (h : Ω → HField)
    (u : ℂ → ℝ) {nL nR : ℕ} (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (Bm : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (L R : Ω → ℝ≥0 → ℂ) (M : Curve → ℂ → ℝ) : Prop where
  coup : IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR Bm ζ h
  mean : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR xL xR) (forceJumpSet xL xR) u
  drv : IsMeasurableKilledDriving W VL VR ζ
  life : ∀ᵐ ω ∂P, ζ ω = ⊤
  det : LP.IsFieldDeterminedHistory P (centredField h u) W VL VR ζ
  Lc : ∀ ω, Continuous (L ω)
  Lm : ∀ t, Measurable fun ω => L ω t
  marked : MarkedSet (coordSigma L) P (centredField h u) (traceH L)
  given : IsMeanGiven P (centredField h u) (traceH L) u
    (fun ω z => M (codeCurve (L ω)) z - lam κ * (ρ + 2))
  point : ∀ᵐ ω ∂P, ∀ p : Pocket, p.ofChord (codeCurve (L ω)) → N4_5J.PointMean κ w p (M (codeCurve (L ω)))
  lawL : HasLawOn P (fun ω => codeCurve (L ω)) (chordal κ w)
  pair : ∀ᵐ ω ∂P, Pair (codeCurve (L ω)) (L ω) (R ω)
  trace : ∀ᵐ ω ∂P, IsLoewnerTrace (fun t => W t.toNNReal ω) (fun t => R ω t.toNNReal)
  Rm : ∀ t, Measurable fun ω => R ω t
  adapt : ∀ ω ω' (t : ℝ≥0), (∀ s ≤ t, regDrv W ζ ω s = regDrv W ζ ω' s) → ∀ s ≤ t, R ω s = R ω' s

namespace Arms

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ ρ : ℝ} {w : Word} {h : Ω → HField}
  {u : ℂ → ℝ} {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {Bm : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {L R : Ω → ℝ≥0 → ℂ} {M : Curve → ℂ → ℝ}

/-- The σ-algebra of the left line. -/
abbrev lineSigma (L : Ω → ℝ≥0 → ℂ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => codeCurve (L ω)) inferInstance

/-- The properties of a typical sample, with the left curve `c`. -/
structure Typical (c : Curve) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (L R : Ω → ℝ≥0 → ℂ) (ω : Ω) : Prop where
  code : codeCurve (L ω) = c
  pair : Pair c (L ω) (R ω)
  trace : IsLoewnerTrace (fun t => W t.toNNReal ω) (fun t => R ω t.toNNReal)
  cont : Continuous fun t => W t ω
  zero : W 0 ω = 0
  reg : regDrv W ζ ω = fun t => W t ω
  marksL : ∀ i s, VL i s ω = -MartChar.RealFlow.rightImg (fun t => -W t.toNNReal ω) (-xL i) s
  marksR : ∀ j s, VR j s ω = MartChar.RealFlow.rightImg (fun t => W t.toNNReal ω) (xR j) s

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
theorem ae_typical (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) :
    ∀ᵐ ω ∂P, Typical (codeCurve (L ω)) xL xR W VL VR ζ L R ω := by
  filter_upwards [A.coup.1.2.2.2.2, A.life, A.pair, A.trace] with ω hp hζ h1 h2
  have huniv : {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} = univ := by
    ext s; simp only [hζ, ENNReal.coe_lt_top, mem_ofPred_eq, mem_univ]
  have hc : Continuous fun t => W t ω := by
    have := hp.2.2.2.1; rw [huniv] at this; exact continuousOn_univ.1 this
  exact ⟨rfl, h1, h2, hc, hp.1, regDrv_eq hc hζ,
    fun i s => WangWu.vL_eq_neg_rightImg hp hc (by rw [hζ]; exact ENNReal.coe_lt_top) i,
    fun j s => WangWu.vR_eq_rightImg hp hc (by rw [hζ]; exact ENNReal.coe_lt_top) j⟩

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
theorem regDrv_adapted (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) (s : ℝ≥0) :
    Measurable[drivingFiltration P A.drv s] fun ω => regDrv W ζ ω s := by
  refine measurable_regDrv_driving A.drv ?_ s
  filter_upwards [A.ae_typical, A.life] with ω h1 h2
  rw [h1.reg]; funext t
  simp only [killedPath, h2, ENNReal.coe_lt_top, ite_true]

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
theorem lineSigma_le (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) : lineSigma L ≤ coordSigma L :=
  (measurable_codeCurve A.Lc (measurable_coordSigma A.Lc)).comap_le

/-- The σ-algebra at time `s`. -/
abbrev past (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) (s : ℝ≥0) : MeasurableSpace Ω :=
  unionSigma (coordSigma L) P (centredField h u) A.drv (traceH L) s

/-- **The almost sure facts under the conditional law given the left line.** -/
theorem facts (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) (hκ : 0 < κ) :
    ∀ᵐ ω₀ ∂P, (∀ p : Pocket, p.ofChord (codeCurve (L ω₀)) → N4_5J.PointMean κ w p (M (codeCurve (L ω₀)))) ∧
      (∀ᵐ ω ∂(condExpKernel P (lineSigma L) ω₀), Typical (codeCurve (L ω₀)) xL xR W VL VR ζ L R ω) ∧
      ∀ n j : ℕ, A.past (dyT n j) ≤ mΩ ∧
        (∀ᵐ ω ∂(condExpKernel P (lineSigma L) ω₀),
          CharAt κ ρL ρR W VL VR h (dyT n j) ω (fwdHull (fun t => W t.toNNReal ω) (dyT n j)) (traceH L ω)
            (fun z => M (codeCurve (L ω₀)) z - lam κ * (ρ + 2)) (condExpKernel P (A.past (dyT n j)) ω)) ∧
        ∀ C, MeasurableSet[MeasurableSpace.comap (obs (regDrv W ζ) (dyT n j)) inferInstance] C → ∀ f : Ω → ℂ,
          Measurable f → (∀ ω, ‖f ω‖ ≤ 1) → ∫ x in C, f x ∂(condExpKernel P (lineSigma L) ω₀) =
            ∫ x in C, (∫ y, f y ∂(condExpKernel P (A.past (dyT n j)) x)) ∂(condExpKernel P (lineSigma L) ω₀) := by
  have hL₁ := A.lineSigma_le
  have hL₂ : coordSigma L ≤ mΩ := A.marked.le
  have hm := hL₁.trans hL₂
  have hcode : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂(condExpKernel P (lineSigma L) ω₀), codeCurve (L ω) = codeCurve (L ω₀) := by
    let _ := upgradeStandardBorel Curve
    exact Aux122Disint.ae_ae_condExpKernel_eq hm (comap_measurable _)
  have hside := fun s => ae_char_of_sideLimits A.coup hκ A.mean A.drv A.life A.det A.marked A.given s
  have hreg := ae_regHull_eq A.coup A.life
  have hchar : ∀ s : ℝ≥0, ∀ᵐ ω ∂P, CharAt κ ρL ρR W VL VR h s ω (fwdHull (fun t => W t.toNNReal ω) s) (traceH L ω)
      (fun z => M (codeCurve (L ω)) z - lam κ * (ρ + 2)) (condExpKernel P (A.past s) ω) := fun s => by
    filter_upwards [(hside s).2, hreg] with ω h1 h2
    have h3 := h1
    rw [h2 s] at h3
    exact h3
  have hY : ∀ s, Measurable[A.past s] (obs (regDrv W ζ) s) := fun s => measurable_obs fun r hr =>
    ((A.regDrv_adapted r).mono ((drivingFiltration P A.drv).mono hr) le_rfl).mono
      (le_sup_left.trans le_sup_right) le_rfl
  have h1 : ∀ᵐ ω₀ ∂P, ∀ n j : ℕ, ∀ᵐ ω ∂(condExpKernel P (lineSigma L) ω₀),
      CharAt κ ρL ρR W VL VR h (dyT n j) ω (fwdHull (fun t => W t.toNNReal ω) (dyT n j)) (traceH L ω)
      (fun z => M (codeCurve (L ω)) z - lam κ * (ρ + 2)) (condExpKernel P (A.past (dyT n j)) ω) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => Aux122Disint.ae_ae_condExpKernel hm (hchar _)
  have h2 : ∀ᵐ ω₀ ∂P, ∀ n j : ℕ, _ := ae_all_iff.2 fun n => ae_all_iff.2 fun j =>
    ae_forall_setIntegral_kernel (P := P) (m := lineSigma L) (m' := A.past (dyT n j))
      (hL₁.trans (le_sup_right.trans le_sup_right)) (hside _).1 (hY _)
  filter_upwards [A.point, hcode, Aux122Disint.ae_ae_condExpKernel hm A.ae_typical, h1, h2] with ω₀ h3 h4 h5 h6 h7
  refine ⟨h3, ?_, fun n j => ⟨(hside _).1, ?_, h7 n j⟩⟩
  · filter_upwards [h4, h5] with ω h8 h9; rwa [h8] at h9
  · filter_upwards [h4, h6 n j] with ω h8 h9; rwa [h8] at h9

end Arms

end IGBlueprint.Lib.ExtYu
