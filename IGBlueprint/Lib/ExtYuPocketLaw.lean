import IGBlueprint.Lib.ExtYuArms
import IGBlueprint.Lib.ExtYuReadM
import IGBlueprint.Lib.ExtYuLineInt

/-!
# The law of the right line in one pocket of the left line
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Sec7
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C
open InteractingSLE.Sec7.PocketStopWallsFin
open InteractingSLE.Restart.DomainMarkov

theorem measurable_inPocket {p : Pocket} {c : Curve} (hp : p.ofChord c) (κ : ℝ) : Measurable (p.inPocket κ) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := N4_5J.pocket_facts hp
  exact N4_1.measurable_pullAdd (V := hWin) h1 h3 h2
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H h1 h3 hz) (continuousOn_const.mul h5)

namespace Arms

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ ρ : ℝ} {w : Word} {h : Ω → HField}
  {u : ℂ → ℝ} {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {Bm : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {L R : Ω → ℝ≥0 → ℂ} {M : Curve → ℂ → ℝ}

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
/-- The formula at one time, for one sample. -/
theorem line_formula (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) (hw : w.legal)
    (ht : (YuWays.tildeWord w ρ).legal) (hxL : ∀ i, xL i ≤ 0) (hxR : ∀ j, 0 ≤ xR j) {c : Curve} {G : Set Ω}
    (hG : ∀ ω ∈ G, Typical c xL xR W VL VR ζ L R ω) {p : Pocket} (Rd : Reading c p G L R)
    (hpt : N4_5J.PointMean κ w p (M c)) {n : ℕ} {yR pR : Fin (n + 1) → ℝ} (hyR : ∀ j, 0 ≤ yR j)
    (hheights : ∀ κ x, 0 < x → x ∉ p.changes (YuWays.tildeWord w ρ) →
        forceBoundaryData κ (fun _ : Fin 1 => ρ) pR (fun _ => 0) yR x = (YuWays.tildeWord w ρ).heights κ (p.atReal x))
    {s : ℝ≥0} {μ : Measure Ω} {ω : Ω} (hω : ω ∈ G)
    (h1 : CharAt κ ρL ρR W VL VR h s ω (fwdHull (fun t => W t.toNNReal ω) s) (traceH L ω)
      (fun z => M c z - lam κ * (ρ + 2)) μ) {ψ : HTest} (h2 : clkG G p R s ω ≠ ⊤)
    (h3 : Disjoint (tsupport ψ) (fillH (pathG G p R ω '' Icc 0 (clkG G p R s ω).toReal))) :
    ∫ y, Complex.exp (Complex.I * (p.inPocket κ (h y) ψ : ℂ)) ∂μ =
      cfAt κ (fun t ω => segDriver (pathG G p R ω) t)
        (bheProc κ (fun _ : Fin 1 => ρ) pR (fun t ω => segDriver (pathG G p R ω) t)
        (geomLW (fun t ω => segDriver (pathG G p R ω) t) fun _ _ => 0)
        (geomRW (fun t ω => segDriver (pathG G p R ω) t) fun _ => yR)) ψ 1
        (fun ω => (clockE (pathG G p R ω) (clkG G p R s ω)).toNNReal) ω := by
  have T := hG ω hω
  rw [Reading.clk_eq hω] at h2 h3
  rw [Reading.path_eq hω] at h3
  have hsl : (s : ℝ≥0∞) < tL G p R ω := by
    by_contra h4; exact h2 ((Rd.thread hω).clk_top (not_lt.1 h4))
  have h6 : pathG G p R ω = threadPath (pull p (R ω)) (tE G p R ω) (tL G p R ω) := Reading.path_eq hω
  have h7 : clkG G p R s ω = clk (pull p (R ω)) (tE G p R ω) (tL G p R ω) s := Reading.clk_eq hω _
  exact pocket_formula (h := h) (μ := μ) (W := W) (VL := VL) (VR := VR)
    (ω := ω) (aL := fun i => -xL i) (aR := xR) T.pair Rd.hp Rd.hs (Rd.times hω) T.cont T.zero T.trace hsl hw.1 ht.1
    hpt h1 (fun i => T.marksL i _) (fun i => neg_nonneg.2 (hxL i)) (fun j => T.marksR j _) hxR hyR hheights h3
    (fun t => by rw [h6]) (by rw [h6, h7])

/-- The hypothesis of `law_of_line`. -/
theorem line_hyp (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) (hw : w.legal)
    (ht : (YuWays.tildeWord w ρ).legal) (hxL : ∀ i, xL i ≤ 0) (hxR : ∀ j, 0 ≤ xR j) {c : Curve} {G : Set Ω}
    (hG : ∀ ω ∈ G, Typical c xL xR W VL VR ζ L R ω) {p : Pocket} (Rd : Reading c p G L R)
    (hpt : N4_5J.PointMean κ w p (M c)) {n : ℕ} {yR pR : Fin (n + 1) → ℝ} (hyR : ∀ j, 0 ≤ yR j)
    (hheights : ∀ κ x, 0 < x → x ∉ p.changes (YuWays.tildeWord w ρ) →
        forceBoundaryData κ (fun _ : Fin 1 => ρ) pR (fun _ => 0) yR x = (YuWays.tildeWord w ρ).heights κ (p.atReal x))
    {Q : Measure Ω} (hae : ∀ᵐ ω ∂Q, ω ∈ G) {s : ℝ≥0} (hle : A.past s ≤ mΩ)
    (hchar : ∀ᵐ ω ∂Q, CharAt κ ρL ρR W VL VR h s ω (fwdHull (fun t => W t.toNNReal ω) s) (traceH L ω)
      (fun z => M c z - lam κ * (ρ + 2)) (condExpKernel P (A.past s) ω))
    (htower : ∀ C, MeasurableSet[MeasurableSpace.comap (obs (regDrv W ζ) s) inferInstance] C → ∀ f : Ω → ℂ,
      Measurable f → (∀ ω, ‖f ω‖ ≤ 1) → ∫ x in C, f x ∂Q = ∫ x in C, (∫ y, f y ∂(condExpKernel P (A.past s) x)) ∂Q)
    (ψ : HTest) : ∃ Φ : Ω → ℂ, AEStronglyMeasurable Φ Q ∧
      (∀ C, MeasurableSet[MeasurableSpace.comap (obs (regDrv W ζ) s) inferInstance] C →
        ∫ ω in C, Complex.exp (Complex.I * (p.inPocket κ (h ω) ψ : ℂ)) ∂Q = ∫ ω in C, Φ ω ∂Q) ∧
      ∀ᵐ ω ∂Q, clkG G p R s ω ≠ ⊤ →
        Disjoint (tsupport ψ) (fillH (pathG G p R ω '' Icc 0 (clkG G p R s ω).toReal)) →
        Φ ω = cfAt κ (fun t ω => segDriver (pathG G p R ω) t)
          (bheProc κ (fun _ : Fin 1 => ρ) pR (fun t ω => segDriver (pathG G p R ω) t)
          (geomLW (fun t ω => segDriver (pathG G p R ω) t) fun _ _ => 0)
          (geomRW (fun t ω => segDriver (pathG G p R ω) t) fun _ => yR)) ψ 1
          (fun ω => (clockE (pathG G p R ω) (clkG G p R s ω)).toNNReal) ω := by
  have hXm : Measurable fun ω => p.inPocket κ (h ω) ψ :=
    (LQGMetric.measurable_distOn_apply ψ).comp ((measurable_inPocket Rd.hp κ).comp A.coup.2.1)
  have hfm : Measurable fun ω => Complex.exp (Complex.I * (p.inPocket κ (h ω) ψ : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp hXm))
  refine ⟨fun ω => ∫ y, Complex.exp (Complex.I * (p.inPocket κ (h y) ψ : ℂ)) ∂(condExpKernel P (A.past s) ω),
    ((hfm.stronglyMeasurable.integral_condExpKernel).mono hle).aestronglyMeasurable,
    fun C hC => htower C hC _ hfm fun ω => (Complex.norm_exp_I_mul_ofReal _).le, ?_⟩
  filter_upwards [hae, hchar] with ω hω h1 h2 h3
  exact A.line_formula hw ht hxL hxR hG Rd hpt hyR hheights hω h1 h2 h3

/-- **The law in one pocket**, conditioned on an event decided before the entrance. -/
theorem pocket_law (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) (hκ : 0 < κ) (hw : w.legal)
    (ht : (YuWays.tildeWord w ρ).legal) (hρ : -2 < ρ) (hxL : ∀ i, xL i ≤ 0) (hxR : ∀ j, 0 ≤ xR j) :
    ∀ᵐ ω₀ ∂P, ∃ G : Set Ω, MeasurableSet G ∧ condExpKernel P (lineSigma L) ω₀ Gᶜ = 0 ∧
      (∀ ω ∈ G, Typical (codeCurve (L ω₀)) xL xR W VL VR ζ L R ω) ∧
      ∀ p : Pocket, p.ofChord (codeCurve (L ω₀)) → p.side = .right →
        ∃ v : Word, v.legal ∧ p.readsWord (YuWays.tildeWord w ρ) v ρ ∧
          ∀ D, MeasurableSet D → (∀ ω ∈ G, ∀ ω' ∈ G, ∀ t : ℝ≥0, tE G p R ω < t → (∀ s ≤ t, R ω s = R ω' s) →
              ω ∈ D → ω' ∈ D) → condExpKernel P (lineSigma L) ω₀ D ≠ 0 →
            (∀ᵐ ω ∂((condExpKernel P (lineSigma L) ω₀)[|D]), capLife (pathG G p R ω) = ⊤) ∧
            AEMeasurable (fun ω => FlowLineLaw.drvPath (segDriver (pathG G p R ω)) ⊤)
              ((condExpKernel P (lineSigma L) ω₀)[|D]) ∧
            chordal κ v = ((condExpKernel P (lineSigma L) ω₀)[|D]).map fun ω =>
              FlowLineLaw.drvPath (segDriver (pathG G p R ω)) ⊤ := by
  filter_upwards [A.facts hκ] with ω₀ hfacts
  obtain ⟨hpt, htyp, hlines⟩ := hfacts
  set c := codeCurve (L ω₀) with hc
  set Q := condExpKernel P (lineSigma L) ω₀ with hQ
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 htyp)
  have hG : ∀ ω ∈ Nᶜ, Typical c xL xR W VL VR ζ L R ω := fun ω hω => by
    by_contra h1; exact hω (hN h1)
  refine ⟨Nᶜ, hNm.compl, by rw [compl_compl]; exact hN0, hG, fun p hp hs => ?_⟩
  have Rd : Reading c p Nᶜ L R := ⟨hp, hs, hNm.compl, fun ω hω => (hG ω hω).pair, A.Rm⟩
  obtain ⟨n, yR, pR, hy0, hym, hpR, hleg, hreads, hheights⟩ := exists_arrays hp hs ht hρ
  refine ⟨_, hleg, hreads, fun D hD hdep hD0 => ?_⟩
  have hyR : ∀ j, 0 ≤ yR j := fun j => by have := hym (Fin.zero_le j); rwa [hy0] at this
  have hDc : ∀ ω, Continuous (regDrv W ζ ω) := continuous_regDrv W ζ
  have hYm : ∀ t, Measurable (obs (regDrv W ζ) t) := fun t =>
    measurable_obs fun s _ => measurable_regDrv_apply A.drv s
  have hRR : ∀ t : ℝ≥0, ∀ ω ω' : Ω, obs (regDrv W ζ) t ω = obs (regDrv W ζ) t ω' → ∀ s ≤ t, R ω s = R ω' s :=
    fun t ω ω' h1 => A.adapt ω ω' t (obs_eq hDc h1)
  have hXm : ∀ ψ : HTest, Measurable fun ω => p.inPocket κ (h ω) ψ := fun ψ =>
    (LQGMetric.measurable_distOn_apply ψ).comp ((measurable_inPocket hp κ).comp A.coup.2.1)
  have hae : ∀ᵐ ω ∂Q, ω ∈ Nᶜ := by rw [ae_iff]; simpa using hN0
  have hline := fun (ψ : HTest) (n' j : ℕ) => A.line_hyp hw ht hxL hxR hG Rd (hpt p hp) hyR hheights hae
    (hlines n' j).1 (hlines n' j).2.1 (hlines n' j).2.2 ψ
  have hγ : ∀ ω, IsDrivenCurve (pathG Nᶜ p R ω) := fun ω => isDrivenCurve_of_isSegCurve (Rd.isSegCurve ω)
  have hint := integrable_of_line (P := Q) hγ (fun ω => (Rd.clock ω).2.2.1) hXm fun ψ => by
    obtain ⟨Φ, -, h1, h2⟩ := hline ψ 0 0
    have h0 : dyT 0 0 = 0 := by simp [dyT]
    rw [h0] at h1 h2
    refine ⟨Φ, ?_, h2⟩
    have := h1 univ MeasurableSet.univ
    simpa only [Measure.restrict_univ] using this
  exact law_of_line (P := Q) (nL := 0) (nR := n) hYm (obs_factor hDc) hκ (ρL := fun _ => ρ) (ρR := pR)
    (fun m => by
      have : (Finset.univ.filter fun i : Fin (0 + 1) => i ≤ m) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; have := i.2; have := m.2; omega
      rw [this, Finset.sum_singleton]; exact hρ) hpR (xL := fun _ => 0) (xR := yR) rfl hy0
    (fun _ _ _ => le_rfl) hym hγ (fun ω M => Rd.unbounded ω M) (fun u _ => Rd.measurable_path u)
    (U := fun t ω => clkG Nᶜ p R t ω) (fun t => Rd.measurable_clkG t) Rd.clock hNm.compl
    (by rw [compl_compl]; exact hN0) (fun t ω hω ω' hω' h1 => Rd.agree hω hω' (hRR t ω ω' h1)) hXm hint hline hD
    (fun t ω hω ω' hω' h1 h2 h3 => hdep ω hω ω' hω' t (by
      by_contra h4
      rw [Reading.clk_eq hω, clk_zero (not_lt.1 h4)] at h2
      exact lt_irrefl _ h2) (hRR t ω ω' h1) h3) hD0

end Arms

end IGBlueprint.Lib.ExtYu
