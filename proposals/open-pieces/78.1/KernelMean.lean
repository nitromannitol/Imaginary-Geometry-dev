import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N15_3G1Cut

/-!
# `hmean` of `whole_given` (node 78.1, sub-part E0): root

`hmean` (P48, the one open step) and its stopped form, cut into pieces. No estimate of `arg g'` is used.

The idea: with `ρ` the radial mollifier of radius `2^-n` at `z`, the conditional mean of `(h, ρ)` given the
curve has second moment at most `E (h, ρ)^2 ≤ C n`, and it equals `M z` if `z` is farther than `2^-n` from
the trace. The shell of points at distance about `2^-n` has area at most `C 2^{-n α}` (`thin_trace`). Cauchy and
Schwarz on each shell and the sum over `n` give integrability of `M` up to the trace; the same shells give the
identity for tests which meet the trace.

Pieces: `thin_trace`, `thin_through`, `off_mean`, `off_mean_stopped`, `mean_integrable`, `mean_identity`.
Proved here: `hmean_of_pieces` (the words of `hmean` in P48) and `hmean_stopped`.

`thin_trace` on paper. Fix a compact `K` in the half plane at height at least `δ`. An excursion of the curve
starts when it reaches height `δ/2` and ends when it returns to height `δ/4`, leaves a large ball, or some
`|W - V_j|` falls below `1/m`. Almost surely there are finitely many excursions and on each `W - V_j` stays
away from zero (a tip in the half plane is not on a force point), so `P(A_m) → 1` for the event of at most `m`
excursions with these bounds. On one excursion the law has a bounded density with respect to `SLE_k` started
from the same curve (Girsanov), and `Lib.ExtBeffara.one_point`, applied in the image of the complement, gives
`P(conformal radius at z falls by the factor ε | past) ≤ C ε^{1-k/8}` uniformly in the past. Between excursions
the curve stays at distance `δ/2` from `z`. By induction over the excursions
`P(A_m ∩ {dist(z, trace) ≤ ε}) ≤ C_m ε^{c_m}` for every `z` of `K`; Borel and Cantelli give the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The points of `K` within distance `ε` of the trace. -/
def nearTrace (K : Set ℂ) (c : Curve) (ε : ℝ) : Set ℂ :=
  {z ∈ K | ∃ y : ℂ, pt y ∈ c.trace ∧ dist z y ≤ ε}

/-- Almost surely the neighbourhoods of the trace have area at most a power of their width, on compact sets. -/
def ThinTrace (ν : Measure Curve) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points hWin → ∀ᵐ c ∂ν, ∃ α C : ℝ, 0 < α ∧
    ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace K c ε) ≤ ENNReal.ofReal (C * ε ^ α)

/-- `M c` is harmonic off the trace of `c` and represents the conditional mean of the field on the tests
which do not meet the trace. -/
def OffMean (μ : Measure (Curve × HField)) [IsFiniteMeasure μ] (M : Curve → ℂ → ℝ) : Prop :=
  Measurable (fun p : Curve × ℂ => M p.1 p.2) ∧
  (∀ᵐ c ∂μ.map Prod.fst, Harmonic (points hWin \ pt ⁻¹' c.trace) (M c)) ∧
  ∀ φ : Test hWin, ∀ᵐ c ∂μ.map Prod.fst, tsupport φ ⊆ points hWin \ pt ⁻¹' c.trace →
    ∫ u, u φ ∂μ.condKernel c = ∫ z, M c z * φ z

/-! ### The open pieces -/

/-- `SLE_k(ρ)` has thin traces (sketch in the header). -/
theorem thin_trace (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready) :
    ThinTrace ((paired k w).map Prod.fst) := by
  sorry

/-- Thin traces pass to the stopped curve. The inclusion of traces is below (`trace_through`); what is left is
that the property is measurable (the area is monotone in `ε`, so countably many `α`, `C`, `ε` suffice). -/
theorem thin_through (ν : Measure Curve) (S : Set Sph) (hS : IsClosed S)
    (htr : ∀ c : Curve, (c.through S).trace ⊆ c.trace) (hthin : ThinTrace ν) :
    ThinTrace (ν.map fun c => c.through S) := by
  sorry

/-- The conditional mean given the whole curve is harmonic off the trace: the limit of the stopped means of
`n2_2` (martingale convergence, as for `hchar` in P48); weakly harmonic limits are harmonic. -/
theorem off_mean (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    [IsFiniteMeasure (paired k w)] :
    ∃ M : Curve → ℂ → ℝ, OffMean (paired k w) M := by
  sorry

/-- The same for the curve stopped on reaching a closed set: the mean of `n2_2` at that stopping time. -/
theorem off_mean_stopped (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    (S : Set Sph) (hS : IsClosed S)
    [IsFiniteMeasure ((paired k w).map fun x => (x.1.through S, x.2))] :
    ∃ M : Curve → ℂ → ℝ, OffMean ((paired k w).map fun x => (x.1.through S, x.2)) M := by
  sorry

/-- (i) Integrability up to the trace. `μ` has the field marginal of the coupling, so
`∫ (∫ u φ ∂μ.condKernel c)^2 ≤ E (h, φ)^2`. -/
theorem mean_integrable (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (hthin : ThinTrace (μ.map Prod.fst)) (M : Curve → ℂ → ℝ) (hM : OffMean μ M) :
    ∀ᵐ c ∂μ.map Prod.fst, LocallyIntegrableOn (M c) (points hWin) := by
  sorry

/-- (ii) The identity for tests which meet the trace. -/
theorem mean_identity (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (hthin : ThinTrace (μ.map Prod.fst)) (M : Curve → ℂ → ℝ) (hM : OffMean μ M)
    (hint : ∀ᵐ c ∂μ.map Prod.fst, LocallyIntegrableOn (M c) (points hWin)) :
    ∀ φ : Test hWin, ∀ᵐ c ∂μ.map Prod.fst, ∫ u, u φ ∂μ.condKernel c = ∫ z, M c z * φ z := by
  sorry

/-! ### Assembly -/

theorem trace_through (S : Set Sph) (c : Curve) : (c.through S).trace ⊆ c.trace := by
  refine (Lib.N15_3G1Cut.trace_through_subset c S).trans (image_mono (Icc_subset_Icc_right ?_))
  exact (Lib.N15_3G1Cut.firstTime_mem c S).2

theorem measurable_pairing (M : Curve → ℂ → ℝ) (hM : Measurable fun p : Curve × ℂ => M p.1 p.2)
    (φ : Test hWin) : Measurable fun c => ∫ z, M c z * φ z := by
  have h : Measurable fun p : Curve × ℂ => M p.1 p.2 * φ p.2 :=
    hM.mul (φ.continuous.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `hmean` of P48, in its words. -/
theorem hmean_of_pieces (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    [IsProbabilityMeasure (paired k w)] :
    ∃ M : Curve → ℂ → ℝ, (∀ φ : Test hWin, Measurable fun c => ∫ z, M c z * φ z) ∧
      (∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
        Harmonic (points hWin \ pt ⁻¹' c.trace) (M c)) ∧
      ∀ φ : Test hWin, ∀ᵐ c ∂(paired k w).map Prod.fst,
        Lib.N4_5KernelMean.kernelMean k w φ c = ∫ z, M c z * φ z := by
  obtain ⟨M, hM⟩ := off_mean k hk hk4 w hw hr
  have hthin := thin_trace k hk hk4 w hw hr
  have hint := mean_integrable k hk hk4 w hw hr (paired k w) rfl hthin M hM
  refine ⟨M, fun φ => measurable_pairing M hM.1 φ, ?_,
    mean_identity k hk hk4 w hw hr (paired k w) rfl hthin M hM hint⟩
  filter_upwards [hint, hM.2.1] with c h1 h2 using ⟨h1, h2⟩

/-- The stopped form, for `stopped_given`. -/
theorem hmean_stopped (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    (S : Set Sph) (hS : IsClosed S) [IsProbabilityMeasure (paired k w)] :
    let μ := (paired k w).map fun x => (x.1.through S, x.2)
    ∃ (_ : IsProbabilityMeasure μ) (M : Curve → ℂ → ℝ),
      (∀ φ : Test hWin, Measurable fun c => ∫ z, M c z * φ z) ∧
      (∀ᵐ c ∂μ.map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
        Harmonic (points hWin \ pt ⁻¹' c.trace) (M c)) ∧
      ∀ φ : Test hWin, ∀ᵐ c ∂μ.map Prod.fst, ∫ u, u φ ∂μ.condKernel c = ∫ z, M c z * φ z := by
  intro μ
  have hm : Measurable fun c : Curve => c.through S := Lib.N37_3.measurable_through hS
  have hf : Measurable fun x : Curve × HField => (x.1.through S, x.2) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  have hP : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hsnd : μ.map Prod.snd = (paired k w).map Prod.snd := by
    rw [Measure.map_map measurable_snd hf]
    rfl
  have hfst : μ.map Prod.fst = ((paired k w).map Prod.fst).map fun c => c.through S := by
    rw [Measure.map_map measurable_fst hf, Measure.map_map hm measurable_fst]
    rfl
  have hthin : ThinTrace (μ.map Prod.fst) := by
    rw [hfst]
    exact thin_through _ S hS (trace_through S) (thin_trace k hk hk4 w hw hr)
  obtain ⟨M, hM⟩ := off_mean_stopped k hk hk4 w hw hr S hS
  have hint := mean_integrable k hk hk4 w hw hr μ hsnd hthin M hM
  refine ⟨hP, M, fun φ => measurable_pairing M hM.1 φ, ?_,
    mean_identity k hk hk4 w hw hr μ hsnd hthin M hM hint⟩
  filter_upwards [hint, hM.2.1] with c h1 h2 using ⟨h1, h2⟩

end IGBlueprint.E3



#print axioms IGBlueprint.E3.hmean_of_pieces
