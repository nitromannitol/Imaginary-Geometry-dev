import MoT.POIAF
import MoT.POIAI

/-!
# Poisson random measures (text §3, "We recall the Poisson conventions")

The word is `MoT.Lev.IsPoisson N M P`. `nexp x = e^{-x}` on `[0,∞]` and `nlog` its inverse are in `POIADef`.

**Difference from `Pf.S02_B1a.exists_poisson` (LevOpen).** There the probability space is in `Type` while the space `S` of the points is in any
universe. This is false for large `S` (e.g. the fair product measure on `{0,1}^κ` with `κ` larger than every cardinal of `Type`: given one
point, its coordinates are independent fair bits, so they are pairwise different functions on `Ω'`; there are not enough of them).

**Measurability.** `IsPoisson` speaks of the counts only. Statements about the law of `N` as a random element of `Measure S` need
`AEMeasurable N P`; this is automatic for countably generated `S` (`aemeasurable`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

universe u
namespace MoT.POIA

variable {Ω S T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] {N : Ω → Measure S} {M : Measure S}
  {P : Measure Ω}

/-! ## Existence -/

/-- **Existence.** A Poisson random measure with a given σ-finite intensity exists. -/
theorem exists_poisson {S : Type u} [MeasurableSpace S] (M : Measure S) [SigmaFinite M] :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P : Measure Ω') (N : Ω' → Measure S), IsProbabilityMeasure P ∧ Measurable N ∧
      IsPoisson N M P :=
  exists_aux M

/-- **Existence** on a probability space in `Type`, for a standard Borel space of points in any universe. -/
theorem exists_poisson_type [StandardBorelSpace S] (M : Measure S) [SigmaFinite M] :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (N : Ω' → Measure S), IsProbabilityMeasure P ∧ Measurable N ∧
      IsPoisson N M P :=
  exists_type M

/-- The identity under `poissonLaw M` is Poisson of intensity `M`. -/
theorem isPoisson_poissonLaw (M : Measure S) [SigmaFinite M] : IsPoisson (fun n : Measure S => n) M (poissonLaw M) := by
  classical
  have hex : ∃ L : Measure (Measure S), IsPoisson (fun n : Measure S => n) M L := by
    obtain ⟨Ω', m, P, N, _, hN, h⟩ := exists_aux M
    exact ⟨P.map N, of_identDistrib h ⟨hN.aemeasurable, aemeasurable_id', by simp⟩⟩
  rw [poissonLaw, dite_eq_left hex]
  exact hex.choose_spec

/-! ## First properties -/

/-- `IsPoisson` forces the underlying measure to be a probability. -/
theorem isProbabilityMeasure (h : IsPoisson N M P) : IsProbabilityMeasure P :=
  prob h

/-- For countably generated `S` a Poisson random measure is a.e. measurable as a map into the space of measures. -/
theorem aemeasurable [MeasurableSpace.CountablyGenerated S] [SigmaFinite M] (h : IsPoisson N M P) : AEMeasurable N P :=
  aem h

/-- `N(f)` is a.e. measurable for `f ≥ 0`. -/
theorem aemeasurable_lintegral [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun ω => ∫⁻ x, f x ∂N ω) P :=
  aemeasurable_int h hf

/-- The count on a set of finite intensity is almost surely a natural number. -/
theorem ae_natCast (h : IsPoisson N M P) {A : Set S} (hA : MeasurableSet A) (hM : M A ≠ ⊤) : ∀ᵐ ω ∂P, ∃ k : ℕ, N ω A = k :=
  natCast_aux h hA hM

/-- **Void probability** `P(N(A) = 0) = e^{-M(A)}`, also for `M(A) = ∞`. -/
theorem void [SigmaFinite M] (h : IsPoisson N M P) {A : Set S} (hA : MeasurableSet A) : P {ω | N ω A = 0} = nexp (M A) :=
  void_aux h hA

/-- **Campbell's formula** (first moment) `E N(f) = M(f)`. -/
theorem lintegral_lintegral [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂M :=
  campbell h hf

/-! ## The Laplace functional -/

/-- **Laplace functional** `E e^{-N(f)} = exp(-M(1-e^{-f}))` for measurable `f : S → [0,∞]`. -/
theorem laplace [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P = nexp (∫⁻ x, (1 - nexp (f x)) ∂M) :=
  lap h hf

/-- **The Laplace functional characterizes `IsPoisson`** (any intensity `M`). -/
theorem isPoisson_of_laplace (hN : ∀ A, MeasurableSet A → M A ≠ ⊤ → AEMeasurable (fun ω => N ω A) P)
    (h : ∀ f : S → ℝ≥0∞, Measurable f → ∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P = nexp (∫⁻ x, (1 - nexp (f x)) ∂M)) : IsPoisson N M P :=
  of_lap hN h

/-- If `M(1-e^{-f}) < ∞` and `f < ∞`, then `N(f) < ∞` almost surely. -/
theorem ae_lintegral_lt_top [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f) (hf' : ∀ x, f x ≠ ⊤)
    (hM : ∫⁻ x, (1 - nexp (f x)) ∂M ≠ ⊤) : ∀ᵐ ω ∂P, ∫⁻ x, f x ∂N ω < ⊤ :=
  finite_aux h hf hf' hM

/-- The Laplace functional in real numbers: `E exp(-∫ f dN) = exp(-∫ (1-e^{-f}) dM)` for measurable `f ≥ 0` with `1-e^{-f}` integrable. -/
theorem laplace_real [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hM : Integrable (fun x => 1 - Real.exp (-f x)) M) :
    ∫ ω, Real.exp (-∫ x, f x ∂N ω) ∂P = Real.exp (-∫ x, (1 - Real.exp (-f x)) ∂M) :=
  lap_real h hf hf0 hM

/-! ## Uniqueness of the law -/

/-- **Uniqueness of the law**, on two probability spaces. -/
theorem identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {N' : Ω' → Measure S} [SigmaFinite M] (h : IsPoisson N M P)
    (h' : IsPoisson N' M P') (hN : AEMeasurable N P) (hN' : AEMeasurable N' P') : IdentDistrib N N' P P' :=
  uniq h h' hN hN'

/-- The law of a Poisson random measure is `poissonLaw M`. -/
theorem hasLaw_poissonLaw [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) : HasLaw N (poissonLaw M) P := by
  have h1 := uniq h (isPoisson_poissonLaw M) hN aemeasurable_id'
  exact ⟨hN, by simpa using h1.map_eq⟩

/-- `IsPoisson` depends on the law of `N` only. -/
theorem isPoisson_of_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {N' : Ω' → Measure S} (h : IsPoisson N M P)
    (hi : IdentDistrib N N' P P') : IsPoisson N' M P' :=
  of_identDistrib h hi

/-! ## Restriction, images, superposition -/

/-- **Restriction** of a Poisson random measure to a set. -/
theorem isPoisson_restrict (h : IsPoisson N M P) {A : Set S} (hA : MeasurableSet A) :
    IsPoisson (fun ω => (N ω).restrict A) (M.restrict A) P :=
  restr h hA

/-- **Restrictions to disjoint sets are independent**, as random measures. -/
theorem iIndepFun_restrict [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {ι : Type*} {A : ι → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun (fun i ω => (N ω).restrict (A i)) P :=
  indep_restr h hN hA hd

/-- Restrictions to two disjoint sets are independent. -/
theorem indepFun_restrict [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    IndepFun (fun ω => (N ω).restrict A) (fun ω => (N ω).restrict B) P := by
  have h1 := indep_restr h hN (A := fun b : Bool => cond b A B) (fun b => by cases b <;> assumption) (by
    intro a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · exact hd.symm
    · exact hd
    · exact absurd rfl hab)
  exact h1.indepFun (i := true) (j := false) (by simp)

/-- **Images**: the image of a Poisson random measure under a measurable map (no condition on the image intensity). -/
theorem isPoisson_map (h : IsPoisson N M P) {φ : S → T} (hφ : Measurable φ) : IsPoisson (fun ω => (N ω).map φ) (M.map φ) P :=
  image h hφ

/-- **Superposition** of two independent Poisson random measures. -/
theorem isPoisson_add {N' : Ω → Measure S} {M' : Measure S} [SigmaFinite M] [SigmaFinite M'] (h : IsPoisson N M P)
    (h' : IsPoisson N' M' P) (hN : AEMeasurable N P) (hN' : AEMeasurable N' P) (hi : IndepFun N N' P) :
    IsPoisson (fun ω => N ω + N' ω) (M + M') P :=
  add h h' hN hN' hi

/-- **Countable superposition**; the sum of the intensities need not be σ-finite. -/
theorem isPoisson_sum {ι : Type*} [Countable ι] {N : ι → Ω → Measure S} {M : ι → Measure S} [∀ i, SigmaFinite (M i)]
    (h : ∀ i, IsPoisson (N i) (M i) P) (hN : ∀ i, AEMeasurable (N i) P) (hi : iIndepFun N P) :
    IsPoisson (fun ω => Measure.sum fun i => N i ω) (Measure.sum M) P :=
  sum h hN hi

/-! ## Marks -/

/-- **Marks, from the points to the marked points.** The points are `x i ω` for `i` with `ω ∈ E i`; they are known to `𝓢` and form a Poisson
random measure of intensity `M`. Given `𝓢` the marks `y i` of the existing points are independent with laws `K (x i)`. Then the marked
points are Poisson with intensity `M(dx) K(x,dy)`. -/
theorem isPoisson_marked {Ω : Type*} {𝓢 mΩ : MeasurableSpace Ω} {P : Measure Ω} (h𝓢 : 𝓢 ≤ mΩ) {ι : Type*} [Countable ι] [SigmaFinite M]
    {K : Kernel S T} [IsMarkovKernel K] {E : ι → Set Ω} (hE : ∀ i, MeasurableSet[𝓢] (E i)) {x : ι → Ω → S} (hx : ∀ i, Measurable[𝓢] (x i)) {y : ι → Ω → T}
    (hy : ∀ i, Measurable (y i))
    (h : IsPoisson (fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω)) ω) M P)
    (hc : ∀ (F : Finset ι) (A : ι → Set T), (∀ i, MeasurableSet (A i)) → ∀ G, MeasurableSet[𝓢] G → (∀ i ∈ F, G ⊆ E i) →
      P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, K (x i ω) (A i) ∂P) :
    IsPoisson (fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω, y i ω)) ω) (M ⊗ₘ K) P :=
  marked_aux h𝓢 hE hx hy h hc

/-- **Marks, conditional Laplace functional.** `N` is Poisson with intensity `M(dx) K(x,dy)`. Given the projection `n = N ∘ π⁻¹`,
`E(e^{-N(f)} | n) = ∏_{x ∈ n} ∫ e^{-f(x,y)} K(x,dy)`: the marks are independent with laws `K(x,·)`. -/
theorem laplace_marks [SigmaFinite M] {K : Kernel S T} [IsMarkovKernel K] {N : Ω → Measure (S × T)} (h : IsPoisson N (M ⊗ₘ K) P)
    (hN : AEMeasurable N P) {G : Measure S → ℝ≥0∞} (hG : Measurable G) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, G ((N ω).map Prod.fst) * nexp (∫⁻ z, f z ∂N ω) ∂P =
      ∫⁻ ω, G ((N ω).map Prod.fst) * nexp (∫⁻ x, nlog (∫⁻ y, nexp (f (x, y)) ∂K x) ∂(N ω).map Prod.fst) ∂P :=
  lap_marks h hN hG hf

/-- **Marks at chosen points.** `N` is Poisson with intensity `M(dx) K(x,dy)`, `n` its projection. For finitely many different simple points
`v i (n)` of `n`, chosen by `n` only, the marks there are, given `n`, independent with the laws `K (v i n)`. (The event says that no
mark at `v i n` is outside `A i`.) -/
theorem marks_apply [MeasurableSpace.CountablyGenerated S] [MeasurableSpace.SeparatesPoints S] [SigmaFinite M] {K : Kernel S T}
    [IsMarkovKernel K] {N : Ω → Measure (S × T)} (h : IsPoisson N (M ⊗ₘ K) P) (hN : AEMeasurable N P) {k : ℕ}
    {v : Fin k → Measure S → S} (hv : ∀ i, Measurable (v i))
    (hv1 : ∀ᵐ ω ∂P, ∀ i, (N ω).map Prod.fst {v i ((N ω).map Prod.fst)} = 1)
    (hvi : ∀ᵐ ω ∂P, Function.Injective fun i => v i ((N ω).map Prod.fst)) {G : Set (Measure S)} (hG : MeasurableSet G)
    {A : Fin k → Set T} (hA : ∀ i, MeasurableSet (A i)) :
    P {ω | (N ω).map Prod.fst ∈ G ∧ ∀ i, N ω ({v i ((N ω).map Prod.fst)} ×ˢ (A i)ᶜ) = 0} =
      ∫⁻ ω in {ω | (N ω).map Prod.fst ∈ G}, ∏ i, K (v i ((N ω).map Prod.fst)) (A i) ∂P :=
  marks_aux h hN hv hv1 hvi hG hA

/-- **Marks in the sense of `Lev.CondIndepMarks`.** If the marked labels `(v, m v)`, `v ∈ J`, are Poisson with intensity `μ(dv) K(v,dx)`,
then given the random set of labels (as a point measure) the marks are independent with laws `K v`. -/
theorem condIndepMarks {μ : Measure ℝ≥0} [SigmaFinite μ] {K : Kernel ℝ≥0 S} [IsMarkovKernel K] {J : Ω → Set ℝ≥0} {m : ℝ≥0 → Ω → S}
    (h : IsPoisson (fun ω => markMeasure (J ω) fun v => m v ω) (μ ⊗ₘ K) P)
    (hN : AEMeasurable (fun ω => markMeasure (J ω) fun v => m v ω) P) :
    CondIndepMarks P (MeasurableSpace.comap (fun ω => (markMeasure (J ω) fun v => m v ω).map Prod.fst) inferInstance) J m
      fun v _ => K v :=
  condMarks_aux h hN

/-! ## Tilt -/

/-- **Tilt.** If `M(1-e^{-f}) < ∞`, then under the probability `e^{-N(f)} / E e^{-N(f)} dP` the random measure `N` is Poisson with intensity
`e^{-f} M`. -/
theorem isPoisson_tilt [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f)
    (hM : ∫⁻ x, (1 - nexp (f x)) ∂M ≠ ⊤) :
    IsPoisson N (M.withDensity fun x => nexp (f x))
      ((∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P)⁻¹ • P.withDensity fun ω => nexp (∫⁻ x, f x ∂N ω)) :=
  tilt h hf hM

/-! ## Mecke's formula -/

/-- **Mecke's formula**, with the point added: `E ∫ F(x,N) N(dx) = ∫ E F(x, N + δ_x) M(dx)`. -/
theorem mecke [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {F : S → Measure S → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, ∫⁻ x, F x (N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, F x (N ω + Measure.dirac x) ∂P ∂M :=
  mecke_add h hN hF

/-- **Mecke's formula**, with the point removed (as in the text): `E ∫ H(x, N - δ_x) N(dx) = ∫ E H(x,N) M(dx)`. -/
theorem mecke_sub [MeasurableSpace.CountablyGenerated S] [MeasurableSpace.SeparatesPoints S] [SigmaFinite M] (h : IsPoisson N M P)
    {H : S → Measure S → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ ω, ∫⁻ x, H x (N ω - Measure.dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, H x (N ω) ∂P ∂M :=
  mecke_rem h hH

end MoT.POIA
