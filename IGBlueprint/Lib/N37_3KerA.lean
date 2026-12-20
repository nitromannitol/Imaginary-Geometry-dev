import IGBlueprint.Lib.N37_3MushE

/-!
# Node 37.3: measure-theoretic steps of the kernel clause for general means

The kernel clause of `RootData.graph` for a general mean is obtained from the reference one by
a change of measure (the tilt of the printed proof) and an exhaustion by caps. This file holds
the steps that do not see the geometry.

* `recordStop_of_ac`: a record stop stays one under an absolutely continuous change of measure.
* `kernel_congr`: the kernel clause does not see null changes of the graph.
* `given_iUnion`: `Given` on an increasing sequence of events passes to their union.
* `map_pair_eq_compProdKr`, `given_of_map_pair`: `Given` is the disintegration of the joint law.
* `given_move`: a move of the observation depending on the conditioning variable moves the kernel.
* `active_add_regular`: the active field moves by the transported shift.
* `exists_density_shift`, `gffLaw_add_eq_withDensity`, `gffLaw_map_add`: the Cameron–Martin density
  of a cut-off shift on fields, and translation of field laws.
* `given_tilt`: **the tilt.** If the density factors as `g (Z, F) · R` where the conditional
  mean of `R` given `(Z, F)` depends on `Z` only, then `F` given `Z` has the tilted kernel
  `K x` with density `g x · / ∫ g x · dK x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Kr

open IGBlueprint

theorem known_of_ac {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P P' : Measure Ω}
    {A : Set Ω} (hP : P' ≪ P) (h : Known P m A) : Known P' m A := by
  obtain ⟨B, hB, hAB⟩ := h
  exact ⟨B, hB, hP.ae_le hAB⟩

section Gen

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-! ### Record stops and `Recovers` -/

/-- **A record stop stays one under an absolutely continuous change of measure.** -/
theorem recordStop_of_ac {H ι : Type} [MeasurableSpace H] [MeasurableSpace ι] [LE ι]
    {P P' : Measure Ω} {past : Ω → ι → H} {τ : Ω → ι} (hP : P' ≪ P)
    (h : RecordStop P past τ) : RecordStop P' past τ :=
  ⟨h.1.mono_ac hP, fun t => known_of_ac hP (h.2 t)⟩

theorem recovers_congr {Q : Measure Ω} {A A' : Ω → X} {B B' : Ω → Y} (hA : A =ᵐ[Q] A')
    (hB : B =ᵐ[Q] B') (h : Recovers Q A B) : Recovers Q A' B' := by
  obtain ⟨hAm, f, hf, hfe⟩ := h
  refine ⟨hAm.congr hA, f, hf, ?_⟩
  filter_upwards [hfe, hA, hB] with ω h1 h2 h3
  rw [← h2, ← h3, h1]

/-! ### `Given` as a disintegration -/

/-- The Markov kernel of a measurable family of probability measures. -/
def toKer {K : X → Measure Y} (hK : Measurable K) : Kernel X Y := ⟨K, hK⟩

theorem toKer_apply {K : X → Measure Y} (hK : Measurable K) (x : X) : toKer hK x = K x := rfl

instance {K : X → Measure Y} (hK : Measurable K) [hKp : ∀ x, IsProbabilityMeasure (K x)] :
    IsMarkovKernel (toKer hK) := ⟨hKp⟩

theorem setLIntegral_map_eq {Q : Measure Ω} {Z : Ω → X} (hZ : Measurable Z) {f : X → ℝ≥0∞}
    (hf : Measurable f) {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ x in A, f x ∂Q.map Z = ∫⁻ ω in Z ⁻¹' A, f (Z ω) ∂Q :=
  setLIntegral_map hA hf hZ

/-- **`Given` is the disintegration of the joint law.** -/
theorem map_pair_eq_compProdKr {Q : Measure Ω} [IsFiniteMeasure Q] {Z : Ω → X} {F : Ω → Y}
    {K : X → Measure Y} (hZ : Measurable Z) (hF : Measurable F) (hK : Measurable K)
    [∀ x, IsProbabilityMeasure (K x)] (h : Given Q Z F K) :
    Q.map (fun ω => (Z ω, F ω)) = (Q.map Z) ⊗ₘ toKer hK := by
  have hp : Measurable fun ω => (Z ω, F ω) := hZ.prodMk hF
  have hrect : ∀ A B, MeasurableSet A → MeasurableSet B →
      Q.map (fun ω => (Z ω, F ω)) (A ×ˢ B) = ((Q.map Z) ⊗ₘ toKer hK) (A ×ˢ B) := by
    intro A B hA hB
    rw [Measure.map_apply hp (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map_eq hZ (Kernel.measurable_coe _ hB) hA]
    exact h.2.2.2.2 A B hA hB
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A B hA hB
  · rw [← univ_prod_univ]
    exact hrect _ _ MeasurableSet.univ MeasurableSet.univ

/-- **A disintegration of the joint law gives `Given`.** -/
theorem given_of_map_pair {Q : Measure Ω} {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y}
    (hZ : Measurable Z) (hF : Measurable F) (hK : Measurable K) [∀ x, IsProbabilityMeasure (K x)]
    [SFinite (Q.map Z)] (h : Q.map (fun ω => (Z ω, F ω)) = (Q.map Z) ⊗ₘ toKer hK) :
    Given Q Z F K := by
  refine ⟨hZ.aemeasurable, hF.aemeasurable, hK.aemeasurable,
    Eventually.of_forall fun x => inferInstance, fun A B hA hB => ?_⟩
  have hp : Measurable fun ω => (Z ω, F ω) := hZ.prodMk hF
  have e := congrArg (fun μ : Measure (X × Y) => μ (A ×ˢ B)) h
  rw [Measure.map_apply hp (hA.prod hB), Measure.compProd_apply_prod hA hB,
    setLIntegral_map_eq hZ (Kernel.measurable_coe _ hB) hA] at e
  exact e

/-- Integrals of functions of `(Z, F)` through the disintegration. -/
theorem lintegral_pair {Q : Measure Ω} [IsFiniteMeasure Q] {Z : Ω → X} {F : Ω → Y}
    {K : X → Measure Y} (hZ : Measurable Z) (hF : Measurable F) (hK : Measurable K)
    [∀ x, IsProbabilityMeasure (K x)] (h : Given Q Z F K) {φ : X × Y → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ ω, φ (Z ω, F ω) ∂Q = ∫⁻ ω, ∫⁻ y, φ (Z ω, y) ∂K (Z ω) ∂Q := by
  have hp : Measurable fun ω => (Z ω, F ω) := hZ.prodMk hF
  have e1 : ∫⁻ ω, φ (Z ω, F ω) ∂Q = ∫⁻ p, φ p ∂(Q.map fun ω => (Z ω, F ω)) :=
    (lintegral_map hφ hp).symm
  rw [e1, map_pair_eq_compProdKr hZ hF hK h, Measure.lintegral_compProd hφ,
    lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := toKer hK) hφ) hZ]
  rfl

/-! ### Increasing unions -/

theorem setLIntegral_restrict_eq {P : Measure Ω} [SFinite P] {E s : Set Ω} (hs : MeasurableSet s)
    (f : Ω → ℝ≥0∞) : ∫⁻ ω in s, f ω ∂P.restrict E = (P.withDensity f).restrict E s := by
  rw [Measure.restrict_apply hs, withDensity_apply' _ _, Measure.restrict_restrict hs]

/-- **`Given` on increasing events passes to the union.** -/
theorem given_iUnion {P : Measure Ω} [SFinite P] {E : ℕ → Set Ω} (hE : Monotone E) {Z : Ω → X} {F : Ω → Y}
    {K : X → Measure Y} (hZ : Measurable Z) (hF : Measurable F) (hK : Measurable K)
    (hKp : ∀ x, IsProbabilityMeasure (K x)) (h : ∀ n, Given (P.restrict (E n)) Z F K) :
    Given (P.restrict (⋃ n, E n)) Z F K := by
  refine ⟨hZ.aemeasurable, hF.aemeasurable, hK.aemeasurable, Eventually.of_forall hKp,
    fun A B hA hB => ?_⟩
  have hd : Directed (· ⊆ ·) E := hE.directed_le
  have hs : MeasurableSet {ω | Z ω ∈ A ∧ F ω ∈ B} := (hZ hA).inter (hF hB)
  rw [Measure.restrict_iUnion_apply_eq_iSup hd hs, setLIntegral_restrict_eq (hZ hA),
    Measure.restrict_iUnion_apply_eq_iSup hd (hZ hA)]
  refine iSup_congr fun n => ?_
  rw [(h n).2.2.2.2 A B hA hB, setLIntegral_restrict_eq (hZ hA)]

/-! ### The tilt -/

theorem lintegral_mul_density {Q : Measure Ω} [IsFiniteMeasure Q] {Z : Ω → X} {F : Ω → Y}
    {K : X → Measure Y} (hZ : Measurable Z) (hF : Measurable F) (hK : Measurable K)
    [∀ x, IsProbabilityMeasure (K x)] (h : Given Q Z F K)
    {g : X → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    {R : Ω → ℝ≥0∞} {c : X → ℝ≥0∞} (hc : Measurable c)
    (hRc : ∀ φ : X × Y → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, φ (Z ω, F ω) * R ω ∂Q = ∫⁻ ω, φ (Z ω, F ω) * c (Z ω) ∂Q)
    {φ : X × Y → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, φ (Z ω, F ω) * (g (Z ω) (F ω) * R ω) ∂Q =
      ∫⁻ ω, (∫⁻ y, φ (Z ω, y) * g (Z ω) y ∂K (Z ω)) * c (Z ω) ∂Q := by
  have hψ : Measurable fun p : X × Y => φ p * g p.1 p.2 := hφ.mul hg
  have e1 : ∀ ω, φ (Z ω, F ω) * (g (Z ω) (F ω) * R ω) =
      (fun p : X × Y => φ p * g p.1 p.2) (Z ω, F ω) * R ω := fun ω => by
    simp only [mul_assoc]
  simp_rw [e1]
  rw [hRc _ hψ]
  have hχ : Measurable fun p : X × Y => φ p * g p.1 p.2 * c p.1 := hψ.mul (hc.comp measurable_fst)
  have e2 := lintegral_pair hZ hF hK h hχ
  simp only at e2
  rw [e2]
  refine lintegral_congr fun ω => ?_
  exact lintegral_mul_const _ (hψ.comp measurable_prodMk_left)

/-- **The tilt.** If the density factors as `g (Z, F) · R`, where the conditional mean of `R`
given `(Z, F)` is a function `c` of `Z`, then the conditional law of `F` given `Z` becomes the
normalized tilt of `K` by `g`. -/
theorem given_tilt {Q : Measure Ω} [IsFiniteMeasure Q] {Z : Ω → X} {F : Ω → Y}
    {K : X → Measure Y} (hZ : Measurable Z) (hF : Measurable F) (hK : Measurable K)
    [∀ x, IsProbabilityMeasure (K x)] (h : Given Q Z F K)
    {g : X → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hN0 : ∀ x, ∫⁻ y, g x y ∂K x ≠ 0) (hNt : ∀ x, ∫⁻ y, g x y ∂K x ≠ ∞)
    {R : Ω → ℝ≥0∞} (hR : Measurable R) {c : X → ℝ≥0∞} (hc : Measurable c)
    (hRc : ∀ φ : X × Y → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, φ (Z ω, F ω) * R ω ∂Q = ∫⁻ ω, φ (Z ω, F ω) * c (Z ω) ∂Q) :
    Given (Q.withDensity fun ω => g (Z ω) (F ω) * R ω) Z F
      (fun x => (K x).withDensity fun y => g x y / ∫⁻ y', g x y' ∂K x) := by
  set N : X → ℝ≥0∞ := fun x => ∫⁻ y, g x y ∂K x with hNdef
  have hN : Measurable N :=
    Measurable.lintegral_kernel_prod_right' (κ := toKer hK) (f := Function.uncurry g) hg
  have hf : Measurable (Function.uncurry fun x y => g x y / N x) :=
    hg.div (hN.comp measurable_fst)
  have hK' : Measurable fun x => (K x).withDensity fun y => g x y / N x := by
    have e : (fun x => (K x).withDensity fun y => g x y / N x) =
        fun x => Kernel.withDensity (toKer hK) (fun x y => g x y / N x) x := by
      funext x
      rw [Kernel.withDensity_apply _ hf]
      rfl
    rw [e]
    exact Kernel.measurable _
  have hB' : ∀ x B, MeasurableSet B →
      (K x).withDensity (fun y => g x y / N x) B * N x = ∫⁻ y in B, g x y ∂K x := by
    intro x B hB
    rw [withDensity_apply _ hB]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (hN0 x)), mul_assoc,
      ENNReal.inv_mul_cancel (hN0 x) (hNt x), mul_one]
  have hprob : ∀ x, IsProbabilityMeasure ((K x).withDensity fun y => g x y / N x) := by
    intro x
    constructor
    have h1 := hB' x univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h1
    exact (ENNReal.mul_eq_right (hN0 x) (hNt x)).1 h1
  refine ⟨hZ.aemeasurable, hF.aemeasurable, hK'.aemeasurable, Eventually.of_forall hprob,
    fun A B hA hB => ?_⟩
  have hD : Measurable fun ω => g (Z ω) (F ω) * R ω := (hg.comp (hZ.prodMk hF)).mul hR
  have hS : MeasurableSet {ω | Z ω ∈ A ∧ F ω ∈ B} := (hZ hA).inter (hF hB)
  have hAB : Measurable ((A ×ˢ B).indicator (1 : X × Y → ℝ≥0∞)) :=
    measurable_one.indicator (hA.prod hB)
  have hKB : Measurable fun x => (K x).withDensity (fun y => g x y / N x) B :=
    Measure.measurable_coe hB |>.comp hK'
  have hA2 : Measurable fun p : X × Y =>
      A.indicator (fun x => (K x).withDensity (fun y => g x y / N x) B) p.1 :=
    (hKB.indicator hA).comp measurable_fst
  -- the left side
  have eL : (Q.withDensity fun ω => g (Z ω) (F ω) * R ω) {ω | Z ω ∈ A ∧ F ω ∈ B} =
      ∫⁻ ω, (A ×ˢ B).indicator 1 (Z ω, F ω) * (g (Z ω) (F ω) * R ω) ∂Q := by
    rw [withDensity_apply _ hS, ← lintegral_indicator hS]
    refine lintegral_congr fun ω => ?_
    by_cases hω : Z ω ∈ A ∧ F ω ∈ B
    · rw [indicator_of_mem (show ω ∈ {ω | Z ω ∈ A ∧ F ω ∈ B} from hω),
        indicator_of_mem (show (Z ω, F ω) ∈ A ×ˢ B from hω), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (show ω ∉ {ω | Z ω ∈ A ∧ F ω ∈ B} from hω),
        indicator_of_notMem (show (Z ω, F ω) ∉ A ×ˢ B from hω), zero_mul]
  -- the right side
  have eR : ∫⁻ ω in Z ⁻¹' A, (K (Z ω)).withDensity (fun y => g (Z ω) y / N (Z ω)) B
        ∂(Q.withDensity fun ω => g (Z ω) (F ω) * R ω) =
      ∫⁻ ω, A.indicator (fun x => (K x).withDensity (fun y => g x y / N x) B) (Z ω) *
        (g (Z ω) (F ω) * R ω) ∂Q := by
    have e0 := setLIntegral_withDensity_eq_setLIntegral_mul Q hD (hKB.comp hZ) (hZ hA)
    simp only [Function.comp_def] at e0
    rw [e0, ← lintegral_indicator (hZ hA)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : Z ω ∈ A
    · rw [indicator_of_mem (show ω ∈ Z ⁻¹' A from hω), indicator_of_mem hω, Pi.mul_apply,
        mul_comm]
    · rw [indicator_of_notMem (show ω ∉ Z ⁻¹' A from hω), indicator_of_notMem hω, zero_mul]
  rw [eL, eR, lintegral_mul_density hZ hF hK h hg hc hRc hAB,
    lintegral_mul_density hZ hF hK h hg hc hRc hA2]
  refine lintegral_congr fun ω => ?_
  congr 1
  by_cases hx : Z ω ∈ A
  · simp only [indicator_of_mem hx]
    have hgx : Measurable (g (Z ω)) := hg.comp measurable_prodMk_left
    rw [lintegral_const_mul _ hgx, hB' _ B hB, ← lintegral_indicator hB]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ B
    · rw [indicator_of_mem (show (Z ω, y) ∈ A ×ˢ B from ⟨hx, hy⟩), indicator_of_mem hy,
        Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (show (Z ω, y) ∉ A ×ˢ B from fun h => hy h.2),
        indicator_of_notMem hy, zero_mul]
  · simp only [indicator_of_notMem hx, zero_mul, lintegral_zero]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y => ?_)
    simp only [indicator_of_notMem (show (Z ω, y) ∉ A ×ˢ B from fun h => hx h.1), zero_mul,
      Pi.zero_apply]

/-- **`Given` through a measurable map of the sample space.** -/
theorem given_compKr {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω} {T : Ω → Ω'}
    (hT : Measurable T) {Z : Ω' → X} {F : Ω' → Y} {K : X → Measure Y} (hZ : Measurable Z)
    (hF : Measurable F) (hK : Measurable K) (h : Given (Q.map T) Z F K) :
    Given Q (Z ∘ T) (F ∘ T) K := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  rw [Measure.map_map hZ hT] at h3 h4
  refine ⟨(hZ.comp hT).aemeasurable, (hF.comp hT).aemeasurable, h3, h4, fun A B hA hB => ?_⟩
  have e := h5 A B hA hB
  have hKm : Measurable fun ω' => K (Z ω') B := (Measure.measurable_coe hB).comp (hK.comp hZ)
  rw [Measure.map_apply hT (show MeasurableSet {ω | Z ω ∈ A ∧ F ω ∈ B} from
    (hZ hA).inter (hF hB)), setLIntegral_map (hZ hA) hKm hT] at e
  exact e

/-- **`Given` under a move of the observation depending on the conditioning variable.** -/
theorem given_move {Q : Measure Ω} [IsFiniteMeasure Q] {Z : Ω → X} {F : Ω → Y}
    {K : X → Measure Y} (hZ : Measurable Z) (hF : Measurable F) (hK : Measurable K)
    [hKp : ∀ x, IsProbabilityMeasure (K x)] (h : Given Q Z F K) {f : X → Y → Y}
    (hf : Measurable (Function.uncurry f)) :
    Given Q Z (fun ω => f (Z ω) (F ω)) (fun x => (K x).map (f x)) := by
  have hfx : ∀ x, Measurable (f x) := fun x => hf.comp measurable_prodMk_left
  have hKB : ∀ B, MeasurableSet B → Measurable fun x => (K x).map (f x) B := by
    intro B hB
    have e : (fun x => (K x).map (f x) B) =
        fun x => ∫⁻ y, B.indicator 1 (Function.uncurry f (x, y)) ∂toKer hK x := by
      funext x
      rw [Measure.map_apply (hfx x) hB, toKer_apply, ← lintegral_indicator_one ((hfx x) hB)]
      rfl
    rw [e]
    exact Measurable.lintegral_kernel_prod_right' ((measurable_one.indicator hB).comp hf)
  have hK' : Measurable fun x => (K x).map (f x) := Measure.measurable_of_measurable_coe _ hKB
  have hFm : Measurable fun ω => f (Z ω) (F ω) := hf.comp (hZ.prodMk hF)
  refine ⟨hZ.aemeasurable, hFm.aemeasurable, hK'.aemeasurable,
    Eventually.of_forall fun x => (Measure.isProbabilityMeasure_map_iff (hfx x).aemeasurable).2
      inferInstance,
    fun A B hA hB => ?_⟩
  set φ : X × Y → ℝ≥0∞ := fun p => A.indicator 1 p.1 * B.indicator 1 (f p.1 p.2) with hφ
  have hφm : Measurable φ :=
    ((measurable_one.indicator hA).comp measurable_fst).mul
      ((measurable_one.indicator hB).comp hf)
  have e1 : Q {ω | Z ω ∈ A ∧ f (Z ω) (F ω) ∈ B} = ∫⁻ ω, φ (Z ω, F ω) ∂Q := by
    rw [← lintegral_indicator_one (show MeasurableSet {ω | Z ω ∈ A ∧ f (Z ω) (F ω) ∈ B} from
      (hZ hA).inter (hFm hB))]
    refine lintegral_congr fun ω => ?_
    by_cases h1 : Z ω ∈ A <;> by_cases h2 : f (Z ω) (F ω) ∈ B <;>
      simp [hφ, indicator, h1, h2]
  rw [e1, lintegral_pair hZ hF hK h hφm, ← lintegral_indicator (hZ hA)]
  refine lintegral_congr fun ω => ?_
  by_cases h1 : Z ω ∈ A
  · rw [indicator_of_mem (show ω ∈ Z ⁻¹' A from h1), Measure.map_apply (hfx _) hB,
      ← lintegral_indicator_one ((hfx _) hB)]
    refine lintegral_congr fun y => ?_
    by_cases h2 : f (Z ω) y ∈ B
    · simp only [hφ, indicator, h1, h2, Set.mem_preimage, ↓reduceIte, Pi.one_apply, one_mul]
    · simp only [hφ, indicator, h1, h2, Set.mem_preimage, ↓reduceIte, Pi.one_apply,
        mul_zero]
  · rw [indicator_of_notMem (show ω ∉ Z ⁻¹' A from h1)]
    simp [hφ, indicator, h1]

end Gen

/-- **The kernel clause does not see null changes of the graph.** -/
theorem kernel_congr {d : RootData} {u : ℂ → ℝ} {G G' : HField → Stage}
    (he : G =ᵐ[gffLaw hWin u] G') (h : d.kernel u G') : d.kernel u G := by
  intro S hS
  have hm : (gffLaw hWin u).map G = (gffLaw hWin u).map G' := Measure.map_congr he
  obtain ⟨hrec, M, hM, hgiv⟩ := h S (hm ▸ hS)
  have hset : {h | (S (G h) : ℝ≥0∞) < (G h).life} =ᵐ[gffLaw hWin u]
      {h | (S (G' h) : ℝ≥0∞) < (G' h).life} := by
    filter_upwards [he] with h hh
    simp only [eq_iff_iff]
    show (S (G h) : ℝ≥0∞) < (G h).life ↔ (S (G' h) : ℝ≥0∞) < (G' h).life
    rw [hh]
  have hQ : (gffLaw hWin u).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life} =
      (gffLaw hWin u).restrict {h | (S (G' h) : ℝ≥0∞) < (G' h).life} :=
    Measure.restrict_congr_set hset
  have heQ : G =ᵐ[(gffLaw hWin u).restrict {h | (S (G' h) : ℝ≥0∞) < (G' h).life}] G' :=
    ae_restrict_of_ae he
  have hZ : (fun h => RootData.stopped (G h) (S (G h))) =ᵐ[(gffLaw hWin u).restrict
      {h | (S (G' h) : ℝ≥0∞) < (G' h).life}] fun h => RootData.stopped (G' h) (S (G' h)) := by
    filter_upwards [heQ] with h hh
    rw [hh]
  simp only at hrec hM hgiv ⊢
  rw [hQ]
  refine ⟨recovers_congr ?_ hZ.symm hrec, M, ?_, N37_3K0.given_congrK0 hZ ?_ hgiv⟩
  · filter_upwards [heQ] with h hh
    rw [hh]
  · rwa [Measure.map_congr hZ]
  · filter_upwards [heQ] with h hh
    rw [hh]

/-! ### The active field under a regular shift -/

open InteractingSLE (Chart) in
/-- **The active field moves by the transported shift.** -/
theorem active_add_regular (a : Stage) (hW : Continuous a.toDrive.realDriver)
    (hW0 : a.toDrive.realDriver 0 = 0) (q : ℝ) (h : HField) (s : NNReal) {g : ℂ → ℝ}
    (hg : LocallyIntegrableOn g (points hWin))
    (hg' : LocallyIntegrableOn (fun w => g ((N37_3.lchart a.toDrive.realDriver s).2.1 w))
      (points hWin)) :
    a.active q (h + regular hWin g) s =
      a.active q h s + regular hWin (fun w => g ((N37_3.lchart a.toDrive.realDriver s).2.1 w)) := by
  refine N25_2.fld_ext fun φ => ?_
  have e1 : (a.active q h s + regular hWin (fun w => g ((N37_3.lchart a.toDrive.realDriver s).2.1
      w))) φ = a.active q h s φ +
      regular hWin (fun w => g ((N37_3.lchart a.toDrive.realDriver s).2.1 w)) φ := rfl
  rw [e1, N37_3.active_apply a hW hW0, N37_3.active_apply a hW hW0]
  have e2 : (h + regular hWin g) (Chart.pushTest (N37_3.isConformal_lchart hW hW0 s.2) φ) =
      h (Chart.pushTest (N37_3.isConformal_lchart hW hW0 s.2) φ) +
        regular hWin g (Chart.pushTest (N37_3.isConformal_lchart hW hW0 s.2) φ) := rfl
  rw [e2, N25_2.regular_apply hg, N25_2.regular_apply hg',
    Chart.integral_mul_pushTest (N37_3.isConformal_lchart hW hW0 s.2) φ g]
  exact add_right_comm _ _ _

/-! ### The Cameron–Martin density on fields -/

section CMd

open LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin MarkovZB MarkovHarm
open scoped RealInnerProductSpace

/-- Laws of fields are determined by the laws of their pairings. -/
theorem measure_ext_ev {μ ν : Measure HField} (h : μ.map N25_2.ev = ν.map N25_2.ev) : μ = ν := by
  ext s hs
  rcases hs with ⟨B, hB, rfl⟩
  show μ (N25_2.ev ⁻¹' B) = ν (N25_2.ev ⁻¹' B)
  rw [← Measure.map_apply N25_2.measurable_ev hB, ← Measure.map_apply N25_2.measurable_ev hB, h]

/-- **The Cameron–Martin density of a cut-off shift**, for the zero-boundary field: the law of
`h + G` is the law of `h` under `exp(Y − c/2)`, where `Y` is the `L²` limit of the Gaussian
coordinates of the cut-offs `cutH G n`. -/
theorem exists_density_shift {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (hG0 : ∀ x : ℝ, G x = 0) :
    ∃ (Y : HField → ℝ) (c : ℝ), Measurable Y ∧
      (gffLaw hWin fun _ => 0).withDensity (fun T => ENNReal.ofReal (Real.exp (Y T - c / 2))) =
        (gffLaw hWin fun _ => 0).map (· + regular hWin G) := by
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  haveI : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm locallyIntegrableOn_zero
  have hh := N25_2.isZeroBoundaryGFF_gffLaw_zero N37_3.hWin_adm
  obtain ⟨v, hv⟩ := N37_3.exists_tendsto_gradFeat_cutH hG hGc hG0
  set f : ℕ → zsSub (hWin : Set ℂ) := fun n => ⟨N37_3.cutH G n, N37_3.mem_zeroSpace_cutH hG hGc n⟩
  set X : HTest → HField → ℝ := fun φ T => id T φ with hXdef
  have hX : IsZBGFFProcess hWin X ν := hh.process
  set σ : ℕ → HTest →₀ ℝ := fun n => MQ.cmSigma (f n) with hσ
  have hc : Tendsto (fun p : ℕ × ℕ => cov[CameronMartin.comb X (σ p.1),
      CameronMartin.comb X (σ p.2); ν]) atTop (𝓝 ⟪v, v⟫) := by
    have e : ∀ p : ℕ × ℕ, cov[CameronMartin.comb X (σ p.1), CameronMartin.comb X (σ p.2); ν] =
        ⟪gradFeat (hWin : Set ℂ) (f p.1).1, gradFeat (hWin : Set ℂ) (f p.2).1⟫ := by
      intro p
      rw [hσ, N37_3.comb_cmSigma, N37_3.comb_cmSigma, hX.covariance_eq,
        zeroGFFTestCov_eq_inner N37_3.hWin_adm, MQ.zbRiesz_cmTestOn_mq N37_3.hWin_adm,
        MQ.zbRiesz_cmTestOn_mq N37_3.hWin_adm]
    simp only [e]
    rw [← prod_atTop_atTop_eq]
    exact (hv.comp tendsto_fst).inner (hv.comp tendsto_snd)
  have hm : ∀ φ : HTest, Tendsto (fun n => covShift X ν (σ n) φ) atTop
      (𝓝 (∫ z, G z * φ z)) := by
    intro φ
    have e : ∀ n, covShift X ν (σ n) φ = ∫ z, (f n).1 z * φ z := fun n =>
      MQ.covShift_cmSigma N37_3.hWin_adm N37_3.hWin_nonempty hX (f n) φ
    simp only [e]
    exact N37_3.tendsto_integral_cutH hG.continuous φ
  obtain ⟨Y, hYm, -, -, hY⟩ :=
    GaussCM.exists_coordinate hX.gaussian hX.measurable hX.centered σ _ _ hc hm
  refine ⟨Y, ⟪v, v⟫, hYm, measure_ext_ev ?_⟩
  have hGl : LocallyIntegrableOn G (points hWin) :=
    hG.continuous.locallyIntegrable.locallyIntegrableOn _
  have hadd := N25_2.measurable_add_fld (regular hWin G)
  have L1 : (ν.map (· + regular hWin G)).map N25_2.ev =
      ν.map (fun ω j => X j ω + ∫ x, G x * j x) := by
    rw [Measure.map_map N25_2.measurable_ev hadd]
    congr 1
    funext ω j
    show (ω + regular hWin G) j = ω j + ∫ x, G x * j x
    rw [show (ω + regular hWin G) j = ω j + regular hWin G j from rfl, N25_2.regular_apply hGl]
  rw [L1, ← hY]
  rfl

/-- **Translating a field law by a regular field adds to the mean.** -/
theorem gffLaw_map_add {m g : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hg : LocallyIntegrableOn g (points hWin)) :
    (gffLaw hWin m).map (· + regular hWin g) = gffLaw hWin (m + g) := by
  have hreg : regular hWin (m + g) = regular hWin m + regular hWin g :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply (hm.add hg), ContinuousLinearMap.add_apply,
        N25_2.regular_apply hm, N25_2.regular_apply hg, ← integral_add]
      · congr 1; funext z; simp only [Pi.add_apply]; ring
      · exact N37_3.integrable_mul_test_of_loc hm φ
      · exact N37_3.integrable_mul_test_of_loc hg φ
  rw [N37_3.gffLaw_eq_map_add (hm.add hg), N37_3.gffLaw_eq_map_add hm, hreg,
    Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _)]
  congr 1
  funext T
  simp only [Function.comp_apply, add_assoc]

/-- **The Cameron–Martin density of a cut-off shift of the mean.** -/
theorem gffLaw_add_eq_withDensity {m G : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x : ℝ, G x = 0) :
    ∃ (Y : HField → ℝ) (c : ℝ), Measurable Y ∧
      gffLaw hWin (m + G) = (gffLaw hWin m).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin m) - c / 2))) := by
  obtain ⟨Y, c, hYm, hD⟩ := exists_density_shift hG hGc hG0
  refine ⟨Y, c, hYm, ?_⟩
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  have hGl : LocallyIntegrableOn G (points hWin) :=
    hG.continuous.locallyIntegrable.locallyIntegrableOn _
  have hreg : regular hWin (m + G) = regular hWin m + regular hWin G :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply (hm.add hGl), ContinuousLinearMap.add_apply,
        N25_2.regular_apply hm, N25_2.regular_apply hGl, ← integral_add]
      · congr 1; funext z; simp only [Pi.add_apply]; ring
      · exact N37_3.integrable_mul_test_of_loc hm φ
      · exact N37_3.integrable_mul_test_of_loc hGl φ
  rw [N37_3.gffLaw_eq_map_add (hm.add hGl), N37_3.gffLaw_eq_map_add hm, hreg]
  have haddm := N25_2.measurable_add_fld (regular hWin m)
  have haddG := N25_2.measurable_add_fld (regular hWin G)
  have hsub : Measurable fun T : HField => T - regular hWin m := by
    simp_rw [sub_eq_add_neg]; exact N25_2.measurable_add_fld _
  have hDm : Measurable fun T : HField =>
      ENNReal.ofReal (Real.exp (Y (T - regular hWin m) - c / 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hYm.comp hsub).sub_const _))
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_map hs hDm haddm, Measure.map_apply _ hs]
  · have e : ∀ T : HField, T + regular hWin m - regular hWin m = T := fun T => add_sub_cancel_right _ _
    simp only [e]
    rw [← withDensity_apply _ (haddm hs), hD, Measure.map_apply haddG (haddm hs),
      ← Set.preimage_comp]
    congr 1
    ext T
    simp only [Set.mem_preimage, Function.comp_apply, add_assoc]
    rw [add_comm (regular hWin m)]
  · exact N25_2.measurable_add_fld _

end CMd

end IGBlueprint.Lib.N37_3Kr
