import IGBlueprint.Laws
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import InteractingSLE.Spec.Exist.Uniq

/-!
# Node 2.3: one jointly Borel graph from a Borel kernel (the last clause)

Let `law : Θ → Measure R` be a probability kernel on a set `D` of parameters, with a Borel
extension (`ProbKernelOn D law`), and let `F : Θ → R → Y`, `G : Θ → R → Z` be jointly Borel, with
`Y`, `Z` standard Borel. Then there is one jointly Borel `g : Θ × Y → Z` such that, for **each**
`p ∈ D` at which `G p` is almost surely a Borel function of `F p`, `g (p, F p x) = G p x` almost
surely (`exists_uniform_graph`).

Proof (IG.tex, last paragraph of the proof of Lemma 2.3, with Mathlib's conditional kernel in
place of the dyadic cell averages): the joint law `p ↦ law(F p, G p)` is a finite kernel on `Θ`;
its conditional kernel `K (p, y)` is jointly Borel (`Kernel.condKernel`, `Y` countably generated,
`Z` standard Borel). Where `G p = f (F p)` almost surely, `K (p, y)` is the Dirac mass at `f y` for
almost every `y`, and `ptOf` reads the point of such a law by one Borel map (a bounded Borel
injection `enc` of `Z` into `[0, ∞)` and a Borel left inverse).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_3Graph

open IGBlueprint

/-! ### Reading the point of a Dirac law on a standard Borel space -/

section Point

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]

theorem exists_enc : ∃ g : Z → ℝ≥0∞, Measurable g ∧ Function.Injective g := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real Z
  have hpos : ∀ z, 0 ≤ Real.arctan (e z) + 2 := fun z => by
    have h1 := Real.neg_pi_div_two_lt_arctan (e z)
    have h2 := Real.pi_le_four
    linarith
  refine ⟨fun z => ENNReal.ofReal (Real.arctan (e z) + 2), ?_, fun z z' hzz => ?_⟩
  · exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_arctan.measurable.comp he.measurable).add_const 2)
  · have h := (ENNReal.ofReal_eq_ofReal_iff (hpos z) (hpos z')).1 hzz
    exact he.injective (Real.arctan_strictMono.injective (by linarith))

variable (Z) in
/-- A Borel injection of `Z` into `[0, ∞]`. -/
def enc : Z → ℝ≥0∞ := exists_enc.choose

theorem measurable_enc : Measurable (enc Z) := exists_enc.choose_spec.1

theorem injective_enc : Function.Injective (enc Z) := exists_enc.choose_spec.2

theorem exists_dec [Nonempty Z] : ∃ L : ℝ≥0∞ → Z, Measurable L ∧ ∀ z, L (enc Z z) = z := by
  obtain ⟨L, hLm, hL⟩ := InteractingSLE.Exist.exists_measurable_leftInverse_of_injOn (measurable_enc (Z := Z))
    MeasurableSet.univ injective_enc.injOn
  exact ⟨L, hLm, fun z => hL z (mem_univ z)⟩

variable (Z) in
/-- A Borel left inverse of `enc`. -/
def dec [Nonempty Z] : ℝ≥0∞ → Z := exists_dec.choose

theorem measurable_dec [Nonempty Z] : Measurable (dec Z) := exists_dec.choose_spec.1

theorem dec_enc [Nonempty Z] (z : Z) : dec Z (enc Z z) = z := exists_dec.choose_spec.2 z

/-- The point read off a law. -/
def ptOf [Nonempty Z] (ν : Measure Z) : Z := dec Z (∫⁻ z, enc Z z ∂ν)

theorem measurable_ptOf_kernel [Nonempty Z] {α : Type*} [MeasurableSpace α] (K : Kernel α Z) :
    Measurable fun a => ptOf (K a) :=
  measurable_dec.comp measurable_enc.lintegral_kernel

/-- **`ptOf` returns the point of a probability law carried by one point.** -/
theorem ptOf_eq [Nonempty Z] {ν : Measure Z} [IsProbabilityMeasure ν] {a : Z}
    (h : ν {z | z ≠ a} = 0) : ptOf ν = a := by
  have hae : ∀ᵐ z ∂ν, enc Z z = enc Z a := by
    have : ∀ᵐ z ∂ν, z ∉ {z | z ≠ a} := measure_eq_zero_iff_ae_notMem.1 h
    filter_upwards [this] with z hz
    simp only [mem_setOf_eq, not_not] at hz
    rw [hz]
  rw [ptOf, lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one, dec_enc]

end Point

/-! ### The conditional kernel of a law carried by a graph -/

theorem ae_condKernel_graph {α Y Z : Type*} [MeasurableSpace α] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Kernel α (Y × Z)) [IsFiniteKernel μ] (a : α) (γ : Measure Y) {f : Y → Z}
    (hf : Measurable f) (hμ : μ a = γ.map fun y => (y, f y)) :
    ∀ᵐ y ∂γ, Kernel.condKernel μ (a, y) {z | z ≠ f y} = 0 := by
  have hfg : Measurable fun y : Y => (y, f y) := measurable_id.prodMk hf
  set S : Set (Y × Z) := {q | q.2 ≠ f q.1} with hSdef
  have hS : MeasurableSet S := by
    have e : S = ((fun q : Y × Z => (q.2, f q.1)) ⁻¹' diagonal Z)ᶜ := by
      ext q
      simp [hSdef]
    rw [e]
    exact (measurableSet_diagonal.preimage (measurable_snd.prodMk (hf.comp measurable_fst))).compl
  have h0 : μ a S = 0 := by
    rw [hμ, Measure.map_apply hfg hS]
    have : (fun y => (y, f y)) ⁻¹' S = ∅ := by
      ext y
      simp [hSdef]
    rw [this, measure_empty]
  have hfst : Kernel.fst μ a = γ := by
    rw [Kernel.fst_apply, hμ, Measure.map_map measurable_fst hfg]
    exact Measure.map_id
  have hdis : (Kernel.fst μ ⊗ₖ Kernel.condKernel μ) a S = μ a S := by
    rw [Kernel.disintegrate μ (Kernel.condKernel μ)]
  rw [Kernel.compProd_apply hS, hfst, h0] at hdis
  have hm := Kernel.measurable_kernel_prodMk_left' (η := Kernel.condKernel μ) hS a
  have hz := (lintegral_eq_zero_iff hm).1 hdis
  filter_upwards [hz] with y hy
  exact hy

/-! ### The uniform graph -/

/-- The kernel cut down to probability values (and `0` elsewhere). -/
def probPart {Θ R : Type*} [MeasurableSpace R] (L : Θ → Measure R) (p : Θ) : Measure R :=
  if L p univ = 1 then L p else 0

theorem measurable_probPart {Θ R : Type*} [MeasurableSpace Θ] [MeasurableSpace R]
    {L : Θ → Measure R} (hL : Measurable L) : Measurable (probPart L) :=
  Measurable.ite (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ |>.comp hL)
    measurable_const) hL measurable_const

theorem probPart_univ_le {Θ R : Type*} [MeasurableSpace R] (L : Θ → Measure R) (p : Θ) :
    probPart L p univ ≤ 1 := by
  unfold probPart
  split_ifs with h
  · exact h.le
  · simp

/-- **One jointly Borel graph** for every parameter of a Borel probability kernel at which the
target is almost surely a Borel function of the source. -/
theorem exists_uniform_graph {Θ R Y Z : Type} [MeasurableSpace Θ] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] {law : Θ → Measure R} {D : Set Θ} (hK : ProbKernelOn D law)
    {F : Θ → R → Y} {G : Θ → R → Z} (hF : Measurable (Function.uncurry F))
    (hG : Measurable (Function.uncurry G)) :
    ∃ g : Θ × Y → Z, Measurable g ∧ ∀ p ∈ D, Recovers (law p) (F p) (G p) →
      ∀ᵐ x ∂law p, g (p, F p x) = G p x := by
  obtain ⟨⟨L, hLm, hLeq⟩, hprob⟩ := hK
  set L' : Kernel Θ R := ⟨probPart L, measurable_probPart hLm⟩ with hL'
  haveI : IsFiniteKernel L' := ⟨⟨1, ENNReal.one_lt_top, fun p => probPart_univ_le L p⟩⟩
  have hFG : Measurable fun q : Θ × R => (F q.1 q.2, G q.1 q.2) := hF.prodMk hG
  set μ : Kernel Θ (Y × Z) :=
    Kernel.map (Kernel.deterministic id measurable_id ×ₖ L') (fun q : Θ × R => (F q.1 q.2, G q.1 q.2))
    with hμ
  haveI : IsFiniteKernel μ := by rw [hμ]; infer_instance
  have hμp : ∀ p, μ p = (probPart L p).map fun x => (F p x, G p x) := by
    intro p
    haveI : IsFiniteMeasure (probPart L p) :=
      ⟨lt_of_le_of_lt (probPart_univ_le L p) ENNReal.one_lt_top⟩
    rw [hμ, Kernel.map_apply _ hFG, Kernel.prod_apply, Kernel.deterministic_apply]
    show ((Measure.dirac p).prod (probPart L p)).map _ = _
    rw [Measure.dirac_prod, Measure.map_map hFG measurable_prodMk_left]
    rfl
  set K := Kernel.condKernel μ
  refine ⟨fun q => ptOf (K q), measurable_ptOf_kernel K, fun p hp hrec => ?_⟩
  obtain ⟨hFae, f, hfm, hfae⟩ := hrec
  haveI := hprob p hp
  have hLp : probPart L p = law p := by
    unfold probPart
    rw [hLeq hp, if_pos measure_univ]
  have hFp : Measurable (F p) := hF.comp measurable_prodMk_left
  have hGp : Measurable (G p) := hG.comp measurable_prodMk_left
  have hfg : Measurable fun y : Y => (y, f y) := measurable_id.prodMk hfm
  have hμa : μ p = ((law p).map (F p)).map fun y => (y, f y) := by
    rw [hμp, hLp, Measure.map_map hfg hFp]
    refine Measure.map_congr ?_
    filter_upwards [hfae] with x hx
    simp only [Function.comp_apply, hx]
  have hdirac := ae_condKernel_graph μ p ((law p).map (F p)) hfm hμa
  have hpt : ∀ᵐ x ∂law p, ptOf (K (p, F p x)) = f (F p x) := by
    filter_upwards [ae_of_ae_map hFp.aemeasurable hdirac] with x hx
    exact ptOf_eq hx
  filter_upwards [hpt, hfae] with x h1 h2
  rw [h1, h2]

/-- **One jointly Borel graph, through a code of the target.** The target space `Z` need not be
standard Borel: it is coded by a Borel map `c` into a standard Borel space and decoded, almost
surely for each parameter of `D`, by a jointly Borel map `d`. -/
theorem exists_uniform_graph_decode {Θ R Y Z C : Type} [MeasurableSpace Θ] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] [MeasurableSpace Z]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] {law : Θ → Measure R} {D : Set Θ}
    (hK : ProbKernelOn D law) {F : Θ → R → Y} {G : Θ → R → Z} (hF : Measurable (Function.uncurry F))
    {c : Z → C} (hc : Measurable c) (hcG : Measurable fun q : Θ × R => c (G q.1 q.2))
    {d : Θ × C → Z} (hd : Measurable d)
    (hdc : ∀ p ∈ D, ∀ᵐ x ∂law p, d (p, c (G p x)) = G p x) :
    ∃ g : Θ × Y → Z, Measurable g ∧ ∀ p ∈ D, Recovers (law p) (F p) (G p) →
      ∀ᵐ x ∂law p, g (p, F p x) = G p x := by
  obtain ⟨g, hgm, hg⟩ := exists_uniform_graph (G := fun p x => c (G p x)) hK hF hcG
  refine ⟨fun q => d (q.1, g q), hd.comp (measurable_fst.prodMk hgm), fun p hp hrec => ?_⟩
  obtain ⟨hFae, f, hfm, hfae⟩ := hrec
  have hrec' : Recovers (law p) (F p) (fun x => c (G p x)) := by
    refine ⟨hFae, c ∘ f, hc.comp hfm, ?_⟩
    filter_upwards [hfae] with x hx
    simp only [Function.comp_apply, hx]
  filter_upwards [hg p hp hrec', hdc p hp] with x h1 h2
  simp only [h1, h2]

/-- **One jointly Borel graph, through codes of the source and of the target**, for observations
that are only almost surely equal, for each parameter of `D`, to jointly Borel ones. The source space
`Y` is coded by a Borel map `cY` into a standard Borel space and decoded almost surely by `dY` (Borel
in the code for each parameter); the target space `Z` is coded by `c` and decoded almost surely by a
jointly Borel `d`. -/
theorem exists_uniform_graph_code {Θ R Y Z CY C : Type} [MeasurableSpace Θ] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace CY] [StandardBorelSpace CY]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] {law : Θ → Measure R} {D : Set Θ}
    (hK : ProbKernelOn D law) {F : Θ → R → Y} {G : Θ → R → Z}
    {cY : Y → CY} (hcY : Measurable cY) {Fc : Θ × R → CY} (hFc : Measurable Fc)
    (hFFc : ∀ p ∈ D, ∀ᵐ x ∂law p, Fc (p, x) = cY (F p x))
    {dY : Θ × CY → Y} (hdY : ∀ p, Measurable fun y => dY (p, y))
    (hdcY : ∀ p ∈ D, ∀ᵐ x ∂law p, dY (p, cY (F p x)) = F p x)
    {c : Z → C} (hc : Measurable c) {Gc : Θ × R → C} (hGc : Measurable Gc)
    (hGGc : ∀ p ∈ D, ∀ᵐ x ∂law p, Gc (p, x) = c (G p x))
    {d : Θ × C → Z} (hd : Measurable d)
    (hdc : ∀ p ∈ D, ∀ᵐ x ∂law p, d (p, c (G p x)) = G p x) :
    ∃ g : Θ × Y → Z, Measurable g ∧ ∀ p ∈ D, Recovers (law p) (F p) (G p) →
      ∀ᵐ x ∂law p, g (p, F p x) = G p x := by
  obtain ⟨g, hgm, hg⟩ := exists_uniform_graph (F := fun p x => Fc (p, x)) (G := fun p x => Gc (p, x))
    hK hFc hGc
  refine ⟨fun q => d (q.1, g (q.1, cY q.2)),
    hd.comp (measurable_fst.prodMk (hgm.comp (measurable_fst.prodMk (hcY.comp measurable_snd)))),
    fun p hp hrec => ?_⟩
  obtain ⟨-, f, hfm, hfae⟩ := hrec
  have hrec' : Recovers (law p) (fun x => Fc (p, x)) (fun x => Gc (p, x)) := by
    refine ⟨(hFc.comp measurable_prodMk_left).aemeasurable, fun y => c (f (dY (p, y))),
      hc.comp (hfm.comp (hdY p)), ?_⟩
    filter_upwards [hfae, hdcY p hp, hFFc p hp, hGGc p hp] with x h1 h2 h3 h4
    simp only [h3, h2, h1, h4]
  filter_upwards [hg p hp hrec', hFFc p hp, hGGc p hp, hdc p hp] with x h1 h2 h3 h4
  show d (p, g (p, cY (F p x))) = G p x
  rw [← h2, h1, h3, h4]

/-- **Push-forward of a Borel probability kernel** along a jointly Borel family of maps, with a
Borel change of parameters. -/
theorem probKernelOn_map {Θ Θ' R Y : Type} [MeasurableSpace Θ] [MeasurableSpace Θ']
    [MeasurableSpace R] [MeasurableSpace Y] {law : Θ → Measure R} {D : Set Θ}
    (hK : ProbKernelOn D law) {π : Θ' → Θ} (hπ : Measurable π) {D' : Set Θ'}
    (hD : ∀ p ∈ D', π p ∈ D) {F : Θ' → R → Y} (hF : Measurable (Function.uncurry F)) :
    ProbKernelOn D' fun p => (law (π p)).map (F p) := by
  obtain ⟨⟨L, hLm, hLeq⟩, hprob⟩ := hK
  set L' : Kernel Θ' R := ⟨fun p => probPart L (π p), (measurable_probPart hLm).comp hπ⟩ with hL'
  haveI : IsFiniteKernel L' := ⟨⟨1, ENNReal.one_lt_top, fun p => probPart_univ_le L (π p)⟩⟩
  set μ : Kernel Θ' Y :=
    Kernel.map (Kernel.deterministic id measurable_id ×ₖ L') (Function.uncurry F) with hμ
  have hμp : ∀ p, μ p = (probPart L (π p)).map (F p) := by
    intro p
    haveI : IsFiniteMeasure (probPart L (π p)) :=
      ⟨lt_of_le_of_lt (probPart_univ_le L (π p)) ENNReal.one_lt_top⟩
    rw [hμ, Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.deterministic_apply]
    show ((Measure.dirac p).prod (probPart L (π p))).map _ = _
    rw [Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
    rfl
  refine ⟨⟨fun p => μ p, μ.measurable, fun p hp => ?_⟩, fun p hp => ?_⟩
  · haveI := hprob _ (hD p hp)
    simp only [hμp, probPart, hLeq (hD p hp), measure_univ, if_pos]
  · haveI := hprob _ (hD p hp)
    exact (Measure.isProbabilityMeasure_map_iff (hF.comp measurable_prodMk_left).aemeasurable).2 inferInstance

/-- **Push-forward of a Borel probability kernel** along a family of maps that, for each parameter
of `D'`, agrees almost surely with a jointly Borel one. -/
theorem probKernelOn_map_ae {Θ Θ' R Y : Type} [MeasurableSpace Θ] [MeasurableSpace Θ']
    [MeasurableSpace R] [MeasurableSpace Y] {law : Θ → Measure R} {D : Set Θ}
    (hK : ProbKernelOn D law) {π : Θ' → Θ} (hπ : Measurable π) {D' : Set Θ'}
    (hD : ∀ p ∈ D', π p ∈ D) {F : Θ' → R → Y} {Φ : Θ' × R → Y} (hΦ : Measurable Φ)
    (hFΦ : ∀ p ∈ D', ∀ᵐ x ∂law (π p), Φ (p, x) = F p x) :
    ProbKernelOn D' fun p => (law (π p)).map (F p) := by
  obtain ⟨⟨L, hLm, hLeq⟩, hprob⟩ := probKernelOn_map (F := fun p x => Φ (p, x)) hK hπ hD hΦ
  refine ⟨⟨L, hLm, fun p hp => ?_⟩, fun p hp => ?_⟩
  · rw [hLeq hp]
    exact Measure.map_congr (hFΦ p hp)
  · show IsProbabilityMeasure ((law (π p)).map (F p))
    rw [← Measure.map_congr (hFΦ p hp)]
    exact hprob p hp

end IGBlueprint.Lib.N2_3Graph
