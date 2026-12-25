import MoT.S13FE
import MoT.S13FG
import MoT.S13FD

/-!
# Piece 13-F: the fan (text §13.1, `paper/parts/17-splits.tex` 17 to 65, eq. (fan))

The rays of a fan are flow lines from `0` of one Dirichlet field with the heights `0`, `(T-2)λ` (`fanData γ T` of
`SrfFan`); `ray γ T x` is the one at the position `x ∈ (0,T)`. Words: `S13FDef`.

* (a) `fan_laws`: the law of each ray, and the order of the rays.
* (b), (d) `fan_given` without data: `FieldGiven`; (c) `fan_given` with independent data.
* (c), (d) `fan_curves`: the curves on one side given the data, the ray, and all curves on the other side.
* (c) `fan_chosen`: the same in charts which are chosen from the data and all revealed curves.
* `fanLaw_eq` (S13FE): `fanLaw γ w` is the law of the rays at the positions `w 0 + … + w j`.

Beyond the plan: the positions may be any countable family (13-K uses countably many rays), coinciding positions are
allowed, and (b) is a statement on the component field, so it can be used again inside each component.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13F

/-- **13-F (a).** The ray at the position `x` has the law `SLE_k(x-2; T-x-2)`. For `x < x'` the ray `x` is to the left of
the ray `x'`: the ray `x'` runs in the closed components on the right of the ray `x`, in their order, and conversely. -/
theorem fan_laws {γ T : ℝ} (hγ : γ ∈ Ioo 0 2) {ι : Type} [Countable ι] (x : ι → ℝ) (hx : ∀ i, x i ∈ Ioo 0 T) :
    (∀ i, HasLawOn (fanData γ T).law (ray γ T (x i)) (adjLaw (γ ^ 2) (x i - 2) (T - x i - 2))) ∧
    ∀ᵐ h ∂(fanData γ T).law, ∀ i j, x i < x j →
      Pasted (ray γ T (x i) h) (ray γ T (x j) h) .right ∧ Pasted (ray γ T (x j) h) (ray γ T (x i) h) .left := by
  have := prob_fan hγ T
  refine ⟨fun i => ray_law hγ (hx i), ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_⟩
  by_cases h : x i < x j
  · filter_upwards [ae_pasted hγ (hx i) hx .right j h, ae_pasted hγ (hx j) hx .left i h] with u h1 h2 _
    exact ⟨h1, h2⟩
  · exact .of_forall fun u h1 => absurd h1 h

/-- **13-F (b), (c), (d) for the field.** Let the data `X` be independent of the field `h` of the fan. Given `X` and the ray
at `y`, almost surely, in all components and all their charts at once: the field of a component on the left (right) is the
field of a fan of weight `y` (`T-y`), the pieces in it of the rays at the positions `x i < y` (`> y`) are the rays of that fan
at the positions `x i` (`x i - y`), the fields of all components are independent, and so are the rays on the left and those
on the right. With constant `X` this is (b) and (d). -/
theorem fan_given {γ T y : ℝ} (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) {ι : Type} [Countable ι] (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Ioo 0 T) {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → S} {h : Ω → HField} (hX : HasLawOn P (fun ω => (X ω, h ω)) ((P.map X).prod (fanData γ T).law)) :
    Conditional P (fun ω => (X ω, ray γ T y (h ω))) h fun z μ => FieldGiven γ T y x z.2 μ := by
  have := prob_fan hγ T
  refine ⟨_, given_field hγ hy hX, ?_⟩
  have h1 := base_given (x := x) hγ hy hx
  rw [← ray_pair_map hγ hy hX] at h1
  exact ae_of_ae_map measurable_snd.aemeasurable h1

/-- **13-F (b), (c), (d) for the curves.** There is one kernel `κ` such that for all data `X` independent of the field: given
`X`, the ray `c` at `y` *and all rays on the other side of it*, the rays on the side `s` have the law `κ c`; in each component
on that side, in every chart, this is the fan of the weight of that side, independently over the components. In particular
`x ↦` ray at `x` is a Markov chain in both directions, also given independent data. -/
theorem fan_curves {γ T y : ℝ} (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) {ι : Type} [Countable ι] (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Ioo 0 T) (s : Side) :
    ∃ κ : Curve → Measure ({i // Beyond s y (x i)} → Curve),
      (∀ᵐ c ∂adjLaw (γ ^ 2) (y - 2) (T - y - 2), CurvesGiven γ T y x s c (κ c)) ∧
      ∀ {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : Ω → S} {h : Ω → HField}, HasLawOn P (fun ω => (X ω, h ω)) ((P.map X).prod (fanData γ T).law) →
        Given P (fun ω => (X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω))) (fun ω => sideRays γ T y x s (h ω))
          fun z => κ z.2.1 := by
  have := prob_fan hγ T
  refine ⟨sideKernel γ T y x s, ?_, fun hX => given_curves hγ hy hx s hX⟩
  rw [← (ray_law hγ hy).2]
  filter_upwards [base_given (x := x) hγ hy hx] with c hc
  rw [sideKernel, Kernel.map_apply _ (measurable_sideRays hγ hx s)]
  exact curves_of_field hγ hx hc s

/-- **13-F (c), charts chosen afterwards** (text: "Choosing a subsequent normalization from quantum data makes only a
dilation fixing `0, ∞`, which preserves the conditional chordal law"). Let `Z` be the data `X`, the ray `y` and all rays on
the other side. For a countable family `q j Z` of different components on the side `s` with charts, all chosen from `Z`, the
pieces of the rays read in these charts are independent of `Z`, and are independent fans. Every pair (component,
chart from opening to closing) is allowed; dilations of the chart by quantities read from `Z` are a special case. -/
theorem fan_chosen {γ T y : ℝ} (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) {ι : Type} [Countable ι] (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Ioo 0 T) (s : Side) {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → S} {h : Ω → HField}
    (hX : HasLawOn P (fun ω => (X ω, h ω)) ((P.map X).prod (fanData γ T).law)) {J : Type} [Countable J]
    (q : J → S × Curve × ({i // Beyond s.opp y (x i)} → Curve) → Pocket)
    (hqm : ∀ j, Measurable (q j))
    (hq : ∀ᵐ z ∂P.map fun ω => (X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω)),
      (∀ j, (q j z).ofChord z.2.1 ∧ (q j z).side = s) ∧ Function.Injective fun j => (q j z).dom) :
    HasLawOn P (fun ω => ((X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω)),
        fun j i => (q j (X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω))).branch (sideRays γ T y x s (h ω) i)))
      ((P.map fun ω => (X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω))).prod
        (Measure.infinitePi fun _ : J => raysLaw γ (width s T y) fun i : {i // Beyond s y (x i)} => subPos s y (x i))) := by
  have := prob_fan hγ T
  have hν := prob_raysLaw hγ (width s T y) (fun i : {i // Beyond s y (x i)} => subPos s y (x i)) fun i => sub_mem (hx i) i.2
  have hG := given_curves hγ hy hx s hX
  have hc : ∀ᵐ z ∂P.map fun ω => (X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω)),
      FieldGiven γ T y x z.2.1 (base γ T y z.2.1) := by
    have h1 := base_given (x := x) hγ hy hx
    have hhm : AEMeasurable (fun ω => ray γ T y (h ω)) P :=
      (measurable_ray hγ hy).comp_aemeasurable (measurable_snd.comp_aemeasurable hX.1)
    have h2 : (P.map fun ω => (X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω))).map (fun z => z.2.1) =
        (fanData γ T).law.map (ray γ T y) := by
      have h3 : Measurable fun z : S × Curve × ({i // Beyond s.opp y (x i)} → Curve) => z.2.1 :=
        measurable_fst.comp measurable_snd
      have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hX.1
      have h4 : AEMeasurable (fun ω => (X ω, ray γ T y (h ω))) P := hXm.prodMk hhm
      rw [← ray_pair_map hγ hy hX, AEMeasurable.map_map_of_aemeasurable h3.aemeasurable hG.1,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h4]
      rfl
    rw [← h2] at h1
    exact ae_of_ae_map (measurable_fst.comp measurable_snd).aemeasurable h1
  have hU : AEMeasurable (fun ω => sideRays γ T y x s (h ω)) P :=
    (measurable_sideRays (y := y) hγ hx s).comp_aemeasurable (measurable_snd.comp_aemeasurable hX.1)
  have hZU : AEMeasurable (fun ω => ((X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω)),
      sideRays γ T y x s (h ω))) P := hG.1.prodMk hU
  have hz1 : Measurable fun z : S × Curve × ({i // Beyond s.opp y (x i)} → Curve) => z.2.1 :=
    measurable_fst.comp measurable_snd
  have hm : AEMeasurable (fun (w : (S × Curve × ({i // Beyond s.opp y (x i)} → Curve)) × ({i // Beyond s y (x i)} → Curve))
      j i => (q j w.1).branch (w.2 i))
      (P.map fun ω => ((X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω)), sideRays γ T y x s (h ω))) := by
    refine aemeasurable_pi_iff.2 fun j => aemeasurable_pi_iff.2 fun i => ?_
    obtain ⟨Φ, hΦ, hΦe⟩ := branch_reader (hqm j) hz1
    have hw : Measurable fun w : (S × Curve × ({i // Beyond s.opp y (x i)} → Curve)) ×
        ({i // Beyond s y (x i)} → Curve) => (w.1, w.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    refine (hΦ.comp hw).aemeasurable.congr ?_
    have a1 : ∀ᵐ w ∂P.map fun ω => ((X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω)), sideRays γ T y x s (h ω)),
        (∀ j, (q j w.1).ofChord w.1.2.1 ∧ (q j w.1).side = s) ∧ Function.Injective fun j => (q j w.1).dom := by
      have e : (P.map fun ω => ((X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω)), sideRays γ T y x s (h ω))).map
          Prod.fst = P.map fun ω => (X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω)) := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hZU]; rfl
      rw [← e] at hq
      exact ae_of_ae_map measurable_fst.aemeasurable hq
    have a2 : ∀ᵐ w ∂P.map fun ω => ((X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω)), sideRays γ T y x s (h ω)),
        (w.1.2.1, w.2 i) ∈ {z : Curve × Curve | (z.1.Simple ∧ halfChord z.1) ∧ IGBlueprint.Lib.N5_3.SideThin s z.1 ∧
          Pasted z.1 z.2 s} := by
      have hD : Measurable fun w : (S × Curve × ({i // Beyond s.opp y (x i)} → Curve)) ×
          ({i // Beyond s y (x i)} → Curve) => (w.1.2.1, w.2 i) :=
        (hz1.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
      refine (ae_map_iff hZU (hD (IGBlueprint.Lib.N5_3.measurable_ordinary_pasted s))).2 ?_
      have h5 := ae_ordinary hγ hy hx s i.1 i.2
      have h6 : P.map h = (fanData γ T).law := by
        have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hX.1
        have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
        have h7 := congrArg (Measure.map Prod.snd) hX.2
        rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hX.1, Measure.map_snd_prod, measure_univ,
          one_smul] at h7
        exact h7
      rw [← h6] at h5
      exact ae_of_ae_map (measurable_snd.comp_aemeasurable hX.1) h5
    filter_upwards [a1, a2] with w h5 h6
    exact hΦe w.1 (w.2 i) (h5.1 j).1 (h6.2.2.2.2.2.1 _ (h5.1 j).1 (h5.1 j).2)
  have hne : Nonempty ({i // Beyond s y (x i)} → Curve) := ⟨fun _ => default⟩
  refine hasLaw_of_given hG hm ?_
  filter_upwards [hq, hc] with z h1 h2
  rw [sideKernel, Kernel.map_apply _ (measurable_sideRays hγ hx s)]
  exact ((curves_of_field hγ hx h2 s).law_family (fun j => q j z) (fun j => (h1.1 j).1) (fun j => (h1.1 j).2) h1.2).2

end MoT.S13F
