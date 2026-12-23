import IGBlueprint.Lib.N79_1FgrBmp
import IGBlueprint.Lib.N79_1FgrWgt
import IGBlueprint.Lib.N79_1FobTxt

/-!
# Node 79.1, `GrowStep`: a measurable version of the field

In `GrowStep` only `φ - regular (m x)` is measurable. `Good A P`: the union of the basic open sets which are contained in `A x` with positive
probability. Almost every `A x` is in it. The characters of `φ` make `φ · ψ` almost surely measurable for tests with support in a
basic good set, so `m · y` is almost surely measurable for `y` good, and `m`, set to zero outside the good set, gives a measurable field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Fgr

open IGBlueprint IGBlueprint.Lib.N21_1Pair
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest tsupport_bumpFun_subset)

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The points which are inside `A x`, with a basic neighbourhood, with positive probability. -/
def Good (P : Measure Ω) (A : Ω → Set ℂ) : Set ℂ :=
  ⋃₀ {U | U ∈ TopologicalSpace.countableBasis ℂ ∧ ¬ ∀ᵐ x ∂P, ¬ U ⊆ A x}

theorem good_open (P : Measure Ω) (A : Ω → Set ℂ) : IsOpen (Good P A) :=
  isOpen_sUnion fun U hU => TopologicalSpace.isOpen_of_mem_countableBasis hU.1

theorem sub_good {P : Measure Ω} {A : Ω → Set ℂ} (hA : ∀ᵐ x ∂P, IsOpen (A x)) : ∀ᵐ x ∂P, A x ⊆ Good P A := by
  have h1 : ∀ᵐ x ∂P, ∀ U ∈ {U | U ∈ TopologicalSpace.countableBasis ℂ ∧ ∀ᵐ x ∂P, ¬ U ⊆ A x}, ¬ U ⊆ A x :=
    (ae_ball_iff ((TopologicalSpace.countable_countableBasis ℂ).mono fun _ hU => hU.1)).2 fun U hU => hU.2
  filter_upwards [hA, h1] with x h2 h3 y hy
  obtain ⟨U, hU, hyU, hUA⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hy h2
  exact ⟨U, ⟨hU, fun h => h3 U ⟨hU, h⟩ hUA⟩, hyU⟩

theorem good_sub {P : Measure Ω} {A : Ω → Set ℂ} {S : Set ℂ} (hA : ∀ᵐ x ∂P, A x ⊆ S) : Good P A ⊆ S := by
  rintro y ⟨U, ⟨-, hU⟩, hy⟩
  by_contra h
  exact hU (hA.mono fun x hx hUA => h (hx (hUA hy)))

theorem good_ball {P : Measure Ω} {A : Ω → Set ℂ} {y : ℂ} (hy : y ∈ Good P A) :
    ∃ δ > 0, closedBall y δ ⊆ Good P A ∧ ¬ ∀ᵐ x ∂P, ¬ closedBall y δ ⊆ A x := by
  obtain ⟨U, hU, hyU⟩ := hy
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((TopologicalSpace.isOpen_of_mem_countableBasis hU.1).mem_nhds hyU)
  exact ⟨δ, hδ, h.trans fun z hz => ⟨U, hU, hz⟩, fun h2 => hU.2 (h2.mono fun x hx hUA => hx (h.trans hUA))⟩

omit mΩ in
/-- **The characters make the field measurable** on tests which are in `A x` with positive probability. -/
theorem field_meas {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → DiskField} {M : Ω → ℂ → ℝ} {A : Ω → Set ℂ}
    (h : ∀ ψ : DiskTest, ∀ᵐ x ∂P, tsupport ψ ⊆ A x →
      condExp G P (fun y => cis (φ y ψ)) x = charGaussian (against (M x) ψ) (greenCov (A x) ψ ψ))
    {ψ : DiskTest} (hψ : ¬ ∀ᵐ x ∂P, ¬ tsupport ψ ⊆ A x) : AEMeasurable (fun x => φ x ψ) P := by
  refine aemeas_of_cis fun t => ?_
  by_contra hn
  refine hψ ?_
  have h0 : condExp G P (fun y => cis (φ y (t • ψ))) = 0 := condExp_of_not_integrable fun hi => hn (hi.1.congr (ae_of_all _ fun x => by
    show cis (φ x (t • ψ)) = cis (t * φ x ψ)
    rw [map_smul, smul_eq_mul]))
  filter_upwards [h (t • ψ)] with x hx hs
  have h1 : tsupport ((t • ψ : DiskTest) : ℂ → ℝ) ⊆ A x := (tsupport_smul_subset_right (fun _ => t) ψ).trans hs
  have h2 := hx h1
  rw [h0] at h2
  exact Complex.exp_ne_zero _ h2.symm

/-- The mean, set to zero outside the good set and on a null set. -/
def cutMean (O : Set ℂ) (N : Set Ω) (m : Ω → ℂ → ℝ) (x : Ω) : ℂ → ℝ :=
  open Classical in O.indicator fun z => if x ∈ N then 0 else m x z

omit mΩ in
theorem cut_eq {O : Set ℂ} {N : Set Ω} {m : Ω → ℂ → ℝ} {x : Ω} (hx : x ∉ N) {z : ℂ} (hz : z ∈ O) : cutMean O N m x z = m x z := by
  simp [cutMean, hz, hx]

omit mΩ in
theorem cut_le {O : Set ℂ} {N : Set Ω} {m : Ω → ℂ → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hO : O ⊆ D)
    (h : ∀ x ∉ N, ∀ z ∈ D, |m x z| ≤ B) (x : Ω) (z : ℂ) : |cutMean O N m x z| ≤ B := by
  unfold cutMean
  by_cases hz : z ∈ O
  · rw [indicator_of_mem hz]
    split_ifs with hx
    · simpa
    · exact h x hx z (hO hz)
  · rw [indicator_of_notMem hz]; simpa

omit mΩ in
theorem cut_meas {O : Set ℂ} (hOo : IsOpen O) {N : Set Ω} {m : Ω → ℂ → ℝ} (hO : O ⊆ D) (h : ∀ x ∉ N, ContinuousOn (m x) D) (x : Ω) :
    Measurable (cutMean O N m x) := by
  unfold cutMean
  by_cases hx : x ∈ N
  · simp only [ite_eq_left hx]
    exact measurable_const.indicator hOo.measurableSet
  · simp only [ite_eq_right hx]
    classical
    rw [← piecewise_eq_indicator]
    exact ((h x hx).mono hO).measurable_piecewise continuousOn_const hOo.measurableSet

theorem cut_loc {O : Set ℂ} (hOo : IsOpen O) {N : Set Ω} {m : Ω → ℂ → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hO : O ⊆ D)
    (h : ∀ x ∉ N, ContinuousOn (m x) D ∧ ∀ z ∈ D, |m x z| ≤ B) (x : Ω) (S : Set ℂ) : LocallyIntegrableOn (cutMean O N m x) S := by
  have hm := cut_meas hOo hO (fun x hx => (h x hx).1) (m := m) x
  have hb := cut_le hB0 hO (fun x hx => (h x hx).2) (m := m) x
  refine LocallyIntegrable.locallyIntegrableOn (fun z => ⟨closedBall z 1, closedBall_mem_nhds z one_pos, ?_⟩) S
  exact Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne hm.aestronglyMeasurable (M := B) (ae_of_all _ hb)

/-- **The integrals of the cut mean are measurable** if the mean is, on a dense part of the good set. -/
theorem cut_int {O : Set ℂ} (hOo : IsOpen O) {N : Set Ω} {m : Ω → ℂ → ℝ} (hO : O ⊆ D)
    (h : ∀ x ∉ N, ContinuousOn (m x) D) {Z : Set O} (hZ : Dense Z)
    (hZm : ∀ y ∈ Z, Measurable fun x => open Classical in if x ∈ N then 0 else m x y) (ψ : ℂ → ℝ) (hψ : Measurable ψ) :
    Measurable fun x => ∫ z, cutMean O N m x z * ψ z := by
  classical
  let u : O → Ω → ℝ := fun y x => if x ∈ N then 0 else m x y
  have hc : ∀ x, Continuous fun y => u y x := fun x => by
    by_cases hx : x ∈ N
    · simp only [u, ite_eq_left hx]; exact continuous_const
    · simp only [u, ite_eq_right hx]; exact ((h x hx).mono hO).domRestrict
  have hm : ∀ y, Measurable (u y) := fun y => by
    obtain ⟨s, hs, hsy⟩ := mem_closure_iff_seq_limit.1 (hZ y)
    exact measurable_of_tendsto_metrizable (fun n => hZm (s n) (hs n))
      (tendsto_pi_nhds.2 fun x => ((hc x).tendsto y).comp hsy)
  have hj : Measurable (Function.uncurry u) := measurable_uncurry_of_continuous_of_measurable hc hm
  have e : (fun x => ∫ z, cutMean O N m x z * ψ z) = fun x => ∫ y : O, u y x * ψ y ∂(volume.comap Subtype.val) := by
    funext x
    rw [integral_subtype_comap hOo.measurableSet (fun z => (if x ∈ N then 0 else m x z) * ψ z), ← integral_indicator hOo.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ O <;> simp [cutMean, hz]
  rw [e]
  have : SFinite (volume.comap (Subtype.val : O → ℂ)) := by
    have : IsFiniteMeasure (volume.comap (Subtype.val : O → ℂ)) := ⟨by
      rw [(MeasurableEmbedding.subtype_coe hOo.measurableSet).comap_apply, image_univ, Subtype.range_coe]
      exact (measure_mono hO).trans_lt measure_ball_lt_top⟩
    infer_instance
  exact ((hj.comp measurable_swap).mul (hψ.comp (measurable_subtype_coe.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

end IGBlueprint.Lib.N79_1Fgr
