import IGBlueprint.Lib.N4_1ConditionalLaunch
import LQGMetric.Field.RandomDistVersion

/-! Read the entire stopped local mean from countably many predictable
sums of the stopped capacity record. No choice of a pointwise harmonic
representative is required on the sealed trace. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {N : Nest} {A : Launch} {q : ℝ}

/-- The stopped launch mean is a measurable field of the directed curve
record whenever the original predictable sums are read from that record.
Convergence in probability of the actual martingale sums suffices. -/
theorem exists_launch_mean_reader {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}
    {p : Ω → ℝ≥0 → ℂ → ℝ} {D : Ω → Set ℂ} {M : Ω → HField}
    (hM : FieldMartAt P B τ p (A.word.mean q) D M)
    (push : Test N.middle.inside → HTest)
    (hlocal : ∀ T φ, A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ)
    {Z : Ω → Curve}
    (hread : ∀ j : CoordJ, ∀ n : ℕ, ∃ f : Curve → ℝ, Measurable f ∧
      predictableSum (fun ω t => against (p ω t) (push (comb N.middle.inside j))) B τ n =ᵐ[P] f ∘ Z) :
    ∃ M₀ : Curve → Fld N.middle.inside, Measurable M₀ ∧ A.localField N q ∘ M =ᵐ[P] M₀ ∘ Z := by
  classical
  have hcoord (j : CoordJ) : ∃ g : Curve → ℝ, Measurable g ∧
      (fun ω => A.localField N q (M ω) (comb N.middle.inside j)) =ᵐ[P] g ∘ Z := by
    let φ := comb N.middle.inside j
    choose f hf hfe using hread j
    obtain ⟨s,hs,hlim⟩ := (hM.1 (push φ)).exists_seq_tendsto_ae
    let g (c : Curve) := against (A.word.mean q) (push φ) + against (fun z => -chi q * A.arg z) φ -
      limUnder atTop (fun n => f (s n) c)
    have hg : Measurable g := measurable_const.sub
      (StronglyMeasurable.limUnder fun n => (hf (s n)).stronglyMeasurable).measurable
    refine ⟨g,hg,?_⟩
    filter_upwards [hlim,ae_all_iff.2 hfe] with ω hω he
    have hl : Tendsto (fun n => f (s n) (Z ω)) atTop
        (𝓝 (against (A.word.mean q) (push φ) - M ω (push φ))) :=
      hω.congr fun n => he (s n)
    rw [hlocal]
    change M ω (push φ) + against (fun z => -chi q * A.arg z) φ = g (Z ω)
    unfold g
    rw [hl.limUnder_eq]
    ring
  choose g hg hge using hcoord
  let M₀ (c : Curve) := pairJInv N.middle.inside (fun j => g j c)
  have hM₀ : Measurable M₀ := (measurable_pairJInv _).comp (measurable_pi_iff.2 hg)
  refine ⟨M₀,hM₀,?_⟩
  filter_upwards [ae_all_iff.2 hge] with ω hω
  have he : pairJ N.middle.inside (A.localField N q (M ω)) = fun j => g j (Z ω) :=
    funext hω
  change A.localField N q (M ω) = pairJInv N.middle.inside (fun j => g j (Z ω))
  rw [← he,pairJInv_pairJ]

end IGBlueprint.Lib.N4_1
