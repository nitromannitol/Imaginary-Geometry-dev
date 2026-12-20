import IGBlueprint.Lib.N29_1ShortBankComparison
import IGBlueprint.Lib.N29_1CutBankMeas
import IGBlueprint.Lib.N29_1BankTelescope

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Convergence in measure persists upon restriction of the underlying measure. -/
theorem tendstoInMeasure_restrict_measure {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : TendstoInMeasure P f atTop g) (E : Set Ω) :
    TendstoInMeasure (P.restrict E) f atTop g := by
  rw [tendstoInMeasure_iff_norm] at *
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf ε hε)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun _ => Measure.restrict_le_self _)

/-- On a measurable event of short driving oscillation, the difference of the
actual bank readings at the two deterministic cuts converges to zero in
measure. All witnesses are observations of the fixed original representatives. -/
theorem short_bank_increment_inMeasure {p : Seed} (hp : p.good)
    (B : ℝ → ℕ → PlaneRay × PlaneField → ℝ) (hB : ∀ s n, Measurable (B s n))
    (hBe : ∀ s n e (he : e.generated) H, B s n (e,H) = cutBankRead p e s H n) :
    ∃ ε > 0, ∃ τ > 0, ∀ {s t : ℝ} (E : Set (PlanePair p)),
      0 ≤ s → s < t → t-s ≤ τ →
      (∀ᵐ x ∂(entrance p).restrict E, ∀ u ∈ Icc s t, |x.1.U u-x.1.U s| ≤ ε/4) →
      TendstoInMeasure ((entrance p).restrict E) (fun n x => B t n (x.1,x.2.rep)-B s n (x.1,x.2.rep)) atTop (fun _ => 0) := by
  obtain ⟨ε,hε,τ,hτ,hshort⟩ := short_bank_comparison hp
  refine ⟨ε,hε,τ,hτ,?_⟩
  intro s t E hs hst ht hosc
  let T := (t-s).toNNReal
  let P := entrance p
  let Z := fun n (x : PlanePair p) => (x.1.rechart p t x.2).rep
    (historyBankDifference p s t T n (x.1.past t))-comparisonMean p s t T n (x.1.record p.ρ t)
  let Y := fun n (x : PlanePair p) => B t n (x.1,x.2.rep)-B s n (x.1,x.2.rep)
  haveI := N24_5.isProb_entrance hp
  obtain ⟨hZ,hZm⟩ := entrance_comparison_tendsto hp hs hst.le
  have hZm' (n : ℕ) : AEMeasurable (Z n) P := hZm n
  have hZ' : TendstoInMeasure (P.restrict E) Z atTop (fun _ => 0) := tendstoInMeasure_restrict_measure hZ E
  have hY (n : ℕ) : Measurable (Y n) := by
    have hrep : Measurable (fun x : PlanePair p => (x.1,x.2.rep)) := measurable_fst.prodMk
      ((N21_2.measurable_rep (N21_2.seed_r_pos hp)).comp measurable_snd)
    exact ((hB t n).comp hrep).sub ((hB s n).comp hrep)
  have hErrMeas (n : ℕ) : AEStronglyMeasurable (fun x => Y n x-Z n x) (P.restrict E) :=
    ((hY n).aemeasurable.sub (hZm' n)).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hVne : (points punctured).Nonempty := by
    rw [PlaneTurn.points_punctured]
    refine ⟨(1/2 : ℂ),?_,?_⟩
    · change (1/2 : ℂ) ∈ ball (0 : ℂ) 1
      norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    · norm_num
  have hError : ∀ᵐ x ∂P.restrict E, Tendsto (fun n => Y n x-Z n x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (N24_5.isEntrance hp).2.2.1,hosc] with x hx hOsc
    have he : x.1.generated := fun r => (hx.2 r).1
    have h := hshort x.1 s t x.2.rep he hx.1 (hx.2 t).2.1 hs hst ht hOsc
    refine h.congr' (Eventually.of_forall fun n => ?_)
    let φ := historyBankDifference p s t T n (x.1.past t)
    have hm : mass φ = 0 := historyBankDifference_mass_zero p s t T n (x.1.past t)
    have hQ : (x.1.rechart p t x.2).rep φ = cutExteriorField p x.1 t x.2.rep φ := by
      change (reduceField p.r (cutExteriorField p x.1 t x.2.rep)).rep φ = _
      exact rep_reduce_apply_mass_zero hVne (N21_2.seed_r_pos hp) _ hm
    change cutBankRead p x.1 t x.2.rep n-cutBankRead p x.1 s x.2.rep n-
      (cutExteriorField p x.1 t x.2.rep φ-comparisonMean p s t T n (x.1.record p.ρ t)) = Y n x-Z n x
    unfold Y Z
    rw [hBe t n x.1 he x.2.rep,hBe s n x.1 he x.2.rep,hQ]
  have hErr : TendstoInMeasure (P.restrict E) (fun n x => Y n x-Z n x) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae hErrMeas hError
  have hSum := tendstoInMeasure_add_zero hErr hZ'
  have hEq : (fun n x => Y n x-Z n x+Z n x) = Y := by funext n x; ring
  rwa [hEq] at hSum

end IGBlueprint.Lib.N29_1
