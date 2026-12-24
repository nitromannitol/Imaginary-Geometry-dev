import IGBlueprint.Lib.N14_4FinStkDefs
import IGBlueprint.Lib.N14_4FinPrOrd
import IGBlueprint.Lib.N9_4FinRlim
import IGBlueprint.Lib.CurveBorel

/-!
# Node 14.4, step 5: the law of an inner line depends measurably on its two neighbours

`shields`: the outer two of three ordered curves are shields of the middle one. `meas_of_weak`: a family of probability measures with
measurable integrals of bounded continuous functions is measurable. `inner_meas`: along a random ordered triple `(L, M, R)` the law of a
line between `L` and `R` is measurable (weak continuity, node 9.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N14_4FinPr

attribute [-instance] curveTopology

/-- The good triples (middle, left, right). -/
def Trip : Set (Curve × Curve × Curve) := {x | Middle x.1 ∧ Shield .left x.1 x.2.1 ∧ Shield .right x.1 x.2.2}

theorem pole_off : pole ∉ half := by
  rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h

theorem disj_open {u v : Curve} (hu : halfChord u) (hv : Middle v) (h : Disjoint u.openTrace v.openTrace) : Disjoint u.trace v.openTrace := by
  refine disjoint_left.2 fun p hp hv' => ?_
  have hh := hv.2.2 hv'
  rcases trace_split u hp with h1 | h1 | h1
  · exact disjoint_left.1 h h1 hv'
  · rw [h1, hu.1] at hh; exact zero_off hh
  · rw [h1, hu.2.1] at hh; exact pole_off hh

theorem trip_of {c a b : Curve} (h1 : OrderedPair c a) (h2 : OrderedPair a b) : (a, c, b) ∈ Trip := by
  have ha := middle_of h1 h2
  obtain ⟨y, hy, s1, s2, -⟩ := mid_of h2.1
  exact ⟨ha, ⟨h1.1.1, h1.1.2.2.1, disj_open h1.1.1 ha h1.2.1, left_closure h1 ha⟩,
    ⟨h2.1.2.1, h2.1.2.2.2.1, disj_open h2.1.2.1 ha h2.2.1.symm, s2.sub.trans (s1.far hy (side_right (lft_of h2)))⟩⟩

theorem meas_of_weak {S X : Type} [MeasurableSpace S] [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] {K : S → Measure X} (hp : ∀ s, IsProbabilityMeasure (K s))
    (h : ∀ F : X → ℝ, Continuous F → (∀ x, 0 ≤ F x) → (∀ x, F x ≤ 1) → Measurable fun s => ∫ x, F x ∂K s) : Measurable K := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {s | IsClosed s}) ?_ isPiSystem_isClosed fun F hF => ?_
  · rw [BorelSpace.measurable_eq (α := X)]; exact borel_eq_generateFrom_isClosed
  have hF' : IsClosed F := hF
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hm : ∀ n : ℕ, Measurable fun s => ∫⁻ x, (thickenedIndicator (hδ n) F x : ℝ≥0∞) ∂K s := fun n => by
    have c : Continuous fun x => ((thickenedIndicator (hδ n) F x : NNReal) : ℝ) := NNReal.continuous_coe.comp (thickenedIndicator (hδ n) F).continuous
    have m := (h (fun x => (thickenedIndicator (hδ n) F x : ℝ)) c (fun x => NNReal.coe_nonneg _)
      fun x => by exact_mod_cast thickenedIndicator_le_one (hδ n) F x).ennreal_ofReal
    have e : (fun s => ∫⁻ x, (thickenedIndicator (hδ n) F x : ℝ≥0∞) ∂K s) =
        fun s => ENNReal.ofReal (∫ x, (thickenedIndicator (hδ n) F x : ℝ) ∂K s) := funext fun s => by
      have := hp s
      have i : Integrable (fun x => (thickenedIndicator (hδ n) F x : ℝ)) (K s) :=
        Integrable.of_bound c.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast thickenedIndicator_le_one (hδ n) F x)
      rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun x => NNReal.coe_nonneg _)]
      simp only [ENNReal.ofReal_coe_nnreal]
    rw [e]; exact m
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun s => ?_)
  exact tendsto_lintegral_thickenedIndicator_of_isClosed (K s) hF' hδ tendsto_one_div_add_atTop_nhds_zero_nat

theorem inner_eq (k : ℝ) (hk : 0 < k) (w : Word) (x z : Curve) : shoreLaw k w x z false false = betweenLaw x z (adjLaw k 0 0) := by
  show inChart _ (chordal k ⟨[], []⟩) = inChart _ (chordal k (.adjacent 0 0))
  congr 1
  refine N14_1.chordal_eq_of_cum hk ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ (N3_2.ordered_adj 0 0) fun s r hr => ?_
  cases s <;> simp [N14_1.cum_list', Word.adjacent, Word.atSide, Side.select]

theorem inner_meas {k : ℝ} (hk : ordinary k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M L R : Ω → Curve} (hM : Measurable M)
    (hL : Measurable L) (hR : Measurable R) (h : ∀ᵐ ω ∂P, (M ω, L ω, R ω) ∈ Trip) (w : Word) :
    AEMeasurable (fun ω => shoreLaw k w (L ω) (R ω) false false) P := by
  have h0 : -2 < (0 : ℝ) := by norm_num
  have htr : ∀ᵐ c ∂adjLaw k 0 0, c.trace ⊆ closure half := (N3_2.good_adjacent hk h0 h0).mono fun c hc => hc.2.2.2
  have hP : IsProbabilityMeasure (adjLaw k 0 0) := StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj 0 0)
  let Φ : Trip → Measure Curve := fun t => betweenLaw t.1.2.1 t.1.2.2 (adjLaw k 0 0)
  have hΦ : Measurable Φ := by
    refine meas_of_weak (fun t => ?_) fun F hF h1 h2 => ?_
    · obtain ⟨f, hf, -, -, -, e⟩ := betweenLaw_shields hk t.2.1 t.2.2.1 t.2.2.2 0 0 htr
      show IsProbabilityMeasure (betweenLaw _ _ _)
      rw [e]
      exact (Measure.isProbabilityMeasure_map_iff (N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf.cont htr)).2 hP
    · refine Continuous.measurable (continuous_iff_seqContinuous.2 fun u t hu => ?_)
      have hu' : Tendsto (fun n => (u n).1) atTop (𝓝 t.1) := (continuous_subtype_val.tendsto t).comp hu
      exact N9_4Fin.redraw_lim hk h0 h0 ((continuous_fst.tendsto _).comp hu') (((continuous_fst.comp continuous_snd).tendsto _).comp hu')
        (((continuous_snd.comp continuous_snd).tendsto _).comp hu') (fun n => (u n).2.1) t.2.1 (fun n => (u n).2.2.1) t.2.2.1
        (fun n => (u n).2.2.2) t.2.2.2 hF (C := 1) fun c => by rw [abs_of_nonneg (h1 c)]; exact h2 c
  classical
  set N := toMeasurable P {ω | ¬ (M ω, L ω, R ω) ∈ Trip}
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hgood : ∀ ω, ω ∈ Nᶜ → (M ω, L ω, R ω) ∈ Trip := fun ω hω => by
    by_contra hne; exact hω (subset_toMeasurable _ _ hne)
  have hm : Measurable fun ω : (Nᶜ : Set Ω) => Φ ⟨(M ω, L ω, R ω), hgood ω ω.2⟩ :=
    hΦ.comp (Measurable.subtype_mk ((hM.prodMk (hL.prodMk hR)).comp measurable_subtype_coe))
  refine ⟨fun ω => if h : ω ∈ Nᶜ then Φ ⟨(M ω, L ω, R ω), hgood ω h⟩ else 0, Measurable.dite hm measurable_const hNm.compl, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
  rw [dite_eq_left (show ω ∈ Nᶜ from hω), inner_eq k hk.1]

end IGBlueprint.Lib.N14_4FinStk
