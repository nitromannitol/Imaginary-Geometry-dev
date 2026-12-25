import MoT.S09CB
import MoT.S09CC

/-!
# Piece 9c: the unit circle pin, the coupling with the cone (; `paper/parts/12-inward.tex` lines 103 to 123)

The coupling: `S09CB` (`smp`, `time`, `circ1`); the areas: `S09CC`.

Statements of other prefixes which were open when this was written: `Sk03.A2a_of` (3.A2 with 3.A2t), `S03A1B.fields_area` (3.A1b, through
`S03A2.area_class`), `S04L6.insertion` (4.L6), `S04L5.two_ends` (4.L5). They enter only through the last two clauses (areas), in `S09CC`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09C

open Anc S04L4

/-- The cone field on the sample. -/
def coneOf (γ d : ℝ) (ω : Smp) : PlaneField := radField γ (firstHit 1 d ω.1.2) ω.2

theorem law_comp {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {P : Measure A} {R : Measure B} {ρ : Measure C}
    {g : A → B} (hM : MeasurePreserving g P R) {F : B → C} (hF : HasLawOn R F ρ) : HasLawOn P (fun a => F (g a)) ρ := by
  refine ⟨hF.1.comp_quasiMeasurePreserving hM.quasiMeasurePreserving, ?_⟩
  have h1 := hF.1
  rw [← hF.2]
  rw [← hM.map_eq] at h1 ⊢
  exact (AEMeasurable.map_map_of_aemeasurable h1 hM.measurable.aemeasurable).symm

theorem mp_cone : MeasurePreserving (fun ω : Smp => (ω.1.2, ω.2)) smp (fieldSample ⊤ latC) :=
  MeasurePreserving.prod (measurePreserving_snd (μ := wiener) (ν := twoSided)) (MeasurePreserving.id (gaussField ⊤ latC))

theorem law_cone (γ w : ℝ) : HasLawOn smp (coneOf γ (coneDrift γ w)) (coneField γ w) :=
  law_comp mp_cone (F := fun p : TwoSided × PlaneField => radField γ (firstHit 1 (coneDrift γ w) p.1) p.2)
    ⟨(firstHit_law γ Lat.cylinder (coneDrift γ w)).1, rfl⟩

/-- The missing ball in the cone. -/
theorem small_hs {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun b => smp {ω | ENNReal.ofReal ε ≤
      planeArea γ (coneOf γ (coneDrift γ w) ω) (Metric.closedBall 0 (Real.exp (-time (coneDrift γ w) b ω.1.2)))}) atTop (𝓝 0) := by
  have hd := (coneDrift_pos hγ hw).le
  have hL := law_cone γ w
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨M, hM⟩ := (ENNReal.tendsto_nhds_zero.1 (small_cone hγ hw hε) (δ / 2) hδ2).exists
  have h2 : Tendsto (fun b => smp {ω | time (coneDrift γ w) b ω.1.2 ≤ M}) atTop (𝓝 0) :=
    tend_zero (fun b => measurableSet_le ((measurable_time _ b).comp (measurable_snd.comp measurable_fst)) measurable_const)
      ((time_far hd).mono fun ω h => (h.eventually_gt_atTop M).mono fun b hb => not_le.2 hb)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h2 (δ / 2) hδ2] with b hb
  have h3 : smp {ω | ENNReal.ofReal ε ≤ planeArea γ (coneOf γ (coneDrift γ w) ω) (Metric.closedBall 0 (Real.exp (-M)))} ≤ δ / 2 := by
    rw [← hL.2, Measure.map_apply_of_aemeasurable hL.1 (measurableSet_le measurable_const (measurable_ball γ _))] at hM
    exact hM
  calc _ ≤ smp ({ω | time (coneDrift γ w) b ω.1.2 ≤ M} ∪
        {ω | ENNReal.ofReal ε ≤ planeArea γ (coneOf γ (coneDrift γ w) ω) (Metric.closedBall 0 (Real.exp (-M)))}) := by
        refine measure_mono fun ω hω => ?_
        rcases le_total (time (coneDrift γ w) b ω.1.2) M with h | h
        · exact Or.inl h
        · refine Or.inr ((show ENNReal.ofReal ε ≤ _ from hω).trans (measure_mono (Metric.closedBall_subset_closedBall ?_)))
          exact Real.exp_le_exp.2 (neg_le_neg h)
    _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hb h3)
    _ = δ := ENNReal.add_halves δ

/-- The missing ball in the shifted sample. -/
theorem small_h1 {γ d : ℝ} (hγ : γ ∈ Ioo 0 2) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun b => smp {ω | ENNReal.ofReal ε ≤ planeArea γ (rescale γ (Real.exp (time d b ω.1.2)) (-b) (circ1 γ d b ω))
      (Metric.closedBall 0 (Real.exp (-time d b ω.1.2)))}) atTop (𝓝 0) := by
  refine (small_model hγ (θ := Q γ - d) (by linarith) hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hM := mp_circ1 γ hd.le hb
  rw [← hM.map_eq, Measure.map_apply hM.measurable (measurableSet_le measurable_const ((measurable_ball γ 1).const_mul _))]
  refine measure_congr ?_
  filter_upwards [hM.quasiMeasurePreserving.ae (area_rescale hγ (Q γ - d) b)] with ω hω
  exact propext (by
    show ENNReal.ofReal ε ≤ ENNReal.ofReal (Real.exp (-(γ * b))) * planeArea γ (circ1 γ d b ω) (Metric.closedBall 0 1) ↔
      ENNReal.ofReal ε ≤ planeArea γ (rescale γ (Real.exp (time d b ω.1.2)) (-b) (circ1 γ d b ω)) (Metric.closedBall 0 (Real.exp (-time d b ω.1.2)))
    rw [hω])

/-- On one space: the cone field `hs`; for
every `b > 0` a copy `h1 b` of `h¹`, which in the chart `z ↦ e^{D_b} z` and after subtraction of `b` is identical to `hs` on
`|z| > e^{-D_b}`; `D_b → ∞`, and the areas of the ball `|z| ≤ e^{-D_b}` for both fields tend to zero in probability. -/
theorem unit_circle_pin {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (hs : Ω → PlaneField) (h1 : ℝ → Ω → PlaneField) (D : ℝ → Ω → ℝ),
      Sk09.ConeCoupling γ w P hs h1 D := by
  have hd : 0 < coneDrift γ w := coneDrift_pos hγ hw
  refine ⟨Smp, inferInstance, smp, coneOf γ (coneDrift γ w), circ1 γ (coneDrift γ w), fun b ω => time (coneDrift γ w) b ω.1.2, ?_⟩
  exact
    { prob := inferInstance
      cone := law_cone γ w
      circle := fun b hb => ⟨(mp_circ1 γ hd.le hb).measurable.aemeasurable, (mp_circ1 γ hd.le hb).map_eq⟩
      time := fun b _ => ((measurable_time _ b).comp (measurable_snd.comp measurable_fst)).aemeasurable
      pos := fun b hb => (time_pos hd.le).mono fun ω h => h b hb
      far := time_far hd.le
      agree := fun b hb => agree γ hd.le hb
      smallCone := fun ε hε => small_hs hγ hw hε
      smallCircle := fun ε hε => small_h1 hγ hd hε }

end MoT.S09C
