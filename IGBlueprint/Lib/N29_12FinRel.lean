import IGBlueprint.Lib.N29_12FinAnal

/-!
# Node 29.12: a Borel version of the regular continuation

`exists_sel`: selection for the relation `Rl`, whose ingredients are countably many Borel readings.
`cont_iff`: for the readings of the travel discs this relation is the continuation property together
with the pace. `exists_offGraph`: a Borel map which is almost surely a continuation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

/-- The relation between the readings and the path. -/
def Rl {ι κ : Type} (U : Window) (u₀ : ℂ) (c : ι → Curve) (e : κ → Curve) (S : κ → Set ℂ)
    (y : ℝ → ℂ) : Prop :=
  (∀ t ≤ 0, y t = u₀) ∧ (∀ t, Complex.exp (y t) ∈ points U) ∧
  (∀ s > 0, LocArc (fun r => Complex.exp (y r)) s) ∧ Pace U y ∧
  (∀ i, ∃ t > 0, arc (fun r => Complex.exp (y r)) 0 t = c i) ∧
  ∀ t > 0, ∃ s r, s < t ∧ t < r ∧ ∃ a : κ, 0 < s ∧ (∀ m ∈ Icc s r, y m ∈ S a) ∧
    ∃ i j, 0 < i ∧ i < j ∧ j < 1 ∧ arc (fun r => Complex.exp (y r)) s r = (e a).part i j

theorem exists_sel {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {ι κ : Type} [Countable ι] [Countable κ] (U : Window) (u₀ : ℂ)
    {c : ι → X → Curve} (hc : ∀ i, Measurable (c i)) {e : κ → X → Curve} (he : ∀ a, Measurable (e a))
    {S : κ → Set ℂ} (hS : ∀ a, IsOpen (S a)) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ G : X → Pt, Measurable G ∧ ∀ᵐ x ∂μ,
      (∃ y : Pt, Rl U u₀ (fun i => c i x) (fun a => e a x) S y) →
        Rl U u₀ (fun i => c i x) (fun a => e a x) S (G x) := by
  let A₁ : Set (X × Pt) := Prod.snd ⁻¹' ({y : Pt | ∀ t ≤ 0, y t = u₀} ∩
    {y : Pt | ∀ t, Complex.exp (y t) ∈ points U} ∩
    {y : Pt | ∀ s > 0, LocArc (fun r => Complex.exp (y r)) s} ∩ {y : Pt | Pace U y})
  have hA₁ : AnalyticSet A₁ := by
    refine MeasurableSet.analyticSet (measurable_snd ?_)
    exact (((isClosed_start u₀).measurableSet.inter (measurableSet_stay U.isOpen)).inter
      measurableSet_simple).inter (isClosed_pace U).measurableSet
  let A₂ : Set (X × Pt) := {z | ∀ i, ∃ t > 0, arc (fun r => Complex.exp (z.2 r)) 0 t = c i z.1}
  have hA₂ : AnalyticSet A₂ := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · have : A₂ = univ := eq_univ_of_forall fun z i => (hι.false i).elim
      rw [this]; exact isClosed_univ.analyticSet
    have h1 : A₂ = ⋂ i, {z | ∃ t : ℝ, (z, t) ∈ {x : (X × Pt) × ℝ |
        0 < x.2 ∧ arc (fun r => Complex.exp (x.1.2 r)) 0 x.2 = c i x.1.1}} := by
      ext z; simp only [A₂, mem_ofPred_eq, mem_iInter]
    rw [h1]
    refine AnalyticSet.iInter fun i => analytic_proj (MeasurableSet.analyticSet ?_)
    refine MeasurableSet.inter (s₁ := {x : (X × Pt) × ℝ | 0 < x.2})
      (measurableSet_lt measurable_const measurable_snd) ?_
    refine measurableSet_eq_fun ?_ ((hc i).comp (measurable_fst.comp measurable_fst))
    exact measurable_arcOf.comp (g := fun x : Pt × (ℝ × ℝ) =>
      arc (fun r => Complex.exp (x.1 r)) x.2.1 x.2.2) (f := fun x : (X × Pt) × ℝ => (x.1.2, (0, x.2)))
        ((measurable_snd.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  let V : Set ((X × Pt) × (ℝ × ℝ)) := {z | z.2.1 < z.2.2 ∧ ∃ a : κ, 0 < z.2.1 ∧
    (∀ m ∈ Icc z.2.1 z.2.2, z.1.2 m ∈ S a) ∧ ∃ i j, 0 < i ∧ i < j ∧ j < 1 ∧
      arc (fun r => Complex.exp (z.1.2 r)) z.2.1 z.2.2 = (e a z.1.1).part i j}
  have hV : AnalyticSet V := by
    have h1 : V = ⋃ a : κ, {z | ∃ q : ℝ × ℝ, (z, q) ∈
        {x : ((X × Pt) × (ℝ × ℝ)) × (ℝ × ℝ) | (x.1.2.1 < x.1.2.2 ∧ 0 < x.1.2.1) ∧
          (∀ m : unitInterval, seg (x.1.1.2, x.1.2) m ∈ S a) ∧
          (0 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < 1) ∧
          arc (fun r => Complex.exp (x.1.1.2 r)) x.1.2.1 x.1.2.2 =
            (e a x.1.1.1).part x.2.1 x.2.2}} := by
      ext z
      simp only [V, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨h1, a, h2, h3, i, j, h4, h5, h6, h7⟩
        refine ⟨a, (i, j), ⟨h1, h2⟩, fun m => h3 _ ⟨?_, ?_⟩, ⟨h4, h5, h6⟩, h7⟩
        · nlinarith [m.2.1]
        · nlinarith [m.2.2]
      · rintro ⟨a, ⟨i, j⟩, ⟨h1, h2⟩, h3, ⟨h4, h5, h6⟩, h7⟩
        refine ⟨h1, a, h2, fun m hm => ?_, i, j, h4, h5, h6, h7⟩
        have h8 : 0 < z.2.2 - z.2.1 := by linarith
        have h9 := h3 ⟨(m - z.2.1) / (z.2.2 - z.2.1), div_nonneg (by linarith [hm.1]) h8.le,
          (div_le_one h8).2 (by linarith [hm.2])⟩
        have h10 : seg (z.1.2, z.2) ⟨(m - z.2.1) / (z.2.2 - z.2.1), div_nonneg
            (by linarith [hm.1]) h8.le, (div_le_one h8).2 (by linarith [hm.2])⟩ = z.1.2 m := by
          show z.1.2 (z.2.1 + (z.2.2 - z.2.1) * ((m - z.2.1) / (z.2.2 - z.2.1))) = _
          rw [mul_div_cancel₀ _ h8.ne', add_sub_cancel]
        rwa [h10] at h9
    rw [h1]
    refine AnalyticSet.iUnion fun a => analytic_proj (MeasurableSet.analyticSet ?_)
    have m1 : Measurable fun x : ((X × Pt) × (ℝ × ℝ)) × (ℝ × ℝ) => x.1.2 := by fun_prop
    have m2 : Measurable fun x : ((X × Pt) × (ℝ × ℝ)) × (ℝ × ℝ) => x.2 := by fun_prop
    have m3 : Measurable fun x : ((X × Pt) × (ℝ × ℝ)) × (ℝ × ℝ) => (x.1.1.2, x.1.2) := by fun_prop
    have m4 : Measurable fun x : ((X × Pt) × (ℝ × ℝ)) × (ℝ × ℝ) => x.1.1.1 := by fun_prop
    refine MeasurableSet.inter (s₁ := {x : ((X × Pt) × (ℝ × ℝ)) × (ℝ × ℝ) |
      x.1.2.1 < x.1.2.2 ∧ 0 < x.1.2.1}) ?_ (MeasurableSet.inter
        (s₁ := {x : ((X × Pt) × (ℝ × ℝ)) × (ℝ × ℝ) |
          ∀ m : unitInterval, seg (x.1.1.2, x.1.2) m ∈ S a}) ?_
        (MeasurableSet.inter (s₁ := {x : ((X × Pt) × (ℝ × ℝ)) × (ℝ × ℝ) |
          0 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < 1}) ?_ ?_))
    · exact (measurableSet_lt m1.fst m1.snd).inter (measurableSet_lt measurable_const m1.fst)
    · exact m3 (isOpen_seg (hS a)).measurableSet
    · exact (measurableSet_lt measurable_const m2.fst).inter
        ((measurableSet_lt m2.fst m2.snd).inter (measurableSet_lt m2.snd measurable_const))
    · exact measurableSet_eq_fun (measurable_arcOf.comp m3)
        (CurveMeas.measurable_part.comp (((he a).comp m4).prodMk m2))
  have hR := analytic_inter hA₁ (analytic_inter hA₂ (analytic_cover hV))
  obtain ⟨G, hG, h1⟩ := exists_selection hR μ
  have key : ∀ x (y : Pt), (x, y) ∈ A₁ ∩ (A₂ ∩ {z | ∀ t > (0 : ℝ), ∃ s r, s < t ∧ t < r ∧
      (z, (s, r)) ∈ V}) ↔ Rl U u₀ (fun i => c i x) (fun a => e a x) S y := fun x y => by
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, fun t ht => by
        obtain ⟨s, r, h7, h8, -, h9⟩ := h6 t ht
        exact ⟨s, r, h7, h8, h9⟩⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, fun t ht => by
        obtain ⟨s, r, h7, h8, h9⟩ := h6 t ht
        exact ⟨s, r, h7, h8, h7.trans h8, h9⟩⟩
  refine ⟨G, hG, ?_⟩
  filter_upwards [h1] with x hx
  rintro ⟨y, hy⟩
  exact (key x _).1 (hx ⟨y, (key x y).2 hy⟩)

end IGBlueprint.Lib.N29_12Fin
