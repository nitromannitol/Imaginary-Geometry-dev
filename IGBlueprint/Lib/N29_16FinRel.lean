import IGBlueprint.Lib.N29_16FinClock
import IGBlueprint.Lib.N29_16FinSelect

/-!
# Node 29.16: one Borel selection for all good fields

`Rc`: the relation between countably many Borel readings and a canonical path. It is analytic
(`analytic_rc`). If the path exists and is unique at the points which are good in an analytic sense,
there is one Borel map which selects it at every good point (`exists_sel_all`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_16Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin

/-- The path has a limit in the open set. -/
theorem measurableSet_limit {O : Set ℂ} (hO : IsOpen O) (hne : Oᶜ.Nonempty) :
    MeasurableSet {y : Pt | ∃ z ∈ O, Tendsto (fun r => Complex.exp (y r)) atTop (𝓝 z)} := by
  have hev : ∀ t : ℝ, Continuous fun y : Pt => Complex.exp (y t) := fun t =>
    Complex.continuous_exp.comp (continuous_eval_const t)
  have h1 : {y : Pt | ∃ z ∈ O, Tendsto (fun r => Complex.exp (y r)) atTop (𝓝 z)} =
      (⋂ m : ℕ, ⋃ N : ℕ, {y : Pt | ∀ s ≥ (N : ℝ), ∀ t ≥ (N : ℝ),
        dist (Complex.exp (y s)) (Complex.exp (y t)) ≤ 1 / ((m : ℝ) + 1)}) ∩
      ⋃ n : ℕ, ⋃ N : ℕ, {y : Pt | ∀ t ≥ (N : ℝ),
        1 / ((n : ℝ) + 1) ≤ Metric.infDist (Complex.exp (y t)) Oᶜ} := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨z, hz, hT⟩
      constructor
      · intro m
        have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hT _ (half_pos hm))
        obtain ⟨M, hM⟩ := exists_nat_ge N
        refine ⟨M, fun s hs t ht => (dist_triangle_right _ _ z).trans ?_⟩
        linarith [hN s (hM.trans hs), hN t (hM.trans ht)]
      · have hd : 0 < Metric.infDist z Oᶜ :=
          (hO.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hz
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
        have h2 := ((Metric.continuous_infDist_pt Oᶜ).tendsto z).comp hT
        obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually (lt_mem_nhds hn))
        obtain ⟨M, hM⟩ := exists_nat_ge N
        exact ⟨n, M, fun t ht => (hN t (hM.trans ht)).le⟩
    · rintro ⟨h1, n, N, h2⟩
      have hC : CauchySeq fun r : ℝ => Complex.exp (y r) := Metric.cauchySeq_iff.2 fun ε hε => by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨M, hM⟩ := h1 m
        exact ⟨M, fun s hs t ht => (hM s hs t ht).trans_lt hm⟩
      obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
      refine ⟨z, ?_, hz⟩
      have h3 := ge_of_tendsto (((Metric.continuous_infDist_pt Oᶜ).tendsto z).comp hz)
        (eventually_atTop.2 ⟨N, h2⟩)
      have h4 : 0 < Metric.infDist z Oᶜ := lt_of_lt_of_le (by positivity) h3
      exact not_not.1 ((hO.isClosed_compl.notMem_iff_infDist_pos hne).2 h4)
  rw [h1]
  refine (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_).inter
    (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ => isClosed_le ((hev s).dist (hev t)) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((Metric.continuous_infDist_pt _).comp (hev t))

theorem measurable_clk (t : ℝ) : Measurable fun y : Pt => clk (fun r => Complex.exp (y r)) t :=
  N1_1.measurable_Lc.comp (measurable_arcOf.comp
    (measurable_id.prodMk (measurable_const (a := ((0 : ℝ), t)))))

/-- The conditions on the path alone. -/
structure Pc (U : Window) (u₀ : ℂ) (y : ℝ → ℂ) : Prop where
  start : ∀ t ≤ 0, y t = u₀
  stay : ∀ t, Complex.exp (y t) ∈ points U
  arcs : ∀ s > 0, LocArc (fun r => Complex.exp (y r)) s
  nolim : ¬∃ z ∈ points U \ {0}, Tendsto (fun r => Complex.exp (y r)) atTop (𝓝 z)
  clock : ∀ q : ℚ, 0 ≤ (q : ℝ) → clk (fun r => Complex.exp (y r)) q * (1 + q) =
    2 * clk (fun r => Complex.exp (y r)) 1 * q

theorem measurableSet_pc (U : Window) (u₀ : ℂ) : MeasurableSet {y : Pt | Pc U u₀ y} := by
  have h1 : {y : Pt | Pc U u₀ y} = {y : Pt | ∀ t ≤ 0, y t = u₀} ∩
      {y : Pt | ∀ t, Complex.exp (y t) ∈ points U} ∩
      {y : Pt | ∀ s > 0, LocArc (fun r => Complex.exp (y r)) s} ∩
      {y : Pt | ∃ z ∈ points U \ {0}, Tendsto (fun r => Complex.exp (y r)) atTop (𝓝 z)}ᶜ ∩
      ⋂ q : ℚ, {y : Pt | 0 ≤ (q : ℝ) → clk (fun r => Complex.exp (y r)) q * (1 + q) =
        2 * clk (fun r => Complex.exp (y r)) 1 * q} := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact ⟨fun h => ⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩, fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨a, b, c, d, e⟩⟩
  rw [h1]
  refine ((((isClosed_start u₀).measurableSet.inter (measurableSet_stay U.isOpen)).inter
    measurableSet_simple).inter (measurableSet_limit (U.isOpen.sdiff isClosed_singleton)
      ⟨0, fun h => h.2 rfl⟩).compl).inter (MeasurableSet.iInter fun q => ?_)
  by_cases hq : 0 ≤ (q : ℝ)
  · simp only [hq, true_implies]
    exact measurableSet_eq_fun ((measurable_clk _).mul_const _)
      (((measurable_clk 1).const_mul 2).mul_const _)
  · simp only [hq, false_implies]; exact MeasurableSet.univ

/-- The relation between the readings and the canonical path. -/
def Rc {ι κ : Type} (U : Window) (u₀ : ℂ) (c : ι → Curve) (e : κ → Curve) (S : κ → Set ℂ)
    (y : ℝ → ℂ) : Prop :=
  Pc U u₀ y ∧ (∀ i, ∃ t > 0, arc (fun r => Complex.exp (y r)) 0 t = c i) ∧
  ∀ t > 0, ∃ s r, s < t ∧ t < r ∧ ∃ a : κ, 0 < s ∧ (∀ m ∈ Icc s r, y m ∈ S a) ∧
    ∃ i j, 0 < i ∧ i < j ∧ j < 1 ∧ arc (fun r => Complex.exp (y r)) s r = (e a).part i j

variable {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

theorem analytic_first {ι : Type} [Countable ι] {c : ι → X → Curve} (hc : ∀ i, Measurable (c i)) :
    AnalyticSet {z : X × Pt | ∀ i, ∃ t > 0, arc (fun r => Complex.exp (z.2 r)) 0 t = c i z.1} := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [eq_univ_of_forall (s := {z : X × Pt | ∀ i, ∃ t > 0,
      arc (fun r => Complex.exp (z.2 r)) 0 t = c i z.1}) fun z i => (hι.false i).elim]
    exact isClosed_univ.analyticSet
  have h1 : {z : X × Pt | ∀ i, ∃ t > 0, arc (fun r => Complex.exp (z.2 r)) 0 t = c i z.1} =
      ⋂ i, {z | ∃ t : ℝ, (z, t) ∈ {x : (X × Pt) × ℝ |
        0 < x.2 ∧ arc (fun r => Complex.exp (x.1.2 r)) 0 x.2 = c i x.1.1}} := by
    ext z; simp only [mem_ofPred_eq, mem_iInter]
  rw [h1]
  refine AnalyticSet.iInter fun i => analytic_proj (MeasurableSet.analyticSet ?_)
  refine MeasurableSet.inter (s₁ := {x : (X × Pt) × ℝ | 0 < x.2})
    (measurableSet_lt measurable_const measurable_snd) ?_
  refine measurableSet_eq_fun ?_ ((hc i).comp (measurable_fst.comp measurable_fst))
  exact measurable_arcOf.comp (g := fun x : Pt × (ℝ × ℝ) =>
    arc (fun r => Complex.exp (x.1 r)) x.2.1 x.2.2) (f := fun x : (X × Pt) × ℝ => (x.1.2, (0, x.2)))
      ((measurable_snd.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))

theorem analytic_inner {κ : Type} [Countable κ] {e : κ → X → Curve} (he : ∀ a, Measurable (e a))
    {S : κ → Set ℂ} (hS : ∀ a, IsOpen (S a)) :
    AnalyticSet {z : (X × Pt) × (ℝ × ℝ) | z.2.1 < z.2.2 ∧ ∃ a : κ, 0 < z.2.1 ∧
      (∀ m ∈ Icc z.2.1 z.2.2, z.1.2 m ∈ S a) ∧ ∃ i j, 0 < i ∧ i < j ∧ j < 1 ∧
        arc (fun r => Complex.exp (z.1.2 r)) z.2.1 z.2.2 = (e a z.1.1).part i j} := by
  have h1 : {z : (X × Pt) × (ℝ × ℝ) | z.2.1 < z.2.2 ∧ ∃ a : κ, 0 < z.2.1 ∧
      (∀ m ∈ Icc z.2.1 z.2.2, z.1.2 m ∈ S a) ∧ ∃ i j, 0 < i ∧ i < j ∧ j < 1 ∧
        arc (fun r => Complex.exp (z.1.2 r)) z.2.1 z.2.2 = (e a z.1.1).part i j} =
      ⋃ a : κ, {z | ∃ q : ℝ × ℝ, (z, q) ∈
        {x : ((X × Pt) × (ℝ × ℝ)) × (ℝ × ℝ) | (x.1.2.1 < x.1.2.2 ∧ 0 < x.1.2.1) ∧
          (∀ m : unitInterval, seg (x.1.1.2, x.1.2) m ∈ S a) ∧
          (0 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < 1) ∧
          arc (fun r => Complex.exp (x.1.1.2 r)) x.1.2.1 x.1.2.2 =
            (e a x.1.1.1).part x.2.1 x.2.2}} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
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

theorem analytic_rc {ι κ : Type} [Countable ι] [Countable κ] (U : Window) (u₀ : ℂ)
    {c : ι → X → Curve} (hc : ∀ i, Measurable (c i)) {e : κ → X → Curve} (he : ∀ a, Measurable (e a))
    {S : κ → Set ℂ} (hS : ∀ a, IsOpen (S a)) :
    AnalyticSet {z : X × Pt | Rc U u₀ (fun i => c i z.1) (fun a => e a z.1) S z.2} := by
  have h1 := analytic_inter (measurable_snd (measurableSet_pc U u₀)).analyticSet
    (analytic_inter (analytic_first hc) (analytic_cover (analytic_inner he hS)))
  convert h1 using 1
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht => by
      obtain ⟨s, r, h7, h8, h9⟩ := h3 t ht
      exact ⟨s, r, h7, h8, h7.trans h8, h9⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht => by
      obtain ⟨s, r, h7, h8, -, h9⟩ := h3 t ht
      exact ⟨s, r, h7, h8, h9⟩⟩

/-- **One selection for all good points.** -/
theorem exists_sel_all {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ι κ ν : Type} [Countable ι] [Countable κ] [Countable ν] [Nonempty ν]
    (U : Window) (u₀ : ℂ) {c : ι → X → Curve} (hc : ∀ i, Measurable (c i)) {e : κ → X → Curve}
    (he : ∀ a, Measurable (e a)) {S : κ → Set ℂ} (hS : ∀ a, IsOpen (S a)) {ok : ν → Prop}
    {T : ν → Set (X × Y)} (hT : ∀ n, ok n → MeasurableSet (T n))
    (hex : ∀ x, (∀ n, ok n → ∃ y, (x, y) ∈ T n) →
      ∃ y : Pt, Rc U u₀ (fun i => c i x) (fun a => e a x) S y)
    (hun : ∀ x, (∀ n, ok n → ∃ y, (x, y) ∈ T n) → ∀ y y' : Pt,
      Rc U u₀ (fun i => c i x) (fun a => e a x) S y →
      Rc U u₀ (fun i => c i x) (fun a => e a x) S y' → y = y') :
    ∃ G : X → Pt, Measurable G ∧ ∀ x, (∀ n, ok n → ∃ y, (x, y) ∈ T n) →
      Rc U u₀ (fun i => c i x) (fun a => e a x) S (G x) := by
  have hA : AnalyticSet {x : X | ∀ n, ok n → ∃ y, (x, y) ∈ T n} := by
    simp only [ofPred_forall]
    refine AnalyticSet.iInter fun n => ?_
    by_cases h : ok n
    · simp only [h, iInter_true]
      exact analytic_proj (hT n h).analyticSet
    · simp only [h, iInter_of_empty]; exact isClosed_univ.analyticSet
  exact exists_borel_of_unique (analytic_rc U u₀ hc he hS) hA hex hun

end IGBlueprint.Lib.N29_16Fin
